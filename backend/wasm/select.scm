# Blocks to functions, 1 op at a time: name x is local x, an i64 whatever its width, and every op reads its operands from locals
# and writes its result to one. Local 0 is a parameter of every block, for nothing. Block l is function l + 5, behind `_start` and
# `hang`, and its word l + 3
# The first page has the cells for the calls of WASIp1: at 0 the address and the length of the buffer, at 8 the count

(define-library (backend wasm select)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (model yair bottom syntax)
		(backend amd64-bootstrap ins) (backend amd64-bootstrap select) (backend amd64-bootstrap image) (backend wasm code)
		(backend wasm module))
	(export sx-bw-select bw-compile)
	(begin
		(define-sx sx-bw-select (sx-bw-module)
			# -- Before the code K

			(define-fn (bw-get (x Nat) (k WCode)) WCode `(wThen (wGet ,x) ,k))
			(define-fn (bw-set (x Nat) (k WCode)) WCode `(wThen (wSet ,x) ,k))
			(define-fn (bw-const (c Nat) (k WCode)) WCode `(wThen (wConst ,c) ,k))
			(define-fn (bw-const32 (c Nat) (k WCode)) WCode `(wThen (wConst32 ,c) ,k))
			# name x as an address, or as another number of 32 bits; an i32 to name x
			(define-fn (bw-low (x Nat) (k WCode)) WCode (bw-get x `(wThen wWrap ,k)))
			(define-fn (bw-set32 (x Nat) (k WCode)) WCode `(wThen wExtend ,(bw-set x k)))

			# -- Ops

			# the word on the stack mod 2^n
			(define-fn (bw-mask (n Nat) (k WCode)) WCode
				(if (nat-lt n 64) (let ((m (nat-sub 64 n))) (bw-const m `(wThen wShl ,(bw-const m `(wThen wShr ,k))))) k))
			# x := y O z mod 2^n; x := whether y O z
			(define-fn (bw-alu (o WIns) (n Nat) (y Nat) (z Nat) (x Nat) (k WCode)) WCode
				(bw-get y (bw-get z `(wThen ,o ,(bw-mask n (bw-set x k))))))
			(define-fn (bw-cmp (o WIns) (y Nat) (z Nat) (x Nat) (k WCode)) WCode (bw-get y (bw-get z `(wThen ,o ,(bw-set32 x k)))))
			# x := y O z, all of 32 bits
			(define-fn (bw-alu32 (o WIns) (y Nat) (z Nat) (x Nat) (k WCode)) WCode (bw-low y (bw-low z `(wThen ,o ,(bw-set32 x k)))))
			# x := y shifted by O and j, mod 2^n; a shift by 64 or more gives 0
			(define-fn (bw-shift (o WIns) (n Nat) (j Nat) (y Nat) (x Nat) (k WCode)) WCode
				(if (nat-lt j 64) (bw-get y (bw-const j `(wThen ,o ,(bw-mask n (bw-set x k))))) (bw-const 0 (bw-set x k))))
			# the import F, fd_read or fd_write; x := the count, or 2^64 - errno, of the errno on the stack
			(define-fn (bw-count (x Nat) (k WCode)) WCode
				(bw-set32 x (bw-low x `(wThen wEqz32
					(wIf (Cons (wConst32 0) (Cons (wLoad32 8) (Cons wExtend (Cons (wSet ,x) Nil))))
						(Cons (wConst 0) (Cons (wGet ,x) (Cons wSub (Cons (wSet ,x) Nil))))
						,k)))))
			(define-fn (bw-io (f Nat) (h Nat) (p Nat) (l Nat) (x Nat) (k WCode)) WCode
				(bw-const32 0 (bw-low p `(wThen (wStore32 0)
					,(bw-const32 0 (bw-low l `(wThen (wStore32 4)
						,(bw-low h (bw-const32 0 (bw-const32 1 (bw-const32 8 `(wThen (wCall ,f) ,(bw-count x k)))))))))))))
			# x := the address of n fresh octets, in whole pages, or -12, as Linux says that there is no memory; first x is the
			# number of the first page, or 2^32 - 1
			(define-fn (bw-address (x Nat) (k WCode)) WCode
				(bw-get x (bw-const #xFFFFFFFF `(wThen wLtu
					(wIf (Cons (wGet ,x) (Cons (wConst 16) (Cons wShl (Cons (wSet ,x) Nil))))
						(Cons (wConst #xFFFFFFFFFFFFFFF4) (Cons (wSet ,x) Nil))
						,k)))))
			(define-fn (bw-grow (n Nat) (x Nat) (k WCode)) WCode
				(bw-get n (bw-const #x100000000 `(wThen wLtu
					(wIf
						(Cons (wGet ,n) (Cons (wConst 65535) (Cons wAdd (Cons (wConst 16) (Cons wShr (Cons wWrap (Cons wGrow
							(Cons wExtend (Cons (wSet ,x) Nil)))))))))
						(Cons (wConst #xFFFFFFFF) (Cons (wSet ,x) Nil))
						,(bw-address x k))))))
			# `bLet x F`, or `bDo F`
			(define-fn (bw-op (x Nat) (f BOp) (k WCode)) WCode
				(match f
					(('bConst _ c) (bw-const c (bw-set x k)))
					(('bAddr l) (bw-const (nat-add 3 l) (bw-set x k)))
					(('bAdd n y z) (bw-alu 'wAdd n y z x k))
					(('bSub n y z) (bw-alu 'wSub n y z x k))
					(('bEq y z) (bw-cmp 'wEq y z x k))
					(('bLtu y z) (bw-cmp 'wLtu y z x k))
					((or ('bZext _ y) ('bWord y) ('bCode _ y)) (bw-get y (bw-set x k)))
					(('bTrunc n y) (bw-get y (bw-mask n (bw-set x k))))
					(('bShl n j y) (bw-shift 'wShl n j y x k))
					(('bLshr j y) (bw-shift 'wShr 64 j y x k))
					(('bMul n y z) (bw-alu 'wMul n y z x k))
					(('bDivu y z) (bw-alu 'wDivu 64 y z x k))
					(('bRemu y z) (bw-alu 'wRemu 64 y z x k))
					(('bAnd y z) (bw-alu 'wAnd 64 y z x k))
					(('bOr y z) (bw-alu 'wOr 64 y z x k))
					(('bXor y z) (bw-alu 'wXor 64 y z x k))
					(('bShlBy w y z) (if (nat-eq w 32) (bw-alu32 'wShl32 y z x k) (bw-alu 'wShl 64 y z x k)))
					(('bLshrBy w y z) (if (nat-eq w 32) (bw-alu32 'wShr32 y z x k) (bw-alu 'wShr 64 y z x k)))
					(('bAshrBy w y z) (if (nat-eq w 32) (bw-alu32 'wSar32 y z x k) (bw-alu 'wSar 64 y z x k)))
					# by w - 1 at most
					(('bAshr w j y)
						(if (nat-eq w 32)
							(bw-low y (bw-const32 (if (nat-lt j 32) j 31) `(wThen wSar32 ,(bw-set32 x k))))
							(bw-get y (bw-const (if (nat-lt j 64) j 63) `(wThen wSar ,(bw-set x k))))))
					(('bLts w y z) (if (nat-eq w 32) (bw-alu32 'wLts32 y z x k) (bw-cmp 'wLts y z x k)))
					(('bSext _ y) (bw-get y (bw-const 32 `(wThen wShl ,(bw-const 32 `(wThen wSar ,(bw-set x k)))))))
					(('bDivs w y z) (if (nat-eq w 32) (bw-alu32 'wDivs32 y z x k) (bw-alu 'wDivs 64 y z x k)))
					(('bRems w y z) (if (nat-eq w 32) (bw-alu32 'wRems32 y z x k) (bw-alu 'wRems 64 y z x k)))
					(('bLoad y j) (bw-low y `(wThen ,(match j ((or 'Z ('B1 _)) 'wLoad8) (_ 'wLoad)) ,(bw-set x k))))
					(('bStore y j v) (bw-low y (bw-get v `(wThen ,(match j ((or 'Z ('B1 _)) 'wStore8) (_ 'wStore)) ,k))))
					(('bFdRead h p l) (bw-io 0 h p l x k))
					(('bFdWrite h p l) (bw-io 1 h p l x k))
					(('bMmap n) (bw-grow n x k))
					# `bForget` does nothing, the others are refused
					((or ('bForget _ _) ('bRead _ _ _) ('bWrite _ _ _) ('bAsk _ _ _ _ _) ('bList _ _ _)) k)))

			# -- Bodies

			(define-fn (bw-gets (xs (List Nat)) (k WCode)) WCode (match xs ('Nil k) (('Cons x r) (bw-get x (bw-gets r k)))))
			(define-fn (bw-args (xs (List Nat)) (k WCode)) WCode (bw-const 0 (bw-gets xs k)))
			# a host may trap on an exit code from 126 on, so the run hangs instead
			(define-fn (bw-body (t BTerm)) WCode
				(match t
					(('bLet x f k) (bw-op x f (bw-body k)))
					(('bDo g m) (bw-op 0 g (bw-body m)))
					(('bBranch c u v) (bw-low c `(wFork ,(bw-body u) ,(bw-body v))))
					(('bJump l xs) (bw-args xs `(wThen (wTail ,(nat-add 5 l)) wEnd)))
					(('bJumpInd v ys) (bw-args ys (bw-low v `(wThen (wTailInd ,(nat-inc (list-len ys))) wEnd))))
					(('bExit z) (bw-get z (bw-const 126 `(wThen wLtu (wFork ,(bw-low z '(wThen (wCall 2) wEnd)) (wThen (wTail 4) wEnd))))))))
			(define-fn (bw-blocks (bs (List BBlock))) (List WFunc)
				(match bs ('Nil 'Nil) (('Cons ('bBlock ts t) r) `(Cons (wFunc ,(nat-inc (list-len ts)) ,(bw-body t)) ,(bw-blocks r)))))
			# `_start` enters block 0, `hang` calls itself
			(define-fn (bw-compile (bs (List BBlock))) (List WFunc)
				`(Cons (wFunc 0 ,(bw-const 0 '(wThen (wTail 5) wEnd))) (Cons (wFunc 0 (wThen (wTail 4) wEnd)) ,(bw-blocks bs)))))))
