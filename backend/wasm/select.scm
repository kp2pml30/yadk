# Instruction selection for WASM, 1 op at a time: name x is local x, an i64 whatever its width, and every op reads its operands
# from locals and writes its result to one. Names take 2 octets, other numbers of 32 bits 5 and constants of 64 bits 10, so an
# instruction has a length that its operands do not change. The word of block l is l + 1, its index in the table
# The first page has the cells for the calls of WASIp1: at 0 the address and the length of the buffer, at 8 the count

(define-library (backend wasm select)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (model yair bottom syntax)
		(backend amd64-bootstrap ins) (backend amd64-bootstrap select) (backend amd64-bootstrap image))
	(export sx-bw-select bw-end)
	(begin
		(define-sx sx-bw-select (sx-ab-image)
			# -- Numbers in LEB128, before the octets R

			# the lowest 7 bits of x, with more to come
			(define-fn (bw-7 (x Nat) (r (List Nat))) (List Nat) `(Cons ,(nat-add 128 (nat-low x 7)) ,r))
			(define-fn (bw-14 (x Nat) (r (List Nat))) (List Nat) (bw-7 x (bw-7 (nat-shr x 7) r)))
			(define-fn (bw-28 (x Nat) (r (List Nat))) (List Nat) (bw-14 x (bw-14 (nat-shr x 14) r)))
			# x below 2^32 unsigned, or below 2^31 signed
			(define-fn (bw-32 (x Nat) (r (List Nat))) (List Nat) (bw-28 x `(Cons ,(nat-shr x 28) ,r)))
			# x below 2^64, signed: the last octet has bit 63 as its lowest 7
			(define-fn (bw-64 (x Nat) (r (List Nat))) (List Nat)
				(let ((y (nat-shr x 28)))
					(bw-28 x (bw-28 y (bw-7 (nat-shr y 28) `(Cons ,(match (nat-shr y 35) ('Z 0) (_ 127)) ,r))))))

			# -- Instructions

			# names are below 2^12
			(define-fn (bw-get (x Nat) (r (List Nat))) (List Nat) `(Cons #x20 ,(bw-7 x `(Cons ,(nat-shr x 7) ,r))))
			(define-fn (bw-set (x Nat) (r (List Nat))) (List Nat) `(Cons #x21 ,(bw-7 x `(Cons ,(nat-shr x 7) ,r))))
			(define-fn (bw-const (c Nat) (r (List Nat))) (List Nat) `(Cons #x42 ,(bw-64 c r)))
			(define-fn (bw-i32 (c Nat) (r (List Nat))) (List Nat) `(Cons #x41 ,(bw-32 c r)))
			(define-fn (bw-call (f Nat) (r (List Nat))) (List Nat) `(Cons #x10 ,(bw-32 f r)))
			(define-fn (bw-tail (f Nat) (r (List Nat))) (List Nat) `(Cons #x12 ,(bw-32 f r)))
			# name x as an address, or as another number of 32 bits
			(define-fn (bw-low (x Nat) (r (List Nat))) (List Nat) (bw-get x `(Cons #xA7 ,r)))
			# an access, opcode O, at the offset I, of any alignment
			(define-fn (bw-access (o Nat) (i Nat) (r (List Nat))) (List Nat) `(Cons ,o ,(bw-32 0 (bw-32 i r))))
			# an i32 to name x
			(define-fn (bw-put32 (x Nat) (r (List Nat))) (List Nat) `(Cons #xAD ,(bw-set x r)))
			# an `if` without a type; `else` and `end` are octets 5 and 11
			(define-fn (bw-if (r (List Nat))) (List Nat) `(Cons 4 (Cons #x40 ,r)))

			# -- Ops

			# the word on the stack mod 2^n
			(define-fn (bw-mask (n Nat) (r (List Nat))) (List Nat)
				(if (nat-lt n 64) (let ((m (nat-sub 64 n))) (bw-const m `(Cons #x86 ,(bw-const m `(Cons #x88 ,r))))) r))
			# x := y O z mod 2^n
			(define-fn (bw-alu (o Nat) (n Nat) (y Nat) (z Nat) (x Nat) (r (List Nat))) (List Nat)
				(bw-get y (bw-get z `(Cons ,o ,(bw-mask n (bw-set x r))))))
			(define-fn (bw-cmp (o Nat) (y Nat) (z Nat) (x Nat) (r (List Nat))) (List Nat) (bw-get y (bw-get z `(Cons ,o ,(bw-put32 x r)))))
			# x := y shifted by O and k, mod 2^n; a shift by 64 or more gives 0
			(define-fn (bw-shift (o Nat) (n Nat) (k Nat) (y Nat) (x Nat) (r (List Nat))) (List Nat)
				(if (nat-lt k 64) (bw-get y (bw-const k `(Cons ,o ,(bw-mask n (bw-set x r))))) (bw-const 0 (bw-set x r))))
			# fd_read or fd_write, import F: x := the count, or 2^64 - errno
			(define-fn (bw-io (f Nat) (h Nat) (p Nat) (l Nat) (x Nat) (r (List Nat))) (List Nat)
				(bw-i32 0 (bw-low p (bw-access #x36 0 (bw-i32 0 (bw-low l (bw-access #x36 4
					(bw-low h (bw-i32 0 (bw-i32 1 (bw-i32 8 (bw-call f (bw-put32 x
						(bw-low x `(Cons #x45 ,(bw-if (bw-i32 0 (bw-access #x28 8 (bw-put32 x
							`(Cons 5 ,(bw-const 0 (bw-get x `(Cons #x7D ,(bw-set x `(Cons 11 ,r)))))))))))))))))))))))))
			# x := the address of n fresh octets, in whole pages, or -12, as Linux says that there is no memory
			(define-fn (bw-grow (n Nat) (x Nat) (r (List Nat))) (List Nat)
				(let ((no (bw-const #xFFFFFFFFFFFFFFF4 (bw-set x `(Cons 11 ,r)))))
					(bw-get n (bw-const #x100000000 `(Cons #x54 ,(bw-if
						(bw-get n (bw-const 65535 `(Cons #x7C ,(bw-const 16 `(Cons #x88 (Cons #xA7 (Cons #x40 ,(bw-32 0 (bw-put32 x
							(bw-get x (bw-const #xFFFFFFFF `(Cons #x54 ,(bw-if
								(bw-get x (bw-const 16 `(Cons #x86 ,(bw-set x
									`(Cons 5 ,(bw-const #xFFFFFFFFFFFFFFF4 (bw-set x `(Cons 11 (Cons 5 ,no))))))))))))))))))))))))))))
			# the code of `bLet x F`, or of `bDo F`
			(define-fn (bw-op (x Nat) (f BOp) (r (List Nat))) (List Nat)
				(match f
					(('bConst _ c) (bw-const c (bw-set x r)))
					(('bAddr l) (bw-const (nat-inc l) (bw-set x r)))
					(('bAdd n y z) (bw-alu #x7C n y z x r))
					(('bSub n y z) (bw-alu #x7D n y z x r))
					(('bEq y z) (bw-cmp #x51 y z x r))
					(('bLtu y z) (bw-cmp #x54 y z x r))
					((or ('bZext _ y) ('bWord y) ('bCode _ y)) (bw-get y (bw-set x r)))
					(('bTrunc n y) (bw-get y (bw-mask n (bw-set x r))))
					(('bShl n k y) (bw-shift #x86 n k y x r))
					(('bLshr k y) (bw-shift #x88 64 k y x r))
					(('bLoad y k) (bw-low y (bw-access (match k ((or 'Z ('B1 _)) #x31) (_ #x29)) 0 (bw-set x r))))
					(('bStore y k v) (bw-low y (bw-get v (bw-access (match k ((or 'Z ('B1 _)) #x3C) (_ #x37)) 0 r))))
					(('bFdRead h p l) (bw-io 0 h p l x r))
					(('bFdWrite h p l) (bw-io 1 h p l x r))
					(('bMmap n) (bw-grow n x r))
					# refused but for `bForget`, which does nothing
					((or ('bForget _ _) ('bRead _ _ _) ('bWrite _ _ _)) r)))

			# -- Ends of bodies

			(define-fn (bw-gets (xs (List Nat)) (r (List Nat))) (List Nat) (match xs ('Nil r) (('Cons x s) (bw-get x (bw-gets s r)))))
			# the arguments of a jump: local 0 is a parameter of every block, for nothing
			(define-fn (bw-args (xs (List Nat)) (r (List Nat))) (List Nat) (bw-const 0 (bw-gets xs r)))
			# before the blocks are 3 imports, `_start` and `hang`; before their types the 2 of the imports
			(define-fn (bw-block-at (l Nat)) Nat (nat-add 5 l))
			(define-fn (bw-type-of (xs (List Nat))) Nat (nat-add 3 (list-len xs)))
			# a body's end but `bBranch`. A host may trap on an exit code from 126 on, so the run hangs instead
			(define-fn (bw-end (t BTerm) (r (List Nat))) (List Nat)
				(match t
					(('bJump l xs) (bw-args xs (bw-tail (bw-block-at l) r)))
					(('bJumpInd v ys) (bw-args ys (bw-low v `(Cons #x13 ,(bw-32 (bw-type-of ys) (bw-32 0 r))))))
					(('bExit c)
						(bw-get c (bw-const 126 `(Cons #x54 ,(bw-if (bw-low c (bw-call 2 `(Cons 5 ,(bw-tail 4 `(Cons 11 ,r))))))))))
					(_ r))))))
