# The WASM that the backend makes, as data, and what makes it valid. A module is a number m and a list of functions without
# results, `module.scm` has its fixed parts. Function i of the list is number i + 3, behind the imports fd_read, fd_write and
# proc_exit, and entry i + 1 of the table

(define-library (backend wasm code)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (model yair bottom syntax)
		(backend amd64-bootstrap ins) (backend amd64-bootstrap select) (backend amd64-bootstrap image))
	(export sx-bw-code bw-valid)
	(begin
		(define-sx sx-bw-code (sx-ab-image)
			# operators are of 64 bits but for `i32.eqz`, `i32.wrap_i64`, `i64.extend_i32_u` and those that end in 32; `wSar`, `wLts`,
			# `wDivs` and `wRems` take numbers with a sign, the others without; `wLoad` and
			# `wStore` are of 8 octets, `wLoad8` and `wStore8` of 1, `wLoad32` and `wStore32` of 4 at an offset; `wTailInd` is
			# `return_call_indirect` of a function with n parameters
			(define-type WIns
				(or ('wGet Nat) ('wSet Nat) ('wConst Nat) ('wConst32 Nat)
					'wAdd 'wSub 'wShl 'wShr 'wMul 'wDivu 'wRemu 'wEq 'wLtu 'wEqz32 'wWrap 'wExtend
					'wAnd 'wOr 'wXor 'wSar 'wLts 'wDivs 'wRems 'wShl32 'wShr32 'wSar32 'wLts32 'wDivs32 'wRems32
					'wLoad 'wLoad8 'wStore 'wStore8 ('wLoad32 Nat) ('wStore32 Nat) 'wGrow
					('wCall Nat) ('wTail Nat) ('wTailInd Nat)))
			# up to an `end`; an `if` without a type, its 2 arms and what is behind it; an `if` at the end
			(define-type WCode (or 'wEnd ('wThen WIns WCode) ('wIf (List WIns) (List WIns) WCode) ('wFork WCode WCode)))
			# n parameters, each an i64; the other locals up to 4096 are too
			(define-type WFunc (or ('wFunc Nat WCode)))

			# -- The stack of operands, the top first

			(define-type WTy (or 'wI32 'wI64))
			(define-type WStack (or 'wNo ('wIs (List WTy))))
			(define-fn (bw-pop (t WTy) (s WStack)) WStack
				(match s
					('wNo 'wNo)
					(('wIs l)
						(match l
							('Nil 'wNo)
							(('Cons u r) (match t ('wI32 (match u ('wI32 `(wIs ,r)) ('wI64 'wNo))) ('wI64 (match u ('wI64 `(wIs ,r)) ('wI32 'wNo)))))))))
			# `wNo` if B is 'False
			(define-fn (bw-if (b Bool) (s WStack)) WStack (match b ('True s) ('False 'wNo)))
			# no stack is higher than 4096
			(define-fn (bw-push (t WTy) (s WStack)) WStack
				(match s ('wNo 'wNo) (('wIs l) (bw-if (nat-lt (list-len l) 4096) `(wIs (Cons ,t ,l))))))
			(define-fn (bw-below-32 (x Nat)) Bool (nat-lt x #x100000000))
			# the stack after an instruction that goes on
			(define-fn (bw-effect (i WIns) (s WStack)) WStack
				(match i
					(('wGet x) (bw-if (nat-lt x 4096) (bw-push 'wI64 s)))
					(('wSet x) (bw-if (nat-lt x 4096) (bw-pop 'wI64 s)))
					(('wConst c) (bw-if (nat-lt c (nat-pow2 64)) (bw-push 'wI64 s)))
					(('wConst32 c) (bw-if (nat-lt c #x80000000) (bw-push 'wI32 s)))
					((or 'wAdd 'wSub 'wShl 'wShr 'wMul 'wDivu 'wRemu 'wAnd 'wOr 'wXor 'wSar 'wDivs 'wRems)
						(bw-push 'wI64 (bw-pop 'wI64 (bw-pop 'wI64 s))))
					((or 'wEq 'wLtu 'wLts) (bw-push 'wI32 (bw-pop 'wI64 (bw-pop 'wI64 s))))
					((or 'wShl32 'wShr32 'wSar32 'wLts32 'wDivs32 'wRems32) (bw-push 'wI32 (bw-pop 'wI32 (bw-pop 'wI32 s))))
					((or 'wEqz32 'wGrow) (bw-push 'wI32 (bw-pop 'wI32 s)))
					('wWrap (bw-push 'wI32 (bw-pop 'wI64 s)))
					((or 'wExtend 'wLoad 'wLoad8) (bw-push 'wI64 (bw-pop 'wI32 s)))
					((or 'wStore 'wStore8) (bw-pop 'wI32 (bw-pop 'wI64 s)))
					(('wLoad32 o) (bw-if (bw-below-32 o) (bw-push 'wI32 (bw-pop 'wI32 s))))
					(('wStore32 o) (bw-if (bw-below-32 o) (bw-pop 'wI32 (bw-pop 'wI32 s))))
					(('wCall f)
						(match (nat-cmp f 2)
							('Lt (bw-push 'wI32 (bw-pop 'wI32 (bw-pop 'wI32 (bw-pop 'wI32 (bw-pop 'wI32 s))))))
							('Eq (bw-pop 'wI32 s))
							('Gt 'wNo)))
					((or ('wTail _) ('wTailInd _)) 'wNo)))

			# -- Tail calls, with the number of parameters of each function + 1, by the bits of its number, the lowest first

			(define-type Arities (or 'noArity ('arity Nat Arities Arities)))
			(define-fn (bw-put-arity (m Arities) (l Nat) (n Nat)) Arities
				(match l
					('Z (match m ('noArity `(arity ,n noArity noArity)) (('arity _ a b) `(arity ,n ,a ,b))))
					(('B0 i)
						(match m
							('noArity `(arity 0 ,(bw-put-arity 'noArity i n) noArity))
							(('arity u c d) `(arity ,u ,(bw-put-arity c i n) ,d))))
					(('B1 j)
						(match m
							('noArity `(arity 0 noArity ,(bw-put-arity 'noArity j n)))
							(('arity v e f) `(arity ,v ,e ,(bw-put-arity f j n)))))))
			(define-fn (bw-arity (m Arities) (l Nat)) Nat
				(match m
					('noArity 0)
					(('arity n a b) (match l ('Z n) (('B0 i) (bw-arity a i)) (('B1 j) (bw-arity b j))))))
			# those of the functions FS from number l on
			(define-fn (bw-arities (fs (List WFunc)) (l Nat) (m Arities)) Arities
				(match fs ('Nil m) (('Cons ('wFunc n _) r) (bw-arities r (nat-inc l) (bw-put-arity m l (nat-inc n))))))
			# whether S is n times i64
			(define-fn (bw-all-64 (l (List WTy))) Bool
				(match l ('Nil 'True) (('Cons t r) (match t ('wI64 (bw-all-64 r)) ('wI32 'False)))))
			(define-fn (bw-has (s WStack) (n Nat)) Bool (match s ('wNo 'False) (('wIs l) (bool-and (nat-eq n (list-len l)) (bw-all-64 l)))))
			# whether I ends a body with the stack S; no function has more than m parameters
			(define-fn (bw-leaves (i WIns) (s WStack) (as Arities) (m Nat)) Bool
				(match i
					(('wTail f) (match (bw-arity as f) ('Z 'False) ((or ('B0 _) ('B1 _)) (bw-has s (nat-pred (bw-arity as f))))))
					(('wTailInd n) (bool-and (nat-le n m) (bw-has (bw-pop 'wI32 s) n)))
					(_ 'False)))
			(define-fn (bw-empty (s WStack)) Bool (match s ('wNo 'False) (('wIs l) (match l ('Nil 'True) (('Cons _ _) 'False)))))
			(define-fn (bw-tail (i WIns)) Bool (match i ((or ('wTail _) ('wTailInd _)) 'True) (_ 'False)))
			# whether IS go on and leave the stack empty, if it is S before them
			(define-fn (bw-line (is (List WIns)) (s WStack)) Bool
				(match is ('Nil (bw-empty s)) (('Cons i r) (bw-line r (bw-effect i s)))))
			(define-fn (bw-ok (c WCode) (s WStack) (as Arities) (m Nat)) Bool
				(match c
					('wEnd (bw-empty s))
					(('wThen i r)
						(if (bw-tail i)
							(match r ('wEnd (bw-leaves i s as m)) (_ 'False))
							(bw-ok r (bw-effect i s) as m)))
					(('wIf a b k) (if (bool-and (bw-line a '(wIs Nil)) (bw-line b '(wIs Nil))) (bw-ok k (bw-pop 'wI32 s) as m) 'False))
					(('wFork u v)
						(if (bw-empty (bw-pop 'wI32 s)) (if (bw-ok u '(wIs Nil) as m) (bw-ok v '(wIs Nil) as m) 'False) 'False))))
			(define-fn (bw-all-ok (fs (List WFunc)) (as Arities) (m Nat)) Bool
				(match fs
					('Nil 'True)
					(('Cons ('wFunc n c) r) (if (nat-le n m) (if (bw-ok c '(wIs Nil) as m) (bw-all-ok r as m) 'False) 'False))))
			# function 3 is `_start`; fewer than 1000 parameters, as engines ask for, and fewer than 2^20 functions
			(define-fn (bw-valid (m Nat) (fs (List WFunc))) Bool
				(match fs
					('Nil 'False)
					(('Cons ('wFunc n _) _)
						(match n
							('Z (bool-and (nat-lt m 1000) (bool-and (nat-lt (list-len fs) #xFFFFF) (bw-all-ok fs (bw-arities fs 3 'noArity) m))))
							((or ('B0 _) ('B1 _)) 'False))))))))
