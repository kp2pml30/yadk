# Sizes of values and the typing of polymorphic recursion on them, over the pilot's sx-nat
(define-library (SX export test sized)
	(import (owl toplevel)
		(core file)
		(SX lisp sx)
		(only (SX export export) sx-export)
		(only (SX lisp nat) sx-nat)
		(prefix (only (SX cc pilot nat) F) SX/cc/pilot/nat:))
	(export F sx-export-sized)
	(begin
		(define-sx sx-export-sized (sx-nat)
			(define-type (Lst t) (or ('Cs t (Lst t)) 'Nl))
			# an instance of a type at a parameter, in a shape
			(define-type (Bx c) (or ('bx Nat (Lst c))))
			(define-type (Tp t) (or ('PNode t (Fp t)) 'PLeaf))
			(define-type (Fp t) (or ('PCons (Tp t) (Fp t)) 'PNil))
			(define-fn (ln (l (Lst t))) Nat (match l ('Nl 'Z) (('Cs _ r) (nat-inc (ln r)))))
			# T fixed by the argument only, at a type of sizes given by their parameters'
			(define-fn (ln-bx (l (Lst (Bx Nat)))) Nat (ln l))
			(define-fn (bx-len (b (Bx c))) Nat (match b (('bx _ l) (ln l))))
			# a let helper free of the type variable: its typing has no T
			(define-fn (bx-of (k Nat) (n Nat) (x v) (l (Lst v))) (Bx v)
				(let ((m (if (nat-le k n) k n))) `(bx ,m (Cs ,x ,l)))))
		(define F (unit "SX/export/test/sized"))
		(import-unit F SX/cc/pilot/nat:F)
		(generate F (sx-export sx-export-sized))))
