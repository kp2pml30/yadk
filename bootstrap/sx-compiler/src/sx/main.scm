# The SX compiler as an SX function from octets to octets, so as a program that it can compile itself: a program of
# frontend/sx/core.scm, written as below, to an ELF. The passes: frontend/sx/refboot.scm, bootstrap/arena/refboot.scm,
# backend/amd64-bootstrap

(define-library (bootstrap sx-compiler src sx main)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (model yair refboot)
		(model yair bottom syntax) (frontend sx core) (frontend sx refboot) (bootstrap arena refboot) (backend amd64-bootstrap ins)
		(backend amd64-bootstrap select) (backend amd64-bootstrap image))
	(export sx-top-main sxc-read sxc-compile-to sxc-main)
	(begin
		(define-sx sx-top-main (sx-fs-refboot sx-ar-refboot sx-ab-image)
			(define-type Read (or 'readBad ('read Nat CProg)))
			(define-fn (rd-pair (lo Nat) (hi Nat)) Nat
				(match hi ('Z lo) (_ (nat-add lo `(B0 (B0 (B0 (B0 (B0 (B0 (B0 (B0 ,hi))))))))))))
			# The input is a list of commands, an octet and its operands, with a list of numbers XS, a second one YS and a stack
			# of code: a term comes after its parts, a list's last element first. `lo hi` is a number of 2 octets
			#   0 x: x before XS; 1 lo hi: the number before XS; 2: XS is YS now, and empty
			#   3 x: cRet; 4 f f: cTail f XS; 5 f f g g: cCall f XS g YS; 6 x t: cCon x t XS; 7 x j j: cLit; 8 x y i: cGet
			#   9 g y: cTag; 10 g t: cIs, the first case on top of the stack
			#   11 n, 12 n: the code on top before the functions, as cFun n, cBack n; 13 t: cTree t XS before the constants
			#   14 k: the end, the program for an arena of 2^k octets
			(define-fn (sxc-read (l (List Nat)) (xs (List Nat)) (ys (List Nat)) (es (List Core)) (ts (List CLit)) (fs (List CFun))) Read
				(match l
					(('Cons 0 ('Cons x0 r)) (sxc-read r `(Cons ,x0 ,xs) ys es ts fs))
					(('Cons 1 ('Cons x1 ('Cons y1 r))) (sxc-read r `(Cons ,(rd-pair x1 y1) ,xs) ys es ts fs))
					(('Cons 2 r) (sxc-read r 'Nil xs es ts fs))
					(('Cons 3 ('Cons x3 r)) (sxc-read r 'Nil 'Nil `(Cons (cRet ,x3) ,es) ts fs))
					(('Cons 4 ('Cons x4 ('Cons y4 r))) (sxc-read r 'Nil 'Nil `(Cons (cTail ,(rd-pair x4 y4) ,xs) ,es) ts fs))
					(('Cons 5 ('Cons x5 ('Cons y5 ('Cons z5 ('Cons w5 r)))))
						(sxc-read r 'Nil 'Nil `(Cons (cCall ,(rd-pair x5 y5) ,xs ,(rd-pair z5 w5) ,ys) ,es) ts fs))
					(('Cons 6 ('Cons x6 ('Cons y6 r)))
						(match es (('Cons e6 q6) (sxc-read r 'Nil 'Nil `(Cons (cCon ,x6 ,y6 ,xs ,e6) ,q6) ts fs)) ('Nil 'readBad)))
					(('Cons 7 ('Cons x7 ('Cons y7 ('Cons z7 r))))
						(match es (('Cons e7 q7) (sxc-read r xs ys `(Cons (cLit ,x7 ,(rd-pair y7 z7) ,e7) ,q7) ts fs)) ('Nil 'readBad)))
					(('Cons 8 ('Cons x8 ('Cons y8 ('Cons z8 r))))
						(match es (('Cons e8 q8) (sxc-read r xs ys `(Cons (cGet ,x8 ,y8 ,z8 ,e8) ,q8) ts fs)) ('Nil 'readBad)))
					(('Cons 9 ('Cons x9 ('Cons y9 r)))
						(match es (('Cons e9 q9) (sxc-read r xs ys `(Cons (cTag ,x9 ,y9 ,e9) ,q9) ts fs)) ('Nil 'readBad)))
					(('Cons 10 ('Cons xa ('Cons ya r)))
						(match es (('Cons ea ('Cons eb qa)) (sxc-read r xs ys `(Cons (cIs ,xa ,ya ,ea ,eb) ,qa) ts fs)) (_ 'readBad)))
					(('Cons 11 ('Cons nb r))
						(match es (('Cons ec qb) (sxc-read r xs ys qb ts `(Cons (cFun ,nb ,ec) ,fs))) ('Nil 'readBad)))
					(('Cons 12 ('Cons nc r))
						(match es (('Cons ed qc) (sxc-read r xs ys qc ts `(Cons (cBack ,nc ,ed) ,fs))) ('Nil 'readBad)))
					(('Cons 13 ('Cons td r)) (sxc-read r 'Nil 'Nil es `(Cons (cTree ,td ,xs) ,ts) fs))
					(('Cons 14 ('Cons k 'Nil)) `(read ,k (cProg ,ts ,fs)))
					(_ 'readBad)))
			(define-fn (sxc-compile-to (p CProg) (k Nat)) Out (match (lo-prog (fb-prog p) k) (('Some bs) (ab-image bs)) ('None 'err)))
			(define-fn (sxc-main (input (List Nat))) Out
				(match (sxc-read input 'Nil 'Nil 'Nil 'Nil 'Nil) (('read k p) (sxc-compile-to p k)) ('readBad 'err))))))
