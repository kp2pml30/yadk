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
			(define-type Out (or ('ok (List Nat)) 'err))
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
			# -- What the passes after this rely on, as the input is anyone's: a jump or call names a function of the program with
			# as many arguments as it takes, a call goes on in a `cBack` of as many saved values, function 2 is a `cFun` of 1
			# parameter, a variable is read only where it is bound and is 5 or more, a constant is 1 before it or of 0 .. 255

			(define-type Sig (or ('sFun Nat) ('sBack Nat) 'sNone))
			# by the bits of the function's number, as `Labels`
			(define-type Sigs (or 'noSig ('sig Sig Sigs Sigs)))
			(define-fn (ck-put (ss Sigs) (l Nat) (s Sig)) Sigs
				(match l
					('Z (match ss ('noSig `(sig ,s noSig noSig)) (('sig _ a b) `(sig ,s ,a ,b))))
					(('B0 m) (match ss ('noSig `(sig sNone ,(ck-put 'noSig m s) noSig)) (('sig u c d) `(sig ,u ,(ck-put c m s) ,d))))
					(('B1 n) (match ss ('noSig `(sig sNone noSig ,(ck-put 'noSig n s))) (('sig v e f) `(sig ,v ,e ,(ck-put f n s)))))))
			(define-fn (ck-at (ss Sigs) (l Nat)) Sig
				(match ss
					('noSig 'sNone)
					(('sig s a b) (match l ('Z s) (('B0 m) (ck-at a m)) (('B1 m) (ck-at b m))))))
			(define-fn (ck-sigs (fs (List CFun)) (l Nat) (ss Sigs)) Sigs
				(match fs
					('Nil ss)
					(('Cons ('cFun n _) r) (ck-sigs r (nat-inc l) (ck-put ss l `(sFun ,n))))
					(('Cons ('cBack m _) r) (ck-sigs r (nat-inc l) (ck-put ss l `(sBack ,m))))))
			(define-fn (ck-in (x Nat) (vs (List Nat))) Bool
				(match vs ('Nil 'False) (('Cons v r) (if (nat-eq x v) 'True (ck-in x r)))))
			(define-fn (ck-all (xs (List Nat)) (vs (List Nat))) Bool
				(match xs ('Nil 'True) (('Cons x r) (if (ck-in x vs) (ck-all r vs) 'False))))
			(define-fn (ck-fun (s Sig) (xs (List Nat))) Bool (match s (('sFun n) (nat-eq n (list-len xs))) (_ 'False)))
			(define-fn (ck-back (s Sig) (ys (List Nat))) Bool (match s (('sBack m) (nat-eq m (list-len ys))) (_ 'False)))
			# the variables x, x + 1, ..., n of them
			(define-fn (ck-range (n Nat) (x Nat)) (List Nat)
				(match n ('Z 'Nil) ((or ('B0 _) ('B1 _)) `(Cons ,x ,(ck-range (nat-pred n) (nat-inc x))))))
			# E with the variables VS bound, in a program of the functions SS and the constants below J
			(define-fn (ck-core (e Core) (vs (List Nat)) (ss Sigs) (j Nat)) Bool
				(match e
					(('cRet x) (ck-in x vs))
					(('cTail f xs) (bool-and (ck-all xs vs) (ck-fun (ck-at ss f) xs)))
					(('cCall f xs g ys) (bool-and (bool-and (ck-all xs vs) (ck-all ys vs)) (bool-and (ck-fun (ck-at ss f) xs) (ck-back (ck-at ss g) ys))))
					(('cCon x _ xs k) (if (bool-and (ck-all xs vs) (nat-lt 4 x)) (ck-core k `(Cons ,x ,vs) ss j) 'False))
					(('cLit x i k) (if (bool-and (nat-lt i j) (nat-lt 4 x)) (ck-core k `(Cons ,x ,vs) ss j) 'False))
					(('cGet x y _ k) (if (bool-and (ck-in y vs) (nat-lt 4 x)) (ck-core k `(Cons ,x ,vs) ss j) 'False))
					(('cTag g y k) (if (bool-and (ck-in y vs) (nat-lt 4 g)) (ck-core k `(Cons ,g ,vs) ss j) 'False))
					(('cIs g _ a b) (if (ck-in g vs) (if (ck-core a vs ss j) (ck-core b vs ss j) 'False) 'False))))
			(define-fn (ck-funs (fs (List CFun)) (ss Sigs) (j Nat)) Bool
				(match fs
					('Nil 'True)
					(('Cons ('cFun n e) r) (if (ck-core e (ck-range n 5) ss j) (ck-funs r ss j) 'False))
					(('Cons ('cBack m e) r) (if (ck-core e (ck-range (nat-inc m) 5) ss j) (ck-funs r ss j) 'False))))
			(define-fn (ck-all-below (js (List Nat)) (j Nat)) Bool
				(match js ('Nil 'True) (('Cons i r) (if (nat-lt i j) (ck-all-below r j) 'False))))
			# the constants from j on, of fewer than 4000 fields: a field is a name while the constants are made
			(define-fn (ck-trees (ts (List CLit)) (j Nat)) Bool
				(match ts
					('Nil 'True)
					(('Cons ('cTree _ js) r)
						(if (bool-and (ck-all-below js j) (nat-lt (list-len js) 4000)) (ck-trees r (nat-inc j)) 'False))))
			(define-fn (ck-prog (p CProg)) Bool
				(match p
					(('cProg ts fs)
						(let ((ss (ck-sigs fs 2 'noSig)))
							(bool-and (bool-and (ck-trees ts 256) (ck-fun (ck-at ss 2) '(Cons 0 Nil)))
								(ck-funs fs ss (nat-add 256 (list-len ts))))))))

			(define-fn (sxc-compile-to (p CProg) (k Nat)) Out
				(match (lo-prog (fb-prog p) k)
					(('Some bs) (match (ab-image bs) (('Some l) `(ok ,l)) ('None 'err)))
					('None 'err)))
			(define-fn (sxc-main (input (List Nat))) Out
				(match (sxc-read input 'Nil 'Nil 'Nil 'Nil 'Nil)
					(('read k p) (match (ck-prog p) ('True (sxc-compile-to p k)) ('False 'err)))
					('readBad 'err))))))
