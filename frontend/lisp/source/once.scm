# 2 derivations by 1 rule: what holds of what they prove, by the last step of each
(define-library (frontend lisp source once)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(except (frontend sx text terms) all)
		(prefix (only (frontend lisp source decide) F) frontend/lisp/source/decide:))
	(export F grows same-out use-in same-of same-in)
	(begin
		(define F (unit "frontend/lisp/source/once"))
		(import-unit F frontend/lisp/source/decide:F)
		# what is in N, and in M with all that R derives
		(def F local loWith ((N R M class) (dummy p x set)) class #"{p | p e. N /\ A. x (sx_ind R x -> pr p x e. M)}")
		(theorem F loWithC ((A B N class)) #"A = B -> (A e. N <-> B e. N)" (proof (by congr)))
		(theorem F loInC ((A B M class) (x set)) #"A = B -> (pr A x e. M <-> pr B x e. M)" (proof (by congr)))
		(define with-c '(aneqd loWithC (!! aleqd x (imeq2d loInC))))
		(theorem F loWithAt ((N R M T class) (bound x set)) #"T e. loWith N R M -> T e. N /\ A. x (sx_ind R x -> pr T x e. M)"
			`(!! sx_abE p v ,with-c))
		(theorem F loWithIn ((N R M class) (y set) (bound x set)) #"y ec. N /\ A. x (sx_ind R x -> pr y x e. M) -> y ec. loWith N R M"
			`(Lsyl (bi2i (ax_mp mEqId (!! indBeta p ,with-c))) (anim1 sx_elOf)))
		(theorem F loUse ((N R M T U class)) #"T e. loWith N R M /\ sx_ind R U -> pr T U e. M"
			`(!! opsUse x (Lsyl sx_indSet anr)
				(sylc xElL (sylc xPairEq ,refl anr)
					(Lmpd (mpbird (Lsyl sx_indCong anr) ,(snd 'anl)) (Lsyl (!! eal x) ,(snd `(Lsyl (!! loWithAt x) ,(fst 'anl))))))))
		(theorem F loOnceStep ((N R M class) (y set) (bound i j x z u set) (m #"sx_mono R") (n #"A. z (z es. i -> z ec. loWith N R M) /\ iterEdge i y R -> y ec. N")
				(h #"(A. z (z es. i -> z ec. loWith N R M) /\ iterEdge i y R) /\ (A. u (u es. j -> u ec. sxuOf R) /\ iterEdge j x R) -> pr y x e. M"))
			#"A. z (z es. i -> z ec. loWith N R M) /\ iterEdge i y R -> y ec. loWith N R M"
			'(Lsyl (!! loWithIn w) (iand n (!! iald w (Lcom12 (!! sxuInv x j u m
				(exp (sylc xElL (sylc xPairEq (La1i mEqId) (Lsyl anr anl)) (Lsyl h (iand anr (Lsyl anl anl)))))))))))
		(theorem F loOnce ((N R M Y class) (bound i j x y z u set) (m #"sx_mono R") (n #"A. z (z es. i -> z ec. loWith N R M) /\ iterEdge i y R -> y ec. N")
				(h #"(A. z (z es. i -> z ec. loWith N R M) /\ iterEdge i y R) /\ (A. u (u es. j -> u ec. sxuOf R) /\ iterEdge j x R) -> pr y x e. M"))
			#"sx_ind R Y -> Y e. loWith N R M"
			'(!! sx_indInd2 i y z (exp (!! loOnceStep i j x z u m n h))))
		(theorem F loInv2 ((R X Y class) (Q wff) (bound i j x y z u set) (m #"sx_mono R") (h #"(iterEdge i x R /\ x = X) /\ (iterEdge j y R /\ y = Y) -> Q"))
			#"sx_ind R X /\ sx_ind R Y -> Q"
			'(imp (!! sxuInv x i z m (Lcom12 (!! sxuInv y j u m
				(exp (Lsyl h (iand (iand (Lsyl anr (Lsyl anl anr)) (Lsyl anr anr)) (iand (Lsyl anr (Lsyl anl anl)) (Lsyl anr anl))))))))))
		# a rule keeps its edges on larger sets: AT says what its edge is, STEP that it does
		(define (grows at step)
			`(!! ax_gen r @ !! ax_gen s @ !! iald y @ exp @ Lsyl (bi2i ,at) @ Lsyl ,step @ iand
				(Lsyl (bi2i (!! aleqi z (imeq2i mMember))) anl) (Lsyl (bi1i ,at) anr)))
		# that <Y, X> is in M, where IN says `A. ... (y = Y /\ x = X -> Q) -> pr y x e. M` with NAMES bound, from STEP, which has the
		# edges as AT says
		(define (same-out at in names step)
			`(Lsyl ,in ,(foldr (λ (x p) `(!! iald ,x ,p))
					`(exp (Lsyl ,step (iand
								(iand (iand ,(fst (fst 'anl)) (Lsyl (bi1i ,at) ,(snd (fst 'anl)))) (iand ,(fst (snd 'anl)) (Lsyl (bi1i ,at) ,(snd (snd 'anl)))))
								anr)))
					names)))
		# What OUT makes of Q, and of a proof per name that it is the class of it, for classes with these NAMES, SETS prove that they are
		# sets, from a proof MEM of <Y, X> in M, where Y and X are the trees TY and TX of names and numbers, and IN is the other
		# direction of that of `same-out`
		(define (use-in in mem names sets ty tx out)
			(lets ((k (length names)) (n (+ k 2))
					(is (λ (x) (at n (cdr (assq x (zip cons names (iota 1 1 (+ k 1))))))))
					(set (λ (t) (let loop ((t t)) (cond ((number? t) (num-set t)) ((symbol? t) 'xSetS) (else `(xSetP ,(loop (car t)) ,(loop (cdr t))))))))
					(old (λ (t) (let loop ((t t)) (cond ((number? t) refl) ((symbol? t) (sym (is t))) (else `(sylc xPairEq ,(loop (car t)) ,(loop (cdr t)))))))))
				(foldr
					(λ (xsi p) `(!! opsUse ,(car xsi) (Lsyl ,(cadr xsi) ,(up (cddr xsi))) ,p))
					`(!! opsUse y1 (La1i ,(set ty)) (!! opsUse x1 (La1i ,(set tx))
							,(out
									`(Lmpd (iand ,(at n (+ k 1)) ,(at n (+ k 2)))
										,(fold (λ (p x) `(Lsyl (!! eal ,x) ,p))
											`(Lsyl ,in (sylc xElL (sylc xPairEq ,(to (old ty) (at n (+ k 1))) ,(to (old tx) (at n (+ k 2)))) (Lsyl ,mem ,(up n))))
											names))
									is)))
					(zip cons names (zip cons sets (iota 0 1 k))))))
		# A = B, for 2 of the names
		(define (same-of in mem names sets ty tx a b) (use-in in mem names sets ty tx (λ (p is) (tr (sym (is a)) (tr p (is b))))))
		# IN from C, the congruence of the wff
		(define (same-in c) `(bitr (ax_mp xEdge bicom) (!! relationAt y2 x2 (exp (Lsyl ,c (iand ,(eqs 'anl) ,(eqs 'anr)))))))))
