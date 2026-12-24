# The names of a state of the dialect: what a new one keeps
(define-library (frontend lisp push names)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) inst the)
		(only (frontend lisp source once) grows)
		(prefix (only (frontend lisp push steps) F) frontend/lisp/push/steps:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/names"))
		(import-unit F frontend/lisp/push/steps:F)
		(theorem F lpnSetOf ((D A V X W class) (hx #"xSet X") (hw #"xSet W")) #"pr X W e. yb_set D A V -> X = A /\ W = V \/ ~ X = A /\ pr X W e. D" '(bi1i (smSetAt hx hw)))
		(theorem F lpnSetIn ((D A V X W class) (hx #"xSet X") (hw #"xSet W")) #"X = A /\ W = V \/ ~ X = A /\ pr X W e. D -> pr X W e. yb_set D A V" '(bi2i (smSetAt hx hw)))
		(theorem F lpnLtS ((X Y class)) #"(pNat X /\ pNat Y) /\ paLT X Y -> paLT X (ms Y)" (proof (by lia :cert ((0 1)))))
		(theorem F lpnLtSelf ((X class)) #"pNat X -> paLT X (ms X)" (proof (by lia)))
		(theorem F lpnLtNot ((X class)) #"pNat X -> ~ paLT X X" (proof (by lia)))
		# what `lpm_fresh` says of 1 name, and what it takes
		(theorem F lpnFreshAt ((D F Y class) (x set) (hy #"xSet Y")) #"lpm_fresh D F /\ pr x Y e. D -> pNat x /\ paLT x F"
			(inst '(x1 y1) `(x ,(the 'y 'hy)) '(Lsyl anr anl)
				(λ (p)
					(let ((is `(sylc xPairEq ,(sym (at 2 1)) ,(sym (at 2 2)))))
						`(mpbid (aneqd (Lsyl bNatCong ,(at 2 1)) (Lsyl word_ltCongL ,(at 2 1)))
							(! Lsyl _ _ _ (! anl _ #"A. z1 (pr x1 z1 e. D -> y1 = z1)") (Lmpd (sylc xElL ,is ,(snd (up 2))) ,p)))))))
		(theorem F lpnFreshNat ((D F class)) #"lpm_fresh D F -> pNat F" (with-dummies (x1 y1 z1) 'anl))
		(theorem F lpnNewNot ((D X W class) (hw #"xSet W")) #"lpm_new D X -> ~ pr X W e. D"
			`(con3 (!! xPut y hw (sylc xElL (sylc xPairEq ,refl (opsSym anr)) anl))))
		(theorem F lpnFreshOne ((D F Y Z class) (x set) (hy #"xSet Y") (hz #"xSet Z")) #"lpm_fresh D F /\ (pr x Y e. D /\ pr x Z e. D) -> Y = Z"
			(inst '(x1 y1) `(x ,(the 'y 'hy)) '(Lsyl anr anl)
				(λ (p)
					(let ((is (λ (i j) `(sylc xPairEq ,(sym (at 3 i)) ,(sym (at 3 j))))))
						`(!! opsUse z1 (La1i hz)
							,(tr (sym (at 3 2)) (tr `(Lmpd (sylc xElL ,(is 1 3) ,(snd (snd (up 3)))) (Lsyl (!! eal z1) ,(snd `(Lmpd (sylc xElL ,(is 1 2) ,(fst (snd (up 3)))) ,(down p))))) (at 3 3))))))))
		(theorem F lpnFreshIn ((D F class) (G wff) (bound x y z set) (n #"G -> pNat F") (a #"G /\ pr x y e. D -> pNat x /\ paLT x F")
				(o #"(G /\ pr x y e. D) /\ pr x z e. D -> y = z"))
			#"G -> lpm_fresh D F" '(iand n (!! iald x (!! iald y (exp (iand a (!! iald z (exp o))))))))
		(theorem F lpnFreshNot ((D F class) (n y set)) #"(lpm_fresh D F /\ n = F) /\ pr F y e. D -> mz = u1"
			`(sylc absurd (Lsyl lpnLtNot (Lsyl lpnFreshNat ,(up 2)))
				(mpbid (Lsyl word_ltCongL ,(at 2 1)) (Lsyl anr (Lsyl (lpnFreshAt xSetS) (iand ,(up 2) (sylc xElL (sylc xPairEq ,(sym (at 2 1)) ,refl) anr)))))))
		(theorem F lpnFreshNew ((D F class)) #"lpm_fresh D F -> lpm_new D F"
			`(!! opsUse n1 (Lsyl ws_natSet lpnFreshNat) (Lsyl inot (exp (sylc absurd (La1i ,(ne 0 1))
				(imp (Lcom12 (!! eex y1 (Lcom12 (exp lpnFreshNot))))))))))

		# the names D with one more
		(define (of p) `(Lsyl (lpnSetOf xSetS xSetS) ,p))
		(define (lt-as is p) `(mpbird (aneqd (Lsyl bNatCong ,is) (Lsyl word_ltCongL ,is)) ,p))
		(define (one-value d)
			(cases* (of (at 2 1))
				(cases* (of (at 3 2)) (to (snd (at 2 1)) (snd 'anr)) `(sylc absurd ,(fst 'anr) ,(fst (at 2 1))))
				(cases* (of (at 3 2)) `(sylc absurd ,(fst (at 2 1)) ,(fst 'anr))
					`(Lsyl (lpnFreshOne xSetS xSetS) (iand ,(d (up 4)) (iand ,(snd (at 2 1)) ,(snd 'anr)))))))
		(theorem F lpnFreshSet ((D F V class)) #"lpm_fresh D F -> lpm_fresh (yb_set D F V) (ms F)"
			`(!! lpnFreshIn x y z (Lsyl pSuccNat lpnFreshNat)
				,(let ((nat (λ (d) `(Lsyl lpnFreshNat ,(up d)))))
					(cases* (of 'anr) (lt-as (fst 'anr) `(iand ,(nat 2) (Lsyl lpnLtSelf ,(nat 2))))
						`(Lmpd (Lsyl (lpnFreshAt xSetS) (iand ,(up 2) ,(snd 'anr))) (exp (iand ,(fst 'anr) (Lsyl lpnLtS (iand (iand ,(fst 'anr) ,(nat 3)) ,(snd 'anr))))))))
				,(one-value (λ (p) p))))
		(theorem F lpnFreshFirst ((D F V class)) #"lpm_fresh D F /\ paLT mz F -> lpm_fresh (yb_set D mz V) F"
			`(!! lpnFreshIn x y z (Lsyl lpnFreshNat anl)
				,(cases* (of 'anr) (lt-as (fst 'anr) `(iand (La1i pZeroNat) ,(snd (up 2)))) `(Lsyl (lpnFreshAt xSetS) (iand ,(fst (up 2)) ,(snd 'anr))))
				,(one-value fst)))
		(theorem F lpnStays ((D A V X W class) (hx #"xSet X") (hw #"xSet W")) #"lpm_new D A /\ pr X W e. D -> pr X W e. yb_set D A V"
			`(Lsyl (lpnSetIn hx hw) (orrd (iand (Lsyl inot (exp (sylc absurd (Lsyl (lpnNewNot hw) ,(fst (up 1)))
				(sylc xElL (sylc xPairEq anr ,refl) ,(snd (up 1)))))) anr))))
		(theorem F lpnHere ((D A W class) (ha #"xSet A") (hw #"xSet W")) #"pr A W e. yb_set D A W" '(ax_mp (orl (iani mEqId mEqId)) (lpnSetIn ha hw)))

		# -- Inductions by the rules of the states. That what R derives, S derives too, where G holds
		(def F local lpnTo ((G wff) (S class) (dummy x set)) class #"{x | G -> sx_ind S x}")
		(theorem F lpnToAll ((G wff) (S class) (i set) (bound z w set)) #"A. z (z es. i -> z ec. lpnTo G S) /\ G -> A. w (w es. i -> w ec. sxuOf S)"
			`(!! iald w (exp (Lsyl (bi2i (ax_mp mEqId (!! indBeta x sx_indCong)))
				(Lmpd ,(snd (up 1)) (Lsyl (bi1i (ax_mp mEqId (!! indBeta x (imeq2d sx_indCong)))) (sylc (!! sx_hypAt z) ,(fst (up 1)) anr)))))))
		(theorem F lpnInd ((G wff) (R S X class) (bound i y z set) (h #"(A. z (z es. i -> z ec. sxuOf S) /\ iterEdge i y R) /\ G -> sx_ind S y"))
			#"sx_ind R X /\ G -> sx_ind S X"
			`(imp (Lsyl (!! sx_abE x v (imeq2d sx_indCong)) (!! sx_indInd2 i y w
				(exp (Lsyl (bi2i (ax_mp mEqId (!! indBeta x (imeq2d sx_indCong)))) (exp (Lsyl h (iand (iand (Lsyl (!! lpnToAll w z)(iand ,(fst 'anl) anr)) ,(snd 'anl)) anr)))))))))))
