# A block ends: its number goes from those that others wait behind to the finished ones, and what the item for it is
(define-library (frontend lisp reader proof closing)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp source machine) flat)
		(only (frontend sx source tac) meet at-of clashed tset)
		(only (frontend lisp reader proof called) keep-word)
		(only (backend baseline proof walk) le)
		(prefix (only (frontend lisp reader proof again) F) frontend/lisp/reader/proof/again:)
		(prefix (only (backend object proof names) F) backend/object/proof/names:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/closing"))
		(import-unit F frontend/lisp/reader/proof/again:F)
		(import-unit F backend/object/proof/names:F)

		# -- 1 more in a set
		(theorem F lrlAddedAt ((T N class) (x set)) #"x ec. lt_add T N <-> x ec. T \/ x = N" '(!! mBeta y (oreqd xClel (Lsyl Teqeq1 (bi2i mSetEq)))))
		(theorem F lrlTakenInC ((T class) (x y set)) "x = y -> (x ec. T <-> y ec. T)" '(Lsyl xClel (bi1i mSetEq)))
		(def F local lrlSome ((G class) (x set) (dummy w set)) wff "E. w pr x w e. G")
		(theorem F lrlSomeC ((G class) (x y set)) "x = y -> (lrlSome G x <-> lrlSome G y)" (proof (by congr)))
		(theorem F lrlSomeMore ((Z X class) (x b set) (hX "xSet X")) #"~ lrlSome Z b -> (lrlSome (yb_set Z b X) x <-> lrlSome Z x \/ x = b)"
			`(ibid
				(exp ,(open 'anr (list '(w1) (cases* `(Lsyl (bi1i (obl_setAt xSetS xSetS)) anr) `(orrd ,(fst 'anr)) `(orld ,(ex '(w1) (snd 'anr)))))))
				(exp ,(cases* 'anr
					(open 'anr (list '(w1) (ex '(w1) `(Lsyl (bi2i (obl_setAt xSetS xSetS)) (orrd (iand
						(Lsyl inot (exp (sylc absurd ,(downs 3 'anl) (mpbid (Lsyl lrlSomeC anr) ,(ex '(w1) (down 'anr)))))) anr))))))
					`(!! xPut w1 hX (Lsyl (bi2i (obl_setAt xSetS xSetS)) (orld (iand ,(down 'anr) anr))))))))
		(theorem F lrlMarkMore ((d class) (k b set)) #"T. -> (pr k mz e. yb_set d b mz <-> pr k mz e. d \/ k = b)"
			`(ibid
				(exp ,(cases* `(Lsyl (bi1i (obl_setAt xSetS ,(num-set 0))) anr) `(orrd ,(fst 'anr)) `(orld ,(snd 'anr))))
				(exp ,(cases* '(La1i em)
					`(Lsyl (bi2i (obl_setAt xSetS ,(num-set 0))) (orld (iand anr ,refl)))
					(cases* (down 'anr) `(Lsyl (bi2i (obl_setAt xSetS ,(num-set 0))) (orrd (iand ,(down 'anr) anr))) `(sylc absurd ,(down 'anr) anr))))))

		# -- The numbers
		(def F local lrlMarks ((D Z class) (dummy k set)) wff #"A. k (pr k mz e. D <-> lrlSome Z k)")
		(theorem F lrlMarksAll ((D Z class) (bound k x set)) #"A. k (pr k mz e. D <-> E. x pr k x e. Z) <-> lrlMarks D Z" 'biid)
		(theorem F lrlMarksMore ((D Z X class) (b set) (hX "xSet X")) #"lrlMarks D Z /\ ~ lrlSome Z b -> lrlMarks (yb_set D b mz) (yb_set Z b X)"
			`(!! iald k1 (bitrd (La1i (ax_mp tru lrlMarkMore)) (bitrd (oreqd (Lsyl (!! eal k1) anl) (La1i biid)) (bicomd (Lsyl (lrlSomeMore hX) anr))))))
		(theorem F lrlTurnOr ((P Q R S wff)) #"(P \/ (Q \/ R)) \/ S <-> (P \/ Q) \/ (S \/ R)"
			`(ibii ,(cases* 'Lid (cases* 'anr '(orld (orld anr)) (cases* 'anr '(orld (orrd anr)) '(orrd (orrd anr)))) '(orrd (orld anr)))
				,(cases* 'Lid (cases* 'anr '(orld (orld anr)) '(orld (orrd (orld anr)))) (cases* 'anr '(orrd anr) '(orld (orrd (orrd anr)))))))
		(theorem F lrlBlocksEnd ((C D Z N X class) (b set) (hX "xSet X")) #"lrlBlocksIn C (lt_add D b) Z N /\ ~ lrlSome Z b -> lrlBlocksIn C D (yb_set Z b X) N"
			(with-dummies (d1 d2 d3) `(!! iald x1 (bitrd (Lsyl (!! eal x1) anl) (bitrd (oreqd (oreqd (La1i biid) (La1i lrlAddedAt)) (La1i biid)) (bitrd (La1i lrlTurnOr)
				(oreqd (La1i biid) (bicomd (Lsyl (lrlSomeMore hX) anr)))))))))
		(theorem F lrlFreshInC ((C D class) (x b set)) "x = b -> (lrl_fresh x C D <-> lrl_fresh b C D)" '(noteqd (oreqd lrlTakenInC lrlTakenInC)))
		(theorem F lrlApartEnd ((C D Z B X class) (b set) (hX "xSet X"))
			#"lrlApart C (lt_add D b) Z B /\ (lrl_fresh b C D /\ ~ lrlSome Z b) -> lrlApart C D (yb_set Z b X) B"
			(let* ((old (λ (p) `(Lsyl (!! eal x1) ,p))) (some `(Lsyl (lrlSomeMore hX) ,(snd (snd 'Lid)))))
				(with-dummies (d1 d2 d3) `(iand
					(!! iald x1 (iand
						(Lsyl inot (exp (sylc absurd ,(down `(Lsyl anl ,(old '(Lsyl anl anl)))) (iand ,(fst 'anr) (Lsyl (bi2i lrlAddedAt) (orld ,(snd 'anr)))))))
						(exp ,(cases* `(mpbid ,(down some) anr)
							`(Lsyl inot (exp (sylc absurd (Lmpd ,(down 'anr) ,(downs 3 `(Lsyl anr ,(old '(Lsyl anl anl))))) (Lmpd anr (orimd (La1i Lid) (exp (Lsyl (bi2i lrlAddedAt) (orld anr))))))))
							`(mpbird (Lsyl lrlFreshInC anr) ,(downs 2 (fst 'anr)))))))
					(!! iald x1 (exp ,(cases* `(Lmpd anr ,(down (old '(Lsyl anr anl))))
						(cases* `(Lsyl (bi1i lrlAddedAt) anr) '(orld anr) `(orrd (mpbird ,(downs 3 some) (orrd anr))))
						`(orrd (mpbird ,(downs 2 some) (orld anr))))))))))
		(def F local lrlOneSideAt ((C D Z class) (x set)) wff #"~ (x ec. C /\ x ec. D) /\ (lrlSome Z x -> ~ (x ec. C \/ x ec. D))")
		(def F local lrlOneSideAll ((C D Z class) (dummy x set)) wff "A. x lrlOneSideAt C D Z x")
		(theorem F lrlOneSideAtC ((C D Z class) (x y set)) "x = y -> (lrlOneSideAt C D Z x <-> lrlOneSideAt C D Z y)"
			'(aneqd (noteqd (aneqd lrlTakenInC lrlTakenInC)) (imeqd lrlSomeC (noteqd (oreqd lrlTakenInC lrlTakenInC)))))
		(theorem F lrlOneSideUse ((C D Z class) (b set)) "lrlOneSideAll C D Z -> lrlOneSideAt C D Z b" (use-all '(x1) '(b) 'lrlOneSideAtC))
		(theorem F lrlApartOnce ((C D Z B class)) "lrlApart C D Z B -> lrlOneSideAll C D Z" (with-dummies (d1 d2) 'anl))
		(theorem F lrlNotIn ((C D Z B class) (b set)) "lrlApart C (lt_add D b) Z B -> ~ lrlSome Z b"
			`(Lsyl inot (exp (sylc absurd (Lmpd anr ,(down '(Lsyl anr (Lsyl lrlOneSideUse lrlApartOnce)))) (La1i (ax_mp (ax_mp (ax_mp mEqId orr) (bi2i lrlAddedAt)) orr))))))
))
