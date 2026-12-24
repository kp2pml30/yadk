# A list with 1 content of each place from what a class has there, and a list with 1 content changed
(define-library (backend collector proof picks)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst)
		(prefix (only (backend collector proof cells) F) backend/collector/proof/cells:)
		(prefix (only (backend object proof grow) F) backend/object/proof/grow:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/picks"))
		(import-unit F backend/collector/proof/cells:F)
		(import-unit F backend/object/proof/grow:F)
		(define str string-append)

		# --A sum is a set, whatever its terms are
		(theorem F cge_finAt ((b c set) (bound x y set)) #"iterEdge b c (relationClass x y (finiteNat x)) <-> finiteNat b" '(!! relationAt x y (exp (Lsyl bFin anl))))
		(theorem F cge_finStable ((a set) (bound x y set)) #"foldStable a stepClass (relationClass x y (finiteNat x))"
			(let ((to (λ (p) `(Lsyl (bi2i (!! cge_finAt x y)) ,p))) (of (λ (p) `(Lsyl (bi1i (!! cge_finAt x y)) ,p))))
				(named `(ax_mp tru (iand ,(all '(e) `(exp ,(to '(Lsyl finiteZero anr))))
					,(all '(n m v w) `(exp (exp (exp ,(to `(sylc finiteStep ,(of (pth (up 2) 'anr)) anlr)))))))))))
		(theorem F cge_addFin ((a b c set)) #"zPlus a b c -> finiteNat b" (named '(Lsyl (bi1i (!! cge_finAt x y)) (ax_mp (!! cge_finStable x y) foldInduction))))
		(theorem F cge_setOf ((A B class)) #"A = B -> xSet B -> xSet A" `(exp (!! opsUse z anr (!! xPut w xSetS (mEqTrd anr (mEqTrd anlr (opsSym ,(pth (up 2) 'anl))))))))
		(define sum #"E. a E. b E. c ((a = A /\ b = B) /\ zPlus a b c)")
		(theorem F cge_addNone ((A B class) (bound a b c set)) (str "~ " sum " -> pAdd A B = mz")
			`(!! iald i (ibid (exp (sylc absurd anl (Lsyl (!! eximi a (!! eximi b (!! eximi c anl))) (Lsyl (bi1i (!! opsBit a b c)) anr))))
				(exp (sylc absurd (La1i mNoBits) anr)))))
		(theorem F cge_addSome ((A B class) (bound a b c set)) (str sum " -> xSet (pAdd A B)")
			'(!! eex a (!! eex b (!! eex c (!! xPut z xSetS (mEqTrd anr (Lsyl (!! opsAddPick a b c anll anlr (Lsyl cge_addFin anr) anr) anl)))))))
		(theorem F pub cge_sumSet ((A B class)) #"xSet (pAdd A B)"
			`(cases (!! cge_addSome a b c) (sylc cge_setOf (!! cge_addNone a b c) (La1i ,(num 0)))))

		# --What is below a number
		(def F local cge_empty ((N class) (dummy i set)) wff #"A. i ~ word_below N i")
		(theorem F cge_emptyAt ((N class) (bound i set)) #"cge_empty N -> ~ word_below N i" (named (inst '(i))))
		(theorem F cge_belowNat ((N class) (i set)) #"word_below N i -> pNat N"
			(named '(Lmpd anr (!! opsElim d (exp (mpbid (Lsyl obl_natC anrr) (sylc pAddNat (Lsyl pSuccNat (Lsyl indNatCv anll)) (Lsyl indNatCv anrl))))))))
		(theorem F cge_emptyNot ((N class)) #"~ pNat N -> cge_empty N" (named '(!! iald i (mtd Lid (La1i cge_belowNat)))))
		(theorem F cge_emptyZero () #"cge_empty mz" (named '(!! ax_gen i (ax_mp tru (mtd (La1i (notnot1 tru)) (exp (sylc absurd (Lsyl ordZeroLeast (Lsyl indNatCv anrl)) anrr)))))))
		(theorem F cge_lessS_ ((N I class)) #"(pNat N /\ pNat I) /\ paLT I N -> paLT I (ms N)" (proof (by lia :cert ((0 1)))))
		(theorem F cge_lastS_ ((N I class)) #"(pNat N /\ pNat I) /\ (paLT I (ms N) /\ ~ paLT I N) -> I = N"
			(let ((n '(Lsyl anl anll)) (i '(Lsyl anr anll)))
				`(Lmpd (sylc ordSuccBound (Lsyl anr anl) (Lsyl anl anr)) (eord
					(exp (mpbid (sylc pPeano2 ,i ,n) anr))
					(exp (sylc absurd (Lsyl anr anlr) (mpbid (sylc ordSucc ,i ,n) anr)))))))
		(theorem F cge_belowS ((n i set)) #"finiteNat n -> (i = n \/ word_below n i <-> word_below (ms n) i)"
			(let ((nats (λ (i) `(iand (Lsyl indNatCv anll) (Lsyl indNatCv ,i)))))
				`(ibid (eord
						(exp (iand (mpbird (Lsyl bFin (Lsyl (bi1i mSetEq) anr)) anl) (mpbird (Lsyl word_ltCongL anr) (Lsyl ordLtSuccSelf (Lsyl indNatCv anl)))))
						(exp (iand anrl (Lsyl cge_lessS_ (iand (iand (Lsyl indNatCv anl) (Lsyl indNatCv anrl)) anrr)))))
					(exp (casesd (exp (orrd (iand (Lsyl anl anlr) anr))) (exp (orld (Lsyl cge_lastS_ (iand ,(nats '(Lsyl anl anlr)) (iand (Lsyl anr anlr) anr))))))))))

		# --A list with the content X at P
		(define (at-set x) `(obl_setAt ,V ,x))
		(theorem F cge_setDom ((Z P X class) (i set) (bound x u set) (hX #"xSet X")) #"E. x pr i x e. yb_set Z P X <-> i = P \/ E. u pr i u e. Z"
			`(ibii (!! eex x (Lsyl (eori (orld anl) (orrd (!! xPut u ,V (sylc xElL (Lsyl xEq2 (opsSym anr)) anlr)))) (bi1i ,(at-set V))))
				(eori (!! xPut x hX (mpbird (La1i ,(at-set V)) (orld Lid)))
					(!! eex u (casesd (exp (!! xPut x hX (mpbird (La1i ,(at-set V)) (orld (iand anlr anr)))))
						(exp (!! xPut x ,V (mpbird (La1i ,(at-set V)) (orrd (iand anlr (sylc xElL (Lsyl xEq2 (opsSym anr)) anll)))))))))))
		(theorem F cge_fillsFun ((S R class) (bound i x y set)) #"cgc_fills S R -> pr i x e. S -> pr i y e. S -> x = y" (named `(Lsyl ,(inst '(i x y)) anl)))
		(theorem F cge_fillsAt ((S R class) (bound i x set)) #"cgc_fills S R -> (E. x pr i x e. S <-> word_below R i)" (named `(Lsyl ,(inst '(i)) anr)))
		(theorem F cge_fillsMake ((S R class) (bound i x y set))
			#"A. i A. x A. y (pr i x e. S -> pr i y e. S -> x = y) /\ A. i (E. x pr i x e. S <-> word_below R i) -> cgc_fills S R" (named 'Lid))
		(def F local cge_adds ((R P Q class) (dummy i set)) wff #"A. i (i = P \/ word_below R i <-> word_below Q i)")
		(theorem F cge_addsAt ((R P Q class) (bound i set)) #"cge_adds R P Q -> (i = P \/ word_below R i <-> word_below Q i)" (named (inst '(i))))
		(theorem F cge_fillsSet ((S R P Q X class) (hX #"xSet X")) #"cgc_fills S R /\ cge_adds R P Q -> cgc_fills (yb_set S P X) Q"
			(let ((of (λ (p) `(Lsyl (bi1i ,(at-set V)) ,p))))
				(named `(Lsyl (!! cge_fillsMake i x y) (iand
					,(all '(i x y) `(exp (exp (Lmpd ,(of 'anlr) (eord
						(exp (Lmpd ,(of 'anlr) (eord (exp (mEqTrd ,(pth (up 1) 'anr 'anr) (opsSym anrr))) (exp (sylc absurd anrl ,(pth (up 1) 'anr 'anl))))))
						(exp (Lmpd ,(of 'anlr) (eord (exp (sylc absurd ,(pth (up 1) 'anr 'anl) anrl))
							(exp ,(mps '(!! cge_fillsFun i x y) (pth (up 4) 'anl) (pth (up 1) 'anr 'anr) 'anrr))))))))))
					,(all '(i) `(bitrd (La1i (!! cge_setDom x u hX)) (bitrd (oreqd (La1i Lbiid) (Lsyl (!! cge_fillsAt i u) anl)) (Lsyl (!! cge_addsAt i) anr)))))))))

		# --The choice, place by place
		(def F local cge_has ((P N class) (dummy i y set)) wff #"A. i (word_below N i -> E. y pr i y e. P)")
		(theorem F cge_hasAt ((P N class) (bound i y set)) #"cge_has P N -> word_below N i -> E. y pr i y e. P" (named (inst '(i))))
		(theorem F cge_hasHere ((P N class) (n set) (bound y set)) #"cge_has P N -> word_below N n -> E. y pr n y e. P"
			`(exp (!! opsUse i (La1i ,V) (Lmpd ,(mps '(!! cge_hasAt i y) 'anll '(mpbird (aneqd (Lsyl bFin (Lsyl (bi1i mSetEq) anr)) (Lsyl word_ltCongL anr)) anlr))
				(!! eximd y (exp (sylc xElL (Lsyl xEq1 anlr) anr)))))))
		(def F local cge_some ((P N class) (dummy z set)) wff #"cge_has P N -> E. z (cgc_fills z N /\ obl_more z P)")
		(define F (congr-lemmas F '((cge_some 2 #t))))
		(theorem F cge_moreEq ((A B C class)) #"A = B /\ obl_more B C -> obl_more A C"
			(named (all '(o v) `(exp ,(mps '(!! obl_moreAt o v) 'anlr '(sylc xElR anll anr))))))
		(theorem F cge_someUse ((P N class) (bound z set)) #"cge_some P N -> cge_has P N -> E. z (cgc_fills z N /\ obl_more z P)" (named 'Lid))
		(theorem F cge_fillsNone ((Z N class)) #"cge_empty N /\ Z = mz -> cgc_fills Z N"
			(named `(Lsyl (!! cge_fillsMake i x y) (iand ,(all '(i x y) '(exp (exp (Lsyl xNone (iand (Lsyl anr anll) anlr)))))
				,(all '(i) `(ibid (!! opsElim x (exp (Lsyl xNone (iand anlr anr)))) (exp (sylc absurd (Lsyl (!! cge_emptyAt i) anll) anr))))))))
		(theorem F cge_moreNone ((Z P class)) #"Z = mz -> obl_more Z P" (named (all '(o v) '(exp (Lsyl xNone Lid)))))
		(theorem F cge_someNone ((P N class)) #"cge_empty N -> cge_some P N"
			(named `(exp (!! xPut z ,(num 0) (iand (Lsyl cge_fillsNone (iand anll anr)) (Lsyl cge_moreNone anr))))))
		(theorem F cge_moreSet ((Z P class) (i y set)) #"obl_more Z P /\ pr i y e. P -> obl_more (yb_set Z i y) P"
			(named (all '(o v) `(exp (Lmpd (Lsyl (bi1i ,(at-set V)) anr) (eord
				(exp (sylc xElL (Lsyl congr_pr (iand (opsSym anrl) (opsSym anrr))) ,(pth (up 2) 'anr)))
				(exp ,(mps '(!! obl_moreAt o v) (pth (up 2) 'anl) 'anrr))))))))
		(theorem F cge_someS ((P class) (bound n set)) #"finiteNat n -> cge_some P n -> cge_some P (ms n)"
			(let ((below (λ (d p) `(mpbid (Lsyl cge_belowS ,(pth (up d) 'anl 'anl)) ,p))))
				(named `(exp (exp (Lmpd
					,(mps '(!! cge_someUse z) 'anlr (all '(i) `(exp ,(mps '(!! cge_hasAt i y) 'anlr (below 1 '(orrd anr))))))
					(!! opsElim z (exp (Lmpd ,(mps '(!! cge_hasHere y) 'anlr (below 1 `(orld ,same))) (!! opsElim y (exp
						(!! xPut w (abp_setSet ,V ,(pS V V)) (iand
							(mpbird ,(congr 'congr_cgc_fills 'anr same) (Lsyl (cge_fillsSet ,V) (iand ,(fst (at 3 1)) ,(all '(i) `(Lsyl cge_belowS ,(pth (up 3) 'anl 'anl))))))
							(Lsyl cge_moreEq (iand anr (Lsyl cge_moreSet (iand ,(snd (at 3 1)) ,(at 3 2))))))))))))))))))
		(theorem F cge_someNat ((P N class)) #"pNat N -> cge_some P N"
			(let ((eq '(Lsyl congr_cge_some (iand (La1i mEqId) Lid))))
				`(!! interpInd x n ,eq ,eq ,eq ,eq (ax_mp cge_emptyZero cge_someNone) (exp (sylc cge_someS (bytes_catFin anl ,same) anr)))))
		(theorem F pub cge_picks ((P N class) (bound i y z set)) #"A. i (word_below N i -> E. y pr i y e. P) -> E. z (cgc_fills z N /\ obl_more z P)"
			(named '(ax_mp (cases cge_someNat (Lsyl cge_someNone cge_emptyNot)) (!! cge_someUse z))))
		))
