# A new object becomes the first root and the first argument
(define-library (backend collector proof newroot)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst any-set)
		(only (backend collector proof cells) eight)
		(prefix (only (backend collector proof renames) F) backend/collector/proof/renames:)
		(prefix (only (backend collector proof walk) F) backend/collector/proof/walk:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/newroot"))
		(import-unit F backend/collector/proof/renames:F)
		(import-unit F backend/collector/proof/walk:F)
		(define str string-append)

		# --An object is a set for any name: a pair with what is none is the pair of the 1st twice
		(theorem F cge_pairNone ((A N class)) #"~ xSet N -> pr A N = pr A A"
			(named '(!! mAbsCond z (oreqd (La1i Lbiid) (!! aleqd y (bieq2d (ibid
				(eord (exp (orld anr)) (exp (sylc absurd anl (!! xPut a xSetS (mEqTrd anr anlr)))))
				(La1i (eori orl orl)))))))))
		(theorem F cge_objSet ((N class)) #"xSet (yo_ofObj N)"
			(let ((one (num 1)))
				(named `(cases (!! eex n (!! xPut z ,(pS one V) (mEqTrd anr (Lsyl xEq2 anl)))) (sylc cge_setOf cge_pairNone (La1i ,(pS one one)))))))

		# --The first root
		(theorem F cge_placeZero ((X I class)) #"pNat X /\ I = mz -> pAdd X (pMul u8 I) = X"
			`(mEqTrd (sylc pAddEq ,same (mEqTrd (sylc pMulEq ,same anr) (Lsyl pMul0 ,eight))) (Lsyl pAdd0 anl)))
		(theorem F cge_placeOff_ ((X I class)) #"(pNat X /\ pNat I) /\ paLT mz I -> ~ paLT (pAdd X (pMul u8 I)) (pAdd X u8)" (proof (by lia :cert ((0 8)))))
		(theorem F cge_placeOff ((X class) (i set)) #"(pNat X /\ finiteNat i) /\ ~ i = mz -> (pNat X /\ pNat (pAdd X (pMul u8 i))) /\ obl_clear X u8 (pAdd X (pMul u8 i)) u8"
			`(iand (iand anll (sylc pAddNat anll (sylc pMulNat ,eight (Lsyl indNatCv anlr))))
				(orld (Lsyl cge_placeOff_ (iand (iand anll (Lsyl indNatCv anlr)) (sylc ordNonzero (Lsyl indNatCv anlr) anr))))))
		(theorem F cge_belowPos ((R class) (i set)) #"paLT mz R -> (i = mz \/ word_below R i <-> word_below R i)"
			`(ibid (eord (exp (iand (Lsyl (!! opsUseNat z (La1i pZeroNat) (mpbird (Lsyl bFin (Lsyl (bi1i mSetEq) (mEqTrd anl (opsSym anrr)))) anrl)) anr) (mpbird (Lsyl word_ltCongL anr) anl))) (La1i Lid)) (La1i orr)))
		(theorem F pub cgr_rootsMade ((W U L A B X Z R N class))
			(str #"(cgc_sent W L A X Z R /\ (cgc_fills Z R /\ paLT mz R)) /\ ((pNat X /\ obl_more A B) /\ (obl_entry B N N /\ mem_raw_storeRel W X u8 N U)) -> "
				#"cgc_sent U L B X (yb_set Z mz (yo_ofObj N)) R /\ cgc_fills (yb_set Z mz (yo_ofObj N)) R")
			(let* ((g (λ (d . path) (apply pth (cons (up d) path)))) (nat (λ (d) (g d 'anr 'anl 'anl))) (entry (λ (d) (g d 'anr 'anr 'anl))) (store (λ (d) (g d 'anr 'anr 'anr)))
					(n=N '(Lsyl anr anlr)) (y=N `(mEqTrd anr ,n=N))
					# the context: that, I and X, the case, a name N for the object, and Y = N
					(first `(!! opsUseNat n (Lsyl anl (Lsyl anr ,(fst (entry 2)))) (!! xPut y ,V (iand
						(Lsyl cgs_anyObj (iand (mpbird ,(congr 'congr_yb_bits same y=N) ,(fst (entry 4))) (iand
							(sylc xElL ,(congr 'congr_pr `(opsSym ,n=N) `(opsSym ,y=N)) ,(snd (entry 4)))
							(mEqTrd ,(snd (at 4 2)) (Lsyl xEq2 (opsSym ,n=N))))))
						(mpbird ,(congr 'congr_cgc_word same `(Lsyl cge_placeZero (iand ,(nat 4) ,(fst (at 4 2)))) y=N) ,(mps 'mem_raw_storeLoad (nat 4) (store 4)))))))
					(other `(Lmpd ,(mps '(!! cgs_exKeep y) `(iand (Lsyl cge_placeOff (iand (iand ,(nat 2) (Lsyl anl ,(mps '(!! cgs_fillsBelow i x) (g 2 'anl 'anr 'anl) 'anrr))) anrl)) ,(store 2))
							(mps '(!! cge_sentAt i x y) (g 2 'anl 'anl) `(iand anrr ,(snd (at 2 1)))))
						(!! eximd y (exp (iand ,(mps 'obl_valMore (g 3 'anr 'anl 'anr) 'anrl) anrr))))))
				(named `(iand
					,(all '(i x) `(exp (Lmpd (Lsyl (bi1i (obl_setAt ,V ,V)) anrl) (eord (exp ,first) (exp ,other)))))
					(Lsyl (cge_fillsSet cge_objSet) (iand ,(g 0 'anl 'anr 'anl) (!! iald i (Lsyl cge_belowPos ,(g 0 'anl 'anr 'anr)))))))))

		# --The first argument
		(define at-any #"(pr j (pr yo_any x) e. E /\ pr j k e. F)")
		(def F local cge_past ((F E class) (dummy j x k set)) wff (str "A. j A. x A. k (" at-any #" /\ ~ j = mz -> pNat k /\ ~ k = mz)"))
		(theorem F cge_pastAt ((F E class) (bound j x k set)) (str "cge_past F E -> " at-any #" /\ ~ j = mz -> pNat k /\ ~ k = mz") (named (inst '(j x k))))
		(theorem F cge_rootedMade ((Z F E N class)) #"(abp_ybMap F /\ (pr mz mz e. F /\ cgr_rooted Z mz F E)) /\ cge_past F E -> cgr_rooted (yb_set Z mz (yo_ofObj N)) mz F (yb_set E mz (pr yo_any (yo_ofObj N)))"
			(let* ((g (λ (d . path) (apply pth (cons (up d) path))))
					(k=0 (mps `(abpD_mapAt ,(num 0) ,V ,(num 0)) (g 2 'anl 'anl) '(sylc xElL (Lsyl xEq1 anrl) (Lsyl anr anlr)) (g 2 'anl 'anr 'anl)))
					(past (mps '(!! cge_pastAt j x k) (g 2 'anr) '(iand (iand anrr (Lsyl anr anlr)) anrl))))
				(named (all '(j x k) `(exp (Lmpd (Lsyl (bi1i (obl_setAt ,V ,(pS any-set V))) anrl) (eord
					(exp (mpbird (La1i (obl_setAt cge_sumSet ,V)) (orld (iand (mEqTrd (sylc pAddEq ,same ,k=0) (La1i (ax_mp pZeroNat pAdd0)))
						,(snd `(xInjD ,any-set ,V ,any-set cge_objSet anrr))))))
					(exp (mpbird (La1i (obl_setAt cge_sumSet ,V)) (orrd (iand
						(mpbird (noteqd (Lsyl Teqeq1 (Dadd01 ,(fst past)))) ,(snd past))
						,(mps '(!! cge_rootedAt j x k) (g 2 'anl 'anr 'anr) '(iand anrr (Lsyl anr anlr))))))))))))))
		(theorem F pub cgr_rootedMade ((Z F E N class) (bound j x k set))
			(str #"abp_ybMap F /\ (pr mz mz e. F /\ cgr_rooted Z mz F E) -> A. j A. x A. k (" at-any #" /\ ~ j = mz -> pNat k /\ ~ k = mz) -> "
				"cgr_rooted (yb_set Z mz (yo_ofObj N)) mz F (yb_set E mz (pr yo_any (yo_ofObj N)))")
			(named '(exp cge_rootedMade)))

		# --The arguments counted from 1, with the object before them
		(theorem F cge_oneUp ((i j set)) #"i = ms j -> (i = u1 <-> j = mz)"
			`(ibid (exp (!! opsUse z (La1i ,(num 0)) (mEqTrd (Lsyl (bi1i obl_msInj) (mEqTrd (opsSym anll) (mEqTrd anlr (mEqTrd (La1i Tb10) (Lsyl Tsuceq (opsSym anr)))))) anr)))
				(exp (mEqTrd anl (mEqTrd (Lsyl Tsuceq anr) (La1i (ax_mp Tb10 Teqcom)))))))
		(theorem F cge_setUp ((K V class)) #"T. -> yb_set (sxd_from1 (sxd_from1 K)) u1 V = sxd_from1 (sxd_cons V K)"
			(let ((set-at `(obl_setAt ,V ,V)))
				(named `(Lsyl (!! obl_relEq a b c d) ,(all '(i w) `(ibid
					(exp (Lmpd (Lsyl (bi1i ,set-at) anr) (eord
						(exp (Lsyl (bi2i (!! sxd_from1At j)) (!! xPut j ,(num 0) (iand
							(mEqTrd (Lsyl anl anlr) (mEqTrd (La1i Tb10) (Lsyl Tsuceq (opsSym anr)))) (mpbird (Lsyl obl_consZero anr) (Lsyl anr anlr))))))
						(exp (Lmpd (Lsyl (bi1i (!! sxd_from1At j)) anrr) (!! opsElim j (exp (Lmpd (Lsyl (bi1i (!! sxd_from1At l)) anrr) (!! opsElim l (exp
							(mpbird (Lsyl obl_fromUp (Lsyl anl anlr)) (mpbird (Lsyl obl_consUp anrl) anrr))))))))))))
					(exp (Lmpd (Lsyl (bi1i (!! sxd_from1At j)) anr) (!! opsElim j (exp (mpbird (La1i ,set-at)
						(Lmpd (Lsyl (bi1i (!! sxd_consAt l)) anrr) (eord
							(exp (orld (iand (mpbird (Lsyl cge_oneUp (Lsyl anl anlr)) anrl) anrr)))
							(!! opsElim l (exp (orrd (iand
								(mpbird (noteqd (Lsyl cge_oneUp (Lsyl anl anlr))) (mpbird (noteqd (Lsyl Teqeq1 anrl)) (La1i obl_msNe)))
								(mpbird (Lsyl obl_fromUp (Lsyl anl anlr)) (mpbird (Lsyl obl_fromUp anrl) anrr)))))))))))))))))))
		(theorem F pub cgr_newArgs ((G N O class)) #"yo_newArgs G (sxd_from1 (sxd_from1 N)) O = sxd_from1 (sxd_cons (pr yo_any (yo_ofObj O)) (yb_args G N))"
			(named `(ax_mp tru (mEqTrd ,(congr 'congr_yb_set '(mEqTrd cgr_argsUp1 (Lsyl sxd_from1Eq cgr_argsUp1)) same same) cge_setUp))))
		))
