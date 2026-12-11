# Transpiled once from R3.1.1/stage/R2.2-zf.1b/core/pair.mm1 at 2b1af38; this is the source
(define-library (R3.1.1 stage R2.2-zf.1b core pair)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.1 stage R2.2-zf.1a zf1a) F) R3.1.1/stage/R2.2-zf.1a/zf1a:))
	(export F)
	(begin
		(define F (unit "R3.1.1/stage/R2.2-zf.1b/core/pair"))
		(import-unit F R3.1.1/stage/R2.2-zf.1a/zf1a:F)
		# Class pair: the marker `mz` and tagged Kuratowski pairs `(mz, a)`, `(ms mz, b)`; projections need no sethood
		(def F ws_pr ((A B class) (dummy a p t set)) class
			#"{p | zEmpty p \/ E. t E. a (zOp t a p /\ ((t = mz /\ a ec. A) \/ (t = ms mz /\ a ec. B)))}")
		(def F ws_fst ((P class) (dummy a p t set)) class #"{a | E. t E. p (t = mz /\ zOp t a p /\ p ec. P)}")
		(def F ws_snd ((P class) (dummy a p t set)) class
			#"{a | E. t E. p (t = ms mz /\ zOp t a p /\ p ec. P)}")
		# `A` denotes a set
		(def F ws_isSet ((A class) (dummy a set)) wff #"E. a a = A")
		(theorem F ws_prAt ((A B class) (x set) (bound t a set))
			#"x ec. ws_pr A B <-> zEmpty x \/ E. t E. a (zOp t a x /\ ((t = mz /\ a ec. A) \/ (t = ms mz /\ a ec. B)))"
			(fresh '(mBeta @ oreqd emptyArg @ !! exeqd t @ !! exeqd a @ aneq1d opOut)))
		(theorem F ws_fstAt ((P class) (x set) (bound t p set))
			#"x ec. ws_fst P <-> E. t E. p (t = mz /\ zOp t x p /\ p ec. P)"
			(fresh '(mBeta @ !! exeqd t @ !! exeqd p @ aneq1d @ aneq2d fOpR)))
		(theorem F ws_sndAt ((P class) (x set) (bound t p set))
			#"x ec. ws_snd P <-> E. t E. p (t = ms mz /\ zOp t x p /\ p ec. P)"
			(fresh '(mBeta @ !! exeqd t @ !! exeqd p @ aneq1d @ aneq2d fOpR)))
		(theorem F ws_tagNe ((t set)) #"t = mz -> ~ t = ms mz"
			'(mtd (La1i (pPeano1 pZeroNat)) (Lcom12 Teqtr3)))
		(theorem F ws_inPrL ((A B class) (bound t a p set))
			#"zOp t a p -> t = mz -> a ec. A -> p ec. ws_pr A B"
			'(exp @ exp @ Lsyl (bi2i ws_prAt) @ orrd @ Lsyl (!! iex t) @ Lsyl (!! iex a) @ iand anll @ orld @
				iand anlr anr))
		(theorem F ws_inPrR ((A B class) (bound t a p set))
			#"zOp t a p -> t = ms mz -> a ec. B -> p ec. ws_pr A B"
			'(exp @ exp @ Lsyl (bi2i ws_prAt) @ orrd @ Lsyl (!! iex t) @ Lsyl (!! iex a) @ iand anll @ orrd @
				iand anlr anr))
		(theorem F ws_inFst ((P class) (a set) (bound t p set))
			#"t = mz -> zOp t a p -> p ec. P -> a ec. ws_fst P"
			'(exp @ exp @ Lsyl (bi2i ws_fstAt) @ Lsyl (!! iex t) @ Lsyl (!! iex p) Lid))
		(theorem F ws_inSnd ((P class) (a set) (bound t p set))
			#"t = ms mz -> zOp t a p -> p ec. P -> a ec. ws_snd P"
			'(exp @ exp @ Lsyl (bi2i ws_sndAt) @ Lsyl (!! iex t) @ Lsyl (!! iex p) Lid))
		(theorem F ws_fstPrR ((A B class) (bound a set)) #"a ec. A -> a ec. ws_fst (ws_pr A B)"
			(fresh
				'(!! opsUse t (La1i emptySet) @ !! opsUse p (La1i orderedPairExists) @ Lmpd
					(Lmpd anll (sylc ws_inPrL anr (Lsyl mZeroBridge anlr)))
					(sylc ws_inFst (Lsyl mZeroBridge anlr) anr))))
		(theorem F ws_oneSet ((bound e t set)) #"zEmpty e -> zSucc e t -> t = ms mz"
			'(exp @ mEqTrd (Lsyl mSuccBridge anr) (Lsyl Tsuceq (Lsyl mZeroBridge anl))))
		(theorem F ws_sndPrR ((A B class) (bound a set)) #"a ec. B -> a ec. ws_snd (ws_pr A B)"
			(fresh
				'(!! opsUse e (La1i emptySet) @ !! opsUse t (La1i successorExists) @ !! opsUse p
					(La1i orderedPairExists) @ Lmpd
					(Lmpd an3l (sylc ws_inPrR anr (sylc ws_oneSet anllr anlr)))
					(sylc ws_inSnd (sylc ws_oneSet anllr anlr) anr))))
		(theorem F ws_prElimL ((A B class) (t a p set)) #"t = mz -> zOp t a p -> p ec. ws_pr A B -> a ec. A"
			(fresh
				'(exp @ exp @ Lmpd (Lsyl (bi1i ws_prAt) anr) @ eord (Lsyl absurd (Lsyl opNonEmpty anlr)) @
					Lcom12 @ !! eex u @ !! eex b @ Lcom12 @ exp @ Lmpd (sylc opInject (Lsyl anlr anl) anrl) @
					exp @ Lmpd (Lsyl anrr anl) @ eord (exp @ sylc ax_8b (Lsyl eqcom (Lsyl anrr anl)) anrr)
					(exp @ sylc absurd (Lsyl ws_tagNe @ mpbid (Lsyl bEqSet1 (Lsyl anrl anl)) an5l) anrl))))
		(theorem F ws_prElimR ((A B class) (t a p set))
			#"t = ms mz -> zOp t a p -> p ec. ws_pr A B -> a ec. B"
			(fresh
				'(exp @ exp @ Lmpd (Lsyl (bi1i ws_prAt) anr) @ eord (Lsyl absurd (Lsyl opNonEmpty anlr)) @
					Lcom12 @ !! eex u @ !! eex b @ Lcom12 @ exp @ Lmpd (sylc opInject (Lsyl anlr anl) anrl) @
					exp @ Lmpd (Lsyl anrr anl) @ eord
					(exp @ sylc absurd (Lsyl ws_tagNe anrl) @ mpbid (Lsyl bEqSet1 (Lsyl anrl anl)) an5l)
					(exp @ sylc ax_8b (Lsyl eqcom (Lsyl anrr anl)) anrr))))
		(theorem F ws_fstPrF ((A B class) (a set)) #"a ec. ws_fst (ws_pr A B) -> a ec. A"
			(fresh '(Lsyl (!! eex t @ !! eex p @ imp @ imp ws_prElimL) (bi1i ws_fstAt))))
		(theorem F ws_sndPrF ((A B class) (a set)) #"a ec. ws_snd (ws_pr A B) -> a ec. B"
			(fresh '(Lsyl (!! eex t @ !! eex p @ imp @ imp ws_prElimR) (bi1i ws_sndAt))))
		(theorem F pub ws_fstPr ((A B class)) #"ws_fst (ws_pr A B) = A"
			(fresh '(mpbir df_cleq @ !! ax_gen x @ ibii ws_fstPrF ws_fstPrR)))
		(theorem F pub ws_sndPr ((A B class)) #"ws_snd (ws_pr A B) = B"
			(fresh '(mpbir df_cleq @ !! ax_gen x @ ibii ws_sndPrF ws_sndPrR)))
		(theorem F pub ws_prEq ((A B C D class)) #"A = C -> B = D -> ws_pr A B = ws_pr C D"
			(fresh
				'(exp @ mAbsCond @ oreq2d @ !! exeqd t @ !! exeqd a @ aneq2d @ oreqd
					(aneq2d (Lsyl bCEval anl)) (aneq2d (Lsyl bCEval anr)))))
		(theorem F pub ws_fstEq ((P Q class)) #"P = Q -> ws_fst P = ws_fst Q"
			(fresh '(mAbsCond @ !! exeqd t @ !! exeqd p @ aneq2d bCEval)))
		(theorem F pub ws_sndEq ((P Q class)) #"P = Q -> ws_snd P = ws_snd Q"
			(fresh '(mAbsCond @ !! exeqd t @ !! exeqd p @ aneq2d bCEval)))
		(theorem F pub ws_prInj ((A B C D class)) #"ws_pr A B = ws_pr C D -> A = C /\ B = D"
			'(iand (mEqTrd (La1i (Teqcom ws_fstPr)) (mEqTrd ws_fstEq (La1i ws_fstPr)))
				(mEqTrd (La1i (Teqcom ws_sndPr)) (mEqTrd ws_sndEq (La1i ws_sndPr)))))
		(theorem F ws_prNeE ((A B class) (e set)) #"zEmpty e -> ~ ws_pr A B = mz"
			(fresh '(mtd (La1i mNoBits) @ exp @ mpbid (Lsyl bCEval anr) (Lsyl (Lsyl (bi2i ws_prAt) orl) anl))))
		(theorem F pub ws_prNe ((A B class)) #"~ ws_pr A B = mz"
			(fresh '(!! eex e ws_prNeE emptySet)))
		(theorem F ws_hullUpL ((a b u U set) (bound y z set))
			#"upair a b u -> A. y (E. z (y es. z /\ z es. u) -> y es. U) -> incl a U"
			(fresh
				'(alimd @ Lsyl imim1 @ exp @ !! put z @ exp @ iand (sylc ax_9 (Lsyl eqcom anl) anrr)
					(sylc memberFlip anl (Lsyl upLeft anrl)))))
		(theorem F ws_hullUpR ((a b u U set) (bound y z set))
			#"upair a b u -> A. y (E. z (y es. z /\ z es. u) -> y es. U) -> incl b U"
			(fresh
				'(alimd @ Lsyl imim1 @ exp @ !! put z @ exp @ iand (sylc ax_9 (Lsyl eqcom anl) anrr)
					(sylc memberFlip anl (Lsyl upRight anrl)))))
		(theorem F ws_hull2 ((a b set) (bound U set)) #"E. U (incl a U /\ incl b U)"
			(fresh
				'(!! eex u (mpi (! ax_un U y z u) @ !! eximd U @ exp @ iand (imp ws_hullUpL) (imp ws_hullUpR))
					pairExists)))
		(theorem F ws_inclTr ((A B C set)) #"incl A B -> incl B C -> incl A C"
			(fresh '(exp @ !! iald i @ exp @ sylc inclAt (Lsyl anr anl) (sylc inclAt (Lsyl anl anl) anr))))
		(theorem F ws_prBound ((a b O P Q set) (bound e o t set))
			#"incl a O /\ incl b O /\ zEmpty e /\ zSucc e o /\ e es. O /\ o es. O /\ iPowerBound O P /\ iPowerBound P Q -> t ec. ws_pr a b -> t es. Q"
			(fresh
				'(exp @ Lmpd (Lsyl (bi1i ws_prAt) anr) @ eord
					(exp @ sylc bsPowerAt (Lsyl anr anll) (Lsyl emptySub anr)) @ Lcom12 @ !! eex u @ !! eex x
					@ Lcom12 @ exp @ Lmpd anrr @ eord
					(exp @ Lmpd (Lsyl anrl anl) @ bsOp (Lsyl anlr (Lsyl anll anl)) (Lsyl anr (Lsyl anll anl))
						(sylc memberFlip
							(Lsyl (bi1i mSetEq) @ sylc Teqtr4 (Lsyl anl anr) @ Lsyl mZeroBridge @ Lsyl
								(Lsyl anr an5l) (Lsyl anll anl)) (Lsyl (Lsyl anr an3l) (Lsyl anll anl)))
						(sylc inclAt (Lsyl (Lsyl anl an6l) (Lsyl anll anl))
							(Lsyl (bi1i mMember) (Lsyl anr anr))))
					(exp @ Lmpd (Lsyl anrl anl) @ bsOp (Lsyl anlr (Lsyl anll anl)) (Lsyl anr (Lsyl anll anl))
						(sylc memberFlip
							(Lsyl (bi1i mSetEq) @ sylc Teqtr4 (Lsyl anl anr) @ sylc ws_oneSet
								(Lsyl (Lsyl anr an5l) (Lsyl anll anl)) (Lsyl (Lsyl anr an4l) (Lsyl anll anl)))
							(Lsyl (Lsyl anr anll) (Lsyl anll anl)))
						(sylc inclAt (Lsyl (Lsyl anr an6l) (Lsyl anll anl))
							(Lsyl (bi1i mMember) (Lsyl anr anr)))))))
		(theorem F ws_prSetS ((a b set) (bound s set)) #"E. s s = ws_pr a b"
			(fresh
				'(!! eex e
					(!! opsUse o (La1i successorExists) @ !! opsUse U (La1i ws_hull2) @ !! opsUse V
						(La1i (! hullExists U e V)) @ !! opsUse O (La1i (! hullExists V o O)) @ !! opsUse P
						(La1i powerBound) @ !! opsUse Q (La1i powerBound) @ Lsyl bsSep @ !! iald t @ Lsyl
						ws_prBound @ iand
						(iand
							(iand
								(iand (iand (iand (iand (sylc ws_inclTr (sylc ws_inclTr (Lsyl anl (Lsyl anr an4l)) (Lsyl anl (Lsyl anr an3l))) (Lsyl anl (Lsyl anr anll))) (sylc ws_inclTr (sylc ws_inclTr (Lsyl anr (Lsyl anr an4l)) (Lsyl anl (Lsyl anr an3l))) (Lsyl anl (Lsyl anr anll)))) (Lsyl anl an5l)) (Lsyl anr an5l)) (sylc inclAt (Lsyl anl (Lsyl anr anll)) (Lsyl anr (Lsyl anr an3l))))
								(Lsyl anr (Lsyl anr anll))) anlr) anr) emptySet)))
		(theorem F pub ws_prSet ((A B class)) #"ws_isSet A -> ws_isSet B -> ws_isSet (ws_pr A B)"
			(fresh
				'(exp @ !! opsUse a anl @ !! opsUse b (Lsyl anr anl) @ !! opsUse s (La1i ws_prSetS) @ Lsyl
					(!! iex s) @ mEqTrd anr (sylc ws_prEq (Lsyl anlr anl) (Lsyl anr anl)))))
		(theorem F pub ws_natSet ((A class)) #"pNat A -> ws_isSet A"
			(fresh '(eximi anr)))
		(theorem F pub ws_setSet ((a set)) #"ws_isSet a"
			(fresh '(!! put x (a1d (bi2i mSetEq)) (! mEqId (cv a)))))
		# `A` if `p`, else `B`
		(def F ws_if ((p wff) (A B class) (dummy x set)) class #"{x | (p /\ x ec. A) \/ (~ p /\ x ec. B)}")
		(theorem F ws_elCong ((A class) (a b set)) #"a =s b -> (a ec. A <-> b ec. A)"
			'(ibid ax_8b (Lsyl ax_8b eqcom)))
		(theorem F ws_ifAt ((p wff) (A B class) (x set))
			#"x ec. ws_if p A B <-> (p /\ x ec. A) \/ (~ p /\ x ec. B)"
			(fresh '(mBeta @ oreqd (aneq2d ws_elCong) (aneq2d ws_elCong))))
		(theorem F pub ws_ifT ((p wff) (A B class)) #"p -> ws_if p A B = A"
			(fresh '(Lsyl (bi2i df_cleq) @ !! iald x @ syl5bb ws_ifAt @ bitrd (Lsyl bior2 (Lcon2 anl)) bian1)))
		(theorem F pub ws_ifF ((p wff) (A B class)) #"~ p -> ws_if p A B = B"
			(fresh '(Lsyl (bi2i df_cleq) @ !! iald x @ syl5bb ws_ifAt @ bitrd (Lsyl bior1 (con3 anl)) bian1)))
		(theorem F pub ws_ifEq ((p q wff) (A B C D class))
			#"(p <-> q) -> A = C -> B = D -> ws_if p A B = ws_if q C D"
			(fresh
				'(exp @ exp @ mAbsCond @ oreqd (aneqd (Lsyl anl anl) (Lsyl bCEval (Lsyl anr anl)))
					(aneqd (noteqd (Lsyl anl anl)) (Lsyl bCEval anr)))))))
