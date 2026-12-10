# Transpiled from R3.2.1/lower/list.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R3.2.1 lower list)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R3.2.1 lower arith) F) R3.2.1/lower/arith:))
	(export F)
	(begin
		(define F (unit "R3.2.1/lower/list.mm1"))
		(import-unit F R3.2.1/lower/arith:F)
		# Statement lists of accepted blocks
		(theorem F lw_lenNat ((L class)) #"pNat (lw_len L)"
			(fresh 'pTheNat))
		(theorem F lwL_foldZ ((z set) (R class) (e set)) #"zEmpty e -> foldVal z R e z"
			(fresh '(!! opsUseZero e2 @ mpbid (Lsyl foldL (sylc zEmptyUnique anr anl)) (Lsyl foldZero anr))))
		(theorem F lw_restZero ((L class) (e l set)) #"zEmpty e -> l = L -> lw_rest L e l"
			(fresh
				'(exp @ !! put z @ exp @ iand (mEqTrd (Lsyl (bi2i mSetEq) anl) (anwr anr))
					(mpbid (Lsyl foldR anl) (Lsyl lwL_foldZ (anwr anl))))))
		(theorem F lwL_cp ((t set) (bound x set)) #"E. x x =s t"
			'(!! put1 x Lid))
		(theorem F lwL_tlAt ((a b set) (bound w set)) #"iterEdge a b lw_tl <-> E. w zOp w b a"
			(fresh '(!! relationAt u v @ exp @ !! exeqd w @ bitrd (Lsyl fOpR anr) (Lsyl opOut anl))))
		(theorem F lwL_tlI ((a b w set)) #"zOp w b a -> iterEdge a b lw_tl"
			(fresh '(sylibr lwL_tlAt (!! put x (bi2d fOpL)))))
		(theorem F lwL_tlFun () #"rightUnique lw_tl"
			(fresh
				'(!! ax_gen x @ !! ax_gen u @ !! ax_gen v @ Lsyl
					(!! eex w @ syl5 (bi1i lwL_tlAt) @ Lcom12 @ !! eex w2 @ Lcom12 @ syl6 anr opInject)
					(bi1i lwL_tlAt))))
		(theorem F lwL_tlEmpty ((a b set)) #"zEmpty a -> ~ iterEdge a b lw_tl"
			(fresh '(Lcon2 @ Lsyl (!! eex w opNonEmpty) (bi1i lwL_tlAt))))
		(def F local lwL_finC ((dummy a b set)) class #"relationClass a b (finiteNat a)")
		(theorem F lwL_finAt ((n v set)) #"iterEdge n v lwL_finC <-> finiteNat n"
			(fresh '(!! relationAt a b @ exp @ Lsyl bFin anl)))
		(theorem F lwL_finStable ((z set) (R class)) #"foldStable z R lwL_finC"
			(fresh
				'(iani (!! ax_gen e (Lsyl (bi2i lwL_finAt) finiteZero))
					(!! ax_gen n @ !! ax_gen m @ !! ax_gen v @ !! ax_gen w @ exp @ a1d @ Lsyl (bi2i lwL_finAt)
						@ sylc finiteStep (Lsyl (bi1i lwL_finAt) anl) anr))))
		(theorem F lwL_foldFin ((z set) (R class) (n v set)) #"foldVal z R n v -> finiteNat n"
			'(Lsyl (bi1i lwL_finAt) (foldInduction lwL_finStable)))
		(theorem F lwL_succW ((bound a b c d set) (z set) (R class) (n m v w set))
			#"a =s n -> b =s m -> c =s v -> d =s w -> foldVal z R n v -> zSucc n m -> iterEdge v w R -> foldVal z R m w"
			'(exp @ exp @ exp @ mpbid
				(imeqd (bitrd (Lsyl foldL an3l) (Lsyl foldR anlr)) @ imeqd
					(bitrd (Lsyl succEqL an3l) (Lsyl succEqR anllr)) @ imeqd
					(bitrd (Lsyl edgeL anlr) (Lsyl edgeR anr)) (bitrd (Lsyl foldL anllr) (Lsyl foldR anr)))
				(La1i foldSucc)))
		(theorem F lwL_foldSuccR ((z set) (R class) (n m v w set))
			#"foldVal z R n v -> zSucc n m -> iterEdge v w R -> foldVal z R m w"
			(fresh
				'(!! opsUse a (La1i lwL_cp) @ !! opsUse b (La1i lwL_cp) @ !! opsUse c (La1i lwL_cp) @ !!
					opsUse d (La1i lwL_cp) @ Lmpd an4l @ Lmpd anr @ Lmpd anlr @ Lmpd anllr @ Lsyl lwL_succW
					an3lr)))
		(theorem F lwL_funB ((bound a b c set) (z set) (R class))
			#"rightUnique R -> foldVal z R a b -> foldVal z R a c -> b =s c"
			'(exp @ exp @ Lmpd anr @ Lmpd anlr @ Lmpd (Lsyl lwL_foldFin anlr) @ Lsyl foldFunction anll))
		(theorem F lwL_funW ((bound a b c set) (z set) (R class) (n u v set))
			#"a =s n -> b =s u -> c =s v -> rightUnique R -> foldVal z R n u -> foldVal z R n v -> u =s v"
			'(exp @ exp @ mpbid
				(imeqd biidd @ imeqd (bitrd (Lsyl foldL anll) (Lsyl foldR anlr)) @ imeqd
					(bitrd (Lsyl foldL anll) (Lsyl foldR anr)) (eqeqd anlr anr)) (La1i lwL_funB)))
		(theorem F lwL_funR ((z set) (R class) (n u v set))
			#"rightUnique R -> foldVal z R n u -> foldVal z R n v -> u =s v"
			(fresh
				'(!! opsUse a (La1i lwL_cp) @ !! opsUse b (La1i lwL_cp) @ !! opsUse c (La1i lwL_cp) @ Lmpd
					an3l @ Lmpd anr @ Lmpd anlr @ Lsyl lwL_funW anllr)))
		(theorem F lwL_tlFunR ((z n u v set)) #"foldVal z lw_tl n u -> foldVal z lw_tl n v -> u =s v"
			'(ax_mp lwL_tlFun lwL_funR))
		(theorem F lw_restFun ((L class) (j l m set)) #"lw_rest L j l -> lw_rest L j m -> l =s m"
			(fresh
				'(exp @ !! opsUse z1 anl @ !! opsUse z2 (Lsyl anr anl) @ sylc lwL_tlFunR (Lsyl anr anlr)
					(mpbird (Lsyl quote_foldBaseEq (opsSame (Lsyl anl anlr) anrl (La1i mEqId))) anrr))))
		(theorem F lw_restStep ((L class) (j k l w r set))
			#"lw_rest L j l -> zSucc j k -> zOp w r l -> lw_rest L k r"
			(fresh
				'(exp @ exp @ !! opsUse z anll @ !! put z2 @ exp @ iand
					(mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anrl anr))
					(mpbird (Lsyl quote_foldBaseEq anl) @ Lsyl
						(Lmpd (Lsyl lwL_tlI (Lsyl anr anl)) @ Lmpd (Lsyl anlr anl) @ Lsyl lwL_foldSuccR anrr)
						anr))))
		(def F local lwL_tr ((A B class)) wff #"(A = B \/ paLT A B) \/ paLT B A")
		(theorem F lwL_trCong ((A C B class)) #"A = C -> (lwL_tr A B <-> lwL_tr C B)"
			'(oreqd (oreqd Teqeq1 word_ltCongL) ordLtCongR))
		(theorem F lwL_tri ((A B class)) #"pNat B -> pNat A -> lwL_tr A B"
			(fresh
				'(!! interpIndD x y lwL_trCong lwL_trCong lwL_trCong lwL_trCong (Lsyl orl sys_zeroLe)
					(eord
						(eord (exp @ orrd @ mpbid (Lsyl word_ltCongL anr) (Lsyl ordLtSuccSelf anlr))
							(exp @ Lsyl orl @ sylc ordSuccBound anlr anr))
						(exp @ orrd @ Lmpd (Lsyl ordLtSuccSelf anlr) @ Lmpd anr @ Lsyl ordTrans anll)))))
		(theorem F lwL_accSub ((M D G class) (a b set))
			#"iterEdge a b (quote_accStep M D G) -> iterEdge a b lw_tl"
			(fresh '(Lsyl (!! eex w @ Lsyl lwL_tlI anl) (bi1i quote_accAt))))
		(def F local lwL_tlC ((z set) (dummy a b set)) class #"relationClass a b (foldVal z lw_tl a b)")
		(theorem F lwL_tlCAt ((z n v set)) #"iterEdge n v (lwL_tlC z) <-> foldVal z lw_tl n v"
			(fresh '(!! relationAt a b @ exp @ bitrd (Lsyl foldL anl) (Lsyl foldR anr))))
		(theorem F lwL_tlCStable ((M D G class) (z set)) #"foldStable z (quote_accStep M D G) (lwL_tlC z)"
			(fresh
				'(iani (!! ax_gen e (Lsyl (bi2i lwL_tlCAt) foldZero))
					(!! ax_gen n @ !! ax_gen m @ !! ax_gen v @ !! ax_gen w @ exp @ exp @ Lsyl (bi2i lwL_tlCAt)
						@ Lmpd (Lsyl lwL_accSub anr) @ Lmpd anlr @ Lsyl foldSucc (Lsyl (bi1i lwL_tlCAt) anll)))))
		(theorem F lwL_accTl ((M D G class) (z n v set))
			#"foldVal z (quote_accStep M D G) n v -> foldVal z lw_tl n v"
			'(Lsyl (bi1i lwL_tlCAt) (foldInduction lwL_tlCStable)))
		(def F local lwL_preB ((z set) (R class) (a set) (dummy k u u2 set)) wff
			#"A. k (finiteNat k -> paLT k a -> E. u E. u2 (foldVal z R k u /\ iterEdge u u2 R))")
		(def F local lwL_preC ((z set) (R class) (dummy a b set)) class
			#"relationClass a b (foldVal z R a b /\ lwL_preB z R a)")
		(theorem F lwL_preBCong ((z set) (R class) (a b set)) #"a =s b -> (lwL_preB z R a <-> lwL_preB z R b)"
			(fresh '(!! aleqd k @ imeq2d @ imeq1d @ Lsyl ordLtCongR (bi2i mSetEq))))
		(theorem F lwL_preAt ((z set) (R class) (n v set))
			#"iterEdge n v (lwL_preC z R) <-> foldVal z R n v /\ lwL_preB z R n"
			(fresh
				'(!! relationAt a b @ exp @ aneqd (bitrd (Lsyl foldL anl) (Lsyl foldR anr))
					(Lsyl lwL_preBCong anl))))
		(theorem F lwL_preStable ((z set) (R class)) #"foldStable z R (lwL_preC z R)"
			(fresh
				'(iani
					(!! ax_gen e @ Lsyl (bi2i lwL_preAt) @ iand foldZero @ !! iald k @ exp @ exp @ sylc absurd
						(Lsyl ordZeroLeast (Lsyl bNatCv anlr))
						(mpbid (Lsyl ordLtCongR (Lsyl mZeroBridge anll)) anr))
					(!! ax_gen n @ !! ax_gen m @ !! ax_gen v @ !! ax_gen w @ exp @ exp @ Lsyl (bi2i lwL_preAt)
						@ iand (Lmpd anr @ Lmpd anlr @ Lsyl foldSucc (Lsyl anl (Lsyl (bi1i lwL_preAt) anll)))
						@ !! iald k @ exp @ exp @ Lmpd
						(mpbid
							(sylc lw_ltSucc (Lsyl bNatCv anlr)
								(Lsyl bNatCv @ Lsyl lwL_foldFin @ Lsyl anl @ Lsyl (bi1i lwL_preAt) an4l))
							(mpbid (Lsyl ordLtCongR (Lsyl mSuccBridge an3lr)) anr)) @ eord
						(Lmpd anlr @ Lsyl (!! eal k) @ Lsyl anr @ Lsyl (bi1i lwL_preAt) an4l)
						(exp @ Lsyl (!! iex v) @ Lsyl (!! iex w) @ iand
							(mpbird (Lsyl foldL (Lsyl (bi1i mSetEq) anr))
								(Lsyl anl @ Lsyl (bi1i lwL_preAt) (anwl an4l))) (anwl anllr))))))
		(theorem F lwL_pre ((z set) (R class) (m v k set) (bound u u2 set))
			#"foldVal z R m v -> finiteNat k -> paLT k m -> E. u E. u2 (foldVal z R k u /\ iterEdge u u2 R)"
			(fresh
				'(Lsyl
					(!! get k2 @ bi1d @ imeqd bFin @ imeqd (Lsyl word_ltCongL (bi2i mSetEq)) @ !! exeqd u @ !!
						exeqd u2 @ aneq1d foldL)
					(Lsyl anr @ Lsyl (bi1i lwL_preAt) (foldInduction lwL_preStable)))))
		(theorem F lwL_restCongJ ((L class) (a b l set)) #"a =s b -> (lw_rest L a l <-> lw_rest L b l)"
			(fresh '(!! exeqd z @ aneq2d foldL)))
		(theorem F lwL_restGet ((L class) (l0 j l set)) #"l0 = L -> lw_rest L j l -> foldVal l0 lw_tl j l"
			(fresh
				'(exp @ !! opsUse z anr @ mpbid
					(Lsyl quote_foldBaseEq (opsSame anrl (Lsyl anl anl) (La1i mEqId))) anrr)))
		(theorem F lwL_restPut ((L class) (l0 j l set)) #"l0 = L -> foldVal l0 lw_tl j l -> lw_rest L j l"
			(fresh
				'(exp @ !! put z @ exp @ iand (mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anl anr))
					(mpbird (Lsyl quote_foldBaseEq anl) (Lsyl anr anr)))))
		(theorem F lwL_lenAt ((L class) (y set) (bound n l set))
			#"finiteNat y -> (pEl y (pAb n (E. l (lw_rest L n l /\ zEmpty l))) <-> E. l (lw_rest L y l /\ zEmpty l))"
			'(syl5bb (bitr bElCv (!! mBeta n @ aneqd bFin (!! exeqd l @ aneq1d lwL_restCongJ))) bian1))
		(theorem F lwL_len ((L class) (l0 n0 e0 set))
			#"l0 = L -> foldVal l0 lw_tl n0 e0 -> zEmpty e0 -> lw_len L = n0"
			(fresh
				(let*
					((fwd2
							'(exp
								(!! quote_use2 u u2 (Lmpd anr (Lmpd (Lsyl anr anll) (Lsyl lwL_pre (Lsyl anllr anll)))) (sylc absurd (Lsyl lwL_tlEmpty (mpbird (Lsyl emptyEq (sylc lwL_tlFunR anrl (sylc lwL_restGet (Lsyl an3l an3l) (Lsyl anl (Lsyl anlr anl))))) (Lsyl anr (Lsyl anlr anl)))) anrr))))
						(fwd3
							'(exp
								(!! quote_use2 u u2 (Lmpd anr (Lmpd (Lsyl lwL_foldFin (Lsyl anllr anll)) (Lsyl lwL_pre (sylc lwL_restGet (Lsyl an3l anll) (Lsyl anl anlr))))) (sylc absurd (Lsyl lwL_tlEmpty (mpbird (Lsyl emptyEq (sylc lwL_tlFunR anrl (Lsyl anllr an3l))) (Lsyl anlr an3l))) anrr))))
						(fwd
							`(Lcom12
								(!! eex l1 (Lcom12 (exp (Lmpd (sylc lwL_tri (Lsyl bNatCv (Lsyl lwL_foldFin (Lsyl anllr anl))) (Lsyl bNatCv (Lsyl anr anl))) (eord (eord idd ,fwd2) ,fwd3)))))))
						(bwd
							'(exp
								(!! put l1 (exp (iand (sylc lwL_restPut (Lsyl an3l anrl) (mpbird (bitrd (Lsyl foldL (Lsyl (bi1i mSetEq) anrr)) (Lsyl foldR anl)) (Lsyl anllr anrl))) (mpbird (Lsyl emptyEq anl) (Lsyl anlr anrl))))))))
					`(exp
						(exp
							(sylc (!! pTheid x) (Lsyl bNatCv (Lsyl lwL_foldFin anlr))
								(!! iald y (exp (bitrd (Lsyl lwL_lenAt anr) (bitrd (ibid ,fwd ,bwd) (bicomd (Lsyl bSingleAt anr))))))))))))
		(theorem F lwL_shape ((M D G L X class) (bound l0 n0 e0 set))
			#"quote_accepted M D G L X -> E. l0 E. n0 E. e0 ((l0 = L /\ lw_len L = n0) /\ (foldVal l0 (quote_accStep M D G) n0 e0 /\ zEmpty e0))"
			(fresh
				(let*
					((g '(Lsyl anrr anr)) (lL `(Lsyl anll (Lsyl anr (Lsyl anl ,g))))
						(ev `(Lsyl anr (Lsyl anr (Lsyl anl ,g)))) (fv `(Lsyl anrr ,g)))
					`(!! quote_use2 l v anlr
						(!! opsUse n (Lsyl anlr anr)
							(!! put l0
								(exp (!! put n0 (exp (!! put e0 (exp (iand (iand (mEqTrd (Lsyl (bi2i mSetEq) (Lsyl anrl anr)) ,lL) (mEqTrd (Lmpd ,ev (sylc lwL_len ,lL (Lsyl lwL_accTl ,fv))) (opsSym (Lsyl (bi2i mSetEq) anrl)))) (iand (mpbird (bitrd (Lsyl quote_foldBaseEq (Lsyl anrl anr)) (bitrd (Lsyl foldL anrl) (Lsyl foldR anl))) ,fv) (mpbird (Lsyl emptyEq anl) ,ev))))))))))))))
		(theorem F lw_restExists ((M D G L X class) (j set) (bound l set))
			#"quote_accepted M D G L X -> finiteNat j -> (j = lw_len L \/ paLT j (lw_len L)) -> E. l lw_rest L j l"
			(fresh
				(let* ((lL '(Lsyl anll anr)) (ln '(Lsyl anlr anr)) (fa '(Lsyl anrl anr)))
					`(exp
						(exp
							(!! quote_use3 l0 n0 e0 (Lsyl lwL_shape anll)
								(Lmpd anlr (eord (exp (!! put l (exp (sylc lwL_restPut (Lsyl ,lL (Lsyl anl anr)) (mpbird (bitrd (Lsyl foldL (Lsyl (bi1i mSetEq) (mEqTrd (Lsyl anr anr) (Lsyl ,ln (Lsyl anl anr))))) (Lsyl foldR anl)) (Lsyl lwL_accTl (Lsyl ,fa (Lsyl anl anr)))))))) (exp (Lmpd (Lmpd (mpbid (Lsyl ordLtCongR (Lsyl ,ln anl)) anr) (Lmpd (Lsyl anllr anl) (Lsyl lwL_pre (Lsyl lwL_accTl (Lsyl ,fa anl))))) (!! eximd l (Lcom12 (!! eex u2 (Lcom12 (exp (sylc lwL_restPut (Lsyl ,lL (Lsyl anl anl)) anrl))))))))))))))))
		(theorem F lw_restEnd ((M D G L X class) (j l set))
			#"quote_accepted M D G L X -> j = lw_len L -> lw_rest L j l -> zEmpty l"
			(fresh
				'(exp @ exp @ !! quote_use3 l0 n0 e0 (Lsyl lwL_shape anll) @ mpbird
					(Lsyl emptyEq @ sylc lwL_tlFunR
						(mpbid (Lsyl foldL @ Lsyl (bi1i mSetEq) @ mEqTrd anllr (Lsyl anlr anr))
							(sylc lwL_restGet (Lsyl anll anr) anlr)) (Lsyl lwL_accTl (Lsyl anrl anr)))
					(Lsyl anrr anr))))
		(theorem F lwL_pairInjS
			((A B C D class) (sA #"quote_isSet A") (sB #"quote_isSet B") (sC #"quote_isSet C")
				(sD #"quote_isSet D"))
			#"quote_pair A B = quote_pair C D -> A = C /\ B = D"
			'(ax_mp sD @ ax_mp sC @ ax_mp sB @ ax_mp sA quote_pairInjC))
		(theorem F lwL_oneSet () #"quote_isSet (Tb1 mz)"
			'(quote_natIsSet (gd1 pZeroNat)))
		(theorem F lwL_wordSet () #"quote_isSet quote_tyWord"
			'(quote_natIsSet (gd0 @ gd0 @ gd0 @ gd0 @ gd0 @ gd0 @ gd1 pZeroNat)))
		(theorem F lwL_litRef ((u i set)) #"~ quote_lit u = quote_ref i"
			'(mt
				(mEqTrd (La1i @ ax_mp Tb10 Teqcom) @ opsSym @ Lsyl anl @ lwL_pairInjS
					(quote_natIsSet pZeroNat) quote_setIsSet lwL_oneSet quote_setIsSet) (pPeano1 pZeroNat)))
		(theorem F lwL_litInj ((u v set)) #"quote_lit u = quote_lit v -> u =s v"
			'(Lsyl (bi1i mSetEq) @ Lsyl anr @ lwL_pairInjS (quote_natIsSet pZeroNat) quote_setIsSet
				(quote_natIsSet pZeroNat) quote_setIsSet))
		(theorem F lwL_refInj ((u v set)) #"quote_ref u = quote_ref v -> u = v"
			'(Lsyl anr @ lwL_pairInjS lwL_oneSet quote_setIsSet lwL_oneSet quote_setIsSet))
		(theorem F lwL_rrCore ((bound i b c y z set) (G T class) (u v i2 set))
			#"quote_letsOk G -> quote_isSet T -> (b = quote_bind i T u /\ b ec. G) -> (c = quote_bind i2 T v /\ c ec. G) -> i2 = i -> y = quote_pair T u -> z = quote_pair T v -> u =s v"
			(fresh
				(let*
					((bp '(mEqTrd (Lsyl anl an4lr) (sylc quote_pairEq (La1i mEqId) (opsSym anlr))))
						(cp '(mEqTrd (Lsyl anl an3lr) (sylc quote_pairEq anllr (opsSym anr))))
						(bc
							`(Lmpd ,cp
								(Lmpd ,bp (Lmpd (Lsyl anr an3lr) (Lmpd (Lsyl anr an4lr) (Lsyl (!! eal z) (Lsyl (!! eal y) (Lsyl (!! eal i) (Lsyl (!! eal c) (Lsyl (!! eal b) (Lsyl anr an6l)))))))))))
						(yz
							`(Lsyl anr
								(Lsyl quote_pairInj (mEqTrd (opsSym ,bp) (mEqTrd (Lsyl (bi2i mSetEq) ,bc) ,cp)))))
						(tt `(mEqTrd (opsSym anlr) (mEqTrd (Lsyl (bi2i mSetEq) ,yz) anr))))
					`(exp
						(exp
							(exp
								(exp (exp (exp (Lsyl (bi1i mSetEq) (Lsyl anr (Lmpd ,tt (Lmpd (La1i quote_setIsSet) (Lmpd an5lr (Lmpd (La1i quote_setIsSet) (Lsyl quote_pairInjC an5lr))))))))))))))))
		(theorem F lwL_rrMid ((bound i i2 set) (G T class) (u v set))
			#"quote_letsOk G -> quote_isSet T -> quote_bind i T u e. G -> quote_bind i2 T v e. G -> i2 = i -> u =s v"
			(fresh
				(let* ((g '(Lsyl anl anl)))
					`(exp
						(exp
							(exp
								(exp (!! opsUse b anllr (!! opsUse c (Lsyl anlr anl) (!! opsUse y (sylc quote_pairIsSet (Lsyl an3lr ,g) (La1i quote_setIsSet)) (!! opsUse z (sylc quote_pairIsSet (Lsyl an3lr (Lsyl anl ,g)) (La1i quote_setIsSet)) (Lmpd anr (Lmpd anlr (Lmpd (Lsyl anr an4l) (Lmpd anllr (Lmpd an3lr (Lmpd (Lsyl an3lr an4l) (Lsyl lwL_rrCore (Lsyl an4l an4l)))))))))))))))))))
		(theorem F lwL_valUniq ((G X T class) (u v set))
			#"quote_letsOk G -> quote_isSet T -> quote_val G X T u -> quote_val G X T v -> u =s v"
			(fresh
				'(exp @ exp @ exp @ Lmpd (Lsyl anr anlr) @ eord
					(exp @ Lmpd (Lsyl anr @ Lsyl anr anl) @ eord
						(exp @ Lsyl lwL_litInj @ mEqTrd (opsSym @ Lsyl anr anl) anr)
						(Lcom12 @ !! eex i @ Lcom12 @ exp @ sylc absurd (La1i lwL_litRef)
							(mEqTrd (opsSym @ Lsyl anr anl) anrl)))
					(Lcom12 @ !! eex i @ Lcom12 @ exp @ Lmpd (Lsyl anr @ Lsyl anr anl) @ eord
						(exp @ sylc absurd (La1i lwL_litRef) (mEqTrd (opsSym anr) (Lsyl anrl anl)))
						(Lcom12 @ !! eex i2 @ Lcom12 @ exp @ Lmpd
							(Lsyl lwL_refInj @ mEqTrd (opsSym anrl) (Lsyl anrl anl)) @ Lmpd anrr @ Lmpd
							(Lsyl anrr anl) @ Lmpd (Lsyl anllr anll) @ Lsyl lwL_rrMid (Lsyl an3l anll))))))
		(theorem F lwL_valCongV ((G X T class) (a b set))
			#"a =s b -> (quote_val G X T a <-> quote_val G X T b)"
			(fresh
				'(Lsyl
					(aneqd (aneqd bNatCong (oreqd (aneq2d (oreqd Teqeq1 Teqeq1)) (aneq2d word_ltCongL)))
						(oreqd (Lsyl Teqeq2 @ sylc quote_pairEq (La1i mEqId) Lid)
							(!! exeqd i @ aneq2d @ Lsyl bEl1 @ sylc quote_pairEq (La1i mEqId)
								(sylc quote_pairEq (La1i mEqId) Lid)))) (bi2i mSetEq))))
		(theorem F lwL_valCongX ((G X Y T class) (v set))
			#"X = Y -> (quote_val G X T v <-> quote_val G Y T v)"
			(fresh '(aneq2d @ oreqd Teqeq1 @ !! exeqd i @ aneq1d Teqeq1)))
		(theorem F lwL_lwvalCong ((G X Y T class)) #"X = Y -> lw_val G X T = lw_val G Y T"
			(fresh '(!! mAbsCond z @ !! exeqd v @ aneq1d lwL_valCongX)))
		(theorem F lwL_valThe ((G X T class) (v set))
			#"quote_letsOk G -> quote_isSet T -> quote_val G X T v -> lw_val G X T = v"
			(fresh
				'(exp @ exp @ !! iald i @ bitr4d
					(bitrd (La1i (!! mBeta z @ !! exeqd v2 @ aneq2d elemEq))
						(ibid
							(Lcom12 @ !! eex v2 @ Lcom12 @ exp @ mpbid
								(Lsyl memREq @ Lmpd (Lsyl anr anl) @ Lmpd anrl @ Lmpd (Lsyl anlr anl) @ Lsyl lwL_valUniq (Lsyl anll anl))
								anrr)
							(exp @ !! put v2 @ exp @ iand
								(mpbird (Lsyl lwL_valCongV anl) (Lsyl anr @ Lsyl anl anr))
								(mpbird (Lsyl memREq anl) (Lsyl anr anr))))) (La1i mMember))))
		(theorem F lwL_restCongL ((L class) (j a b set)) #"a =s b -> (lw_rest L j a <-> lw_rest L j b)"
			(fresh '(!! exeqd z @ aneq2d foldR)))
		(theorem F lwL_w1Inj ((h x y x2 y2 set) (M class))
			#"quote_isSet M -> quote_write1 h x y = quote_write1 M x2 y2 -> x = x2 /\ y = y2"
			(let*
				((sZ '(quote_natIsSet pZeroNat))
					(psXY '(ax_mp quote_setIsSet (ax_mp quote_setIsSet quote_pairIsSet)))
					(psH `(ax_mp ,psXY (ax_mp quote_setIsSet quote_pairIsSet)))
					(inj1
						`(Lsyl anr
							(Lmpd anr
								(Lmpd (sylc quote_pairIsSet anl (La1i ,psXY)) (Lmpd (La1i ,sZ) (Lmpd (La1i ,psH) (La1i (ax_mp ,sZ quote_pairInjC))))))))
					(inj2
						`(Lsyl anr
							(Lmpd ,inj1
								(Lmpd (La1i ,psXY) (Lmpd anl (Lmpd (La1i ,psXY) (La1i (ax_mp quote_setIsSet quote_pairInjC)))))))))
				`(exp
					(Lmpd ,inj2
						(La1i (lwL_pairInjS quote_setIsSet quote_setIsSet quote_setIsSet quote_setIsSet))))))
		(theorem F lwL_selIs
			((bound jj ll ww rr hh xx yy z set) (Q wff) (L M A class) (F (class xx yy)) (j l w r x y set)
				(hF #"Q -> xx = x -> yy = y -> F = A"))
			#"Q -> quote_isSet M -> lw_rest L j l -> zOp w r l -> w = quote_write1 M x y -> {z | E. jj E. ll E. ww E. rr E. hh E. xx E. yy ((jj = j /\ lw_rest L jj ll) /\ (zOp ww rr ll /\ (ww = quote_write1 hh xx yy /\ z ec. F)))} = A"
			(fresh
				(let*
					((jjS '(Lsyl (bi1i mSetEq) (Lsyl anll anr)))
						(restj `(mpbid (Lsyl lwL_restCongJ ,jjS) (Lsyl anlr anr)))
						(llS `(sylc lw_restFun ,restj (Lsyl anllr anl)))
						(opwl `(mpbid (Lsyl opOut ,llS) (Lsyl anrl anr)))
						(wwS `(Lsyl anl (sylc opInject ,opwl (Lsyl anlr anl))))
						(weqs
							`(mEqTrd (opsSym (Lsyl anl (Lsyl anrr anr)))
								(mEqTrd (Lsyl (bi2i mSetEq) ,wwS) (Lsyl anr anl))))
						(XY `(sylc lwL_w1Inj (Lsyl an3lr anl) ,weqs))
						(fwd
							`(Lcom12
								(!! eex jj (!! eex ll (!! eex ww (!! eex rr (!! eex hh (!! eex xx (!! eex yy (Lcom12 (exp (mpbid (Lsyl bCEval (Lmpd (Lsyl anr ,XY) (Lmpd (Lsyl anl ,XY) (Lsyl hF (Lsyl an4l anl))))) (Lsyl anr (Lsyl anrr anr))))))))))))))
						(R2 '(Lsyl anr anr)) (R3 `(Lsyl anr ,R2)) (R4 `(Lsyl anr ,R3)) (R5 `(Lsyl anr ,R4))
						(R6 `(Lsyl anr ,R5)) (R7 `(Lsyl anr ,R6)) (yyC '(Lsyl (bi2i mSetEq) anl))
						(xxC '(Lsyl (bi2i mSetEq) (Lsyl anl anr))) (hhS `(Lsyl anl ,R2)) (rrS `(Lsyl anl ,R3))
						(wwB `(Lsyl anl ,R4)) (llB `(Lsyl anl ,R5)) (jjB `(Lsyl anl ,R6)) (g `(Lsyl anll ,R7))
						(bwd
							`(exp
								(!! opsUse m0 (Lsyl an3lr anl) (!! put jj (exp (!! put ll (exp (!! put ww (exp (!! put rr (exp (!! put hh (exp (!! put xx (exp (!! put yy (exp (iand (iand (Lsyl (bi2i mSetEq) ,jjB) (mpbird (bitrd (Lsyl lwL_restCongJ ,jjB) (Lsyl lwL_restCongL ,llB)) (Lsyl anllr ,g))) (iand (mpbird (bitrd (Lsyl fOpL ,wwB) (bitrd (Lsyl fOpR ,rrS) (Lsyl opOut ,llB))) (Lsyl anlr ,g)) (iand (mEqTrd (Lsyl (bi2i mSetEq) ,wwB) (mEqTrd (Lsyl anr ,g) (sylc quote_pairEq (La1i mEqId) (sylc quote_pairEq (opsSym (mEqTrd (Lsyl (bi2i mSetEq) ,hhS) (Lsyl anr ,R7))) (sylc quote_pairEq (opsSym ,xxC) (opsSym ,yyC)))))) (mpbird (Lsyl bCEval (Lmpd ,yyC (Lmpd ,xxC (Lsyl hF (Lsyl an4l ,g))))) (Lsyl anlr ,R7)))))))))))))))))))))))
					`(exp
						(exp
							(exp
								(exp (!! iald i (bitrd (La1i (!! mBeta z (!! exeqd jj (!! exeqd ll (!! exeqd ww (!! exeqd rr (!! exeqd hh (!! exeqd xx (!! exeqd yy (aneq2d (aneq2d (aneq2d clCong)))))))))))) (ibid ,fwd ,bwd))))))))))
		(def F local lwL_stmtB ((M D G L class) (j l set) (dummy a n r w x y set)) wff
			#"E. w E. r E. x E. y E. a E. n (((zOp w r l /\ w = quote_write1 M x y) /\ (quote_val G x quote_tyWord a /\ quote_val G y quote_tyWord n)) /\ ((quote_span D a n /\ lw_offset G L j = a) /\ lw_count G L j = n))")
		(theorem F lwL_stmtAtB ((M D G L X class) (j l set))
			#"quote_accepted M D G L X -> finiteNat j -> paLT j (lw_len L) -> lw_rest L j l -> lwL_stmtB M D G L j l"
			(fresh
				(let*
					((K 'anr) (w0eq '(Lsyl an4l anr)) (hM '(Lsyl an3lr anr)) (vx '(Lsyl anllr anr))
						(vy '(Lsyl anlr anr)) (sp '(Lsyl anr anr)) (zop0 '(Lsyl anrl anl))
						(O '(Lsyl anl (Lsyl anl anl))) (acc `(Lsyl an4l ,O)) (lets% `(Lsyl anllr ,acc))
						(sM `(Lsyl an4l ,acc)) (rest `(Lsyl anlr ,O)) (l0L `(Lsyl anll (Lsyl anr ,O)))
						(fju '(Lsyl anrl (Lsyl anl anl)))
						(lu `(sylc lwL_tlFunR (sylc lwL_restGet ,l0L ,rest) (Lsyl lwL_accTl ,fju)))
						(zopl `(mpbird (Lsyl opOut ,lu) ,zop0))
						(weq
							`(mEqTrd ,w0eq
								(sylc quote_pairEq (La1i mEqId) (sylc quote_pairEq ,hM (La1i mEqId)))))
						(hFx
							`(exp
								(a1d (mEqTrd (Lsyl lwL_lwvalCong anr) (Lmpd (Lsyl ,vx anl) (Lmpd (La1i lwL_wordSet) (Lsyl lwL_valThe (Lsyl ,lets% anl))))))))
						(hFy
							`(exp
								(exp (mEqTrd (Lsyl lwL_lwvalCong anr) (Lmpd (Lsyl ,vy anll) (Lmpd (La1i lwL_wordSet) (Lsyl lwL_valThe (Lsyl ,lets% anll))))))))
						(off `(Lmpd ,weq (Lmpd ,zopl (Lmpd ,rest (Lmpd ,sM (Lsyl (lwL_selIs ,hFx) Lid))))))
						(cnt `(Lmpd ,weq (Lmpd ,zopl (Lmpd ,rest (Lmpd ,sM (Lsyl (lwL_selIs ,hFy) Lid)))))))
					`(exp
						(exp
							(exp
								(!! quote_use3 l0 n0 e0 (Lsyl lwL_shape an3l) (!! quote_use2 u u2 (Lmpd (mpbid (Lsyl ordLtCongR (Lsyl anlr anr)) anllr) (Lmpd an3lr (Lsyl lwL_pre (Lsyl anrl anr)))) (!! opsUse w0 (Lsyl (bi1i quote_accAt) anrr) (!! quote_use5 h1 x1 y1 a1 n1 (Lsyl anr anr) (Lsyl (!! iex w0) (Lsyl (!! iex u2) (Lsyl (!! iex x1) (Lsyl (!! iex y1) (Lsyl (!! iex a1) (Lsyl (!! iex n1) (iand (iand (iand ,zopl ,weq) (iand ,vx ,vy)) (iand (iand ,sp ,off) ,cnt))))))))))))))))))
		# Statement `j` of an accepted block: its operands, values and the slice they denote
		(theorem F lw_stmtAt ((M D G L X class) (j l set) (bound w r x y a n set))
			#"quote_accepted M D G L X -> finiteNat j -> paLT j (lw_len L) -> lw_rest L j l -> E. w E. r E. x E. y E. a E. n (((zOp w r l /\ w = quote_write1 M x y) /\ (quote_val G x quote_tyWord a /\ quote_val G y quote_tyWord n)) /\ ((quote_span D a n /\ lw_offset G L j = a) /\ lw_count G L j = n))"
			(fresh 'lwL_stmtAtB))
		(theorem F lw_offsetCong ((G L J K class)) #"J = K -> lw_offset G L J = lw_offset G L K"
			(fresh
				'(!! mAbsCond z @ !! exeqd j @ !! exeqd l @ !! exeqd w @ !! exeqd r @ !! exeqd h @ !! exeqd x
					@ !! exeqd y @ aneq1d @ aneq1d Teqeq2)))
		(theorem F lw_countCong ((G L J K class)) #"J = K -> lw_count G L J = lw_count G L K"
			(fresh
				'(!! mAbsCond z @ !! exeqd j @ !! exeqd l @ !! exeqd w @ !! exeqd r @ !! exeqd h @ !! exeqd x
					@ !! exeqd y @ aneq1d @ aneq1d Teqeq2)))
		(theorem F lw_bitUnique ((M D G L X class) (b set))
			#"quote_accepted M D G L X -> quote_val G X quote_tyBit b -> lw_bit G X = b"
			(fresh '(exp @ Lmpd anr @ Lmpd (La1i lwL_oneSet) @ Lsyl lwL_valThe (Lsyl anllr anl))))
		(theorem F lw_bitVal ((M D G L X class) (bound b set))
			#"quote_accepted M D G L X -> E. b (quote_val G X quote_tyBit b /\ lw_bit G X = b)"
			(fresh '(Lmpd anr @ !! eximd b @ exp @ iand anr (sylc lw_bitUnique anl anr))))))
