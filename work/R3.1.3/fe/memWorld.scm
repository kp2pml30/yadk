# Transpiled once from R3.1.3/fe/memWorld.mm1 at 53d8059; this is the source
(define-library (R3.1.3 fe memWorld)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 fe memFacts) F) R3.1.3/fe/memFacts:)
		(prefix (only (R3.1.3 stage R3.1.2 fe xworld) F) R3.1.3/stage/R3.1.2/fe/xworld:)
		(only (R3.1.1 stage R2.2-zf.1b core cong) ws-cc)
		(only (R3.1.3 fe mem) fem-app fem-up)
		(only (R3.1.3 fe memFacts) fem-cj)
		(only (R3.1.3 stage R3.1.2 fe xworld) few-cell)
		(only (R3.1.3 yair wordConv) chain))
	(export F)
	(begin
		(define F (unit "R3.1.3/fe/memWorld"))
		(import-unit F R3.1.3/fe/memFacts:F)
		(import-unit F R3.1.3/stage/R3.1.2/fe/xworld:F)
		# Constructed worlds: the initial heap of a module whose initial bytes below `Z` are octets
		(def F fem_oct ((M class) (dummy i set)) wff
			#"A. i (word_below (fe_hz M) i -> pNat (fe_hval M i) /\ paLT (fe_hval M i) word_mod8)")
		(def F fem_htab ((M class) (dummy i t v set)) class
			#"{t | E. i E. v (zOp i v t /\ word_below (fe_hz M) i /\ v = fe_hval M i)}")
		(theorem F fem_hvalEq ((M A B class)) #"A = B -> fe_hval M A = fe_hval M B"
			(mm1-proof (tac-bind (ws-cc '(fe_hval M A) 'A) (lambda (%v1) (fresh %v1)))))
		(theorem F fem_tabAt ((bound i v set) (M class) (t set))
			#"t ec. fem_htab M <-> E. i E. v (zOp i v t /\ word_below (fe_hz M) i /\ v = fe_hval M i)"
			(fresh '(mBeta @ !! exeqd i @ !! exeqd v @ aneq1d @ aneq1d opOut)))
		(theorem F fem_tabBound
			((bound t set) (G (wff t)) (M class) (O P Q set) (o #"G -> zOmega O") (p #"G -> iPowerBound O P")
				(q #"G -> iPowerBound P Q") (h #"G -> fem_oct M"))
			#"G -> t ec. fem_htab M -> t es. Q"
			(fresh
				'(syl5 (bi1i fem_tabAt) @ Lcom12 @ !! eex i @ !! eex v @ Lcom12 @ exp @ Lmpd (Lsyl anll anr) @
					bsOp (Lsyl p anl) (Lsyl q anl)
					(mpbird (Lsyl (!! omegaFinite i) (Lsyl o anl)) (Lsyl anl (Lsyl anlr anr)))
					(mpbird (Lsyl (!! omegaFinite v) (Lsyl o anl))
						(sylc word_tcFin (Lsyl anr anr)
							(Lsyl anl (Lmpd (Lsyl anlr anr) (Lsyl (!! eal i) (Lsyl h anl)))))))))
		(theorem F fem_tabSet ((bound s set) (M class)) #"fem_oct M -> E. s s = fem_htab M"
			(fresh
				'(Lmpd (La1i (!! omegaExists O)) @ Lcom12 @ !! eex O @ Lcom12 @ exp @ Lmpd
					(La1i (! powerBound O P)) @ Lcom12 @ !! eex P @ Lcom12 @ exp @ Lmpd
					(La1i (! powerBound P Q)) @ Lcom12 @ !! eex Q @ Lcom12 @ exp @ Lsyl (!! bsSep s t) @ !!
					iald t @ fem_tabBound (Lsyl anr anll) (Lsyl anr anl) anr (Lsyl anl anll))))
		(theorem F fem_tabIn ((M class) (m t set)) #"m = fem_htab M -> t es. m -> t ec. fem_htab M"
			'(exp @ mpbid (Lsyl bCEval anl) (sylibr mMember anr)))
		# The table holds the initial octet at each address below `Z`, and nothing else
		(theorem F fem_belowS ((Z class) (x y set)) #"x =s y -> word_below Z y -> word_below Z x"
			'(exp @ mpbird (Lsyl fer_belowEq (Lsyl (bi2i mSetEq) anl))
				(iand (Lsyl indNatCv (Lsyl anl anr)) (Lsyl anr anr))))
		(theorem F fem_pairEx ((bound q b set) (Z class) (i v t set))
			#"zOp i v t -> word_below Z i -> word_below word_mod8 v -> E. q E. b (zOp q b t /\ word_below Z q /\ word_below word_mod8 b)"
			(fresh
				'(exp @ exp @ !! put q @ exp @ !! put b @ exp @ iand
					(iand
						(mpbird (bitrd (Lsyl opCongA (Lsyl anl anr)) (Lsyl opCongB anl))
							(Lsyl anll (Lsyl anr anr)))
						(sylc fem_belowS (Lsyl anl anr) (Lsyl anlr (Lsyl anr anr))))
					(sylc fem_belowS anl (Lsyl anr (Lsyl anr anr))))))
		(theorem F fem_tabEls ((M class) (m set)) #"m = fem_htab M -> fem_oct M -> fe_hels (fe_hz M) m"
			(fresh
				`(exp @ !! iald t @ exp @ Lmpd (Lsyl (bi1i fem_tabAt) (sylc fem_tabIn anll anr)) @ Lcom12 @ !!
					eex i @ !! eex v @ Lcom12 @ exp
					,(fem-app 'fem_pairEx
						(list '(Lsyl anll anr) '(Lsyl anlr anr)
							'(cv_bLit (Lsyl anl (Lmpd (Lsyl anlr anr) (Lsyl (!! eal i) (Lsyl anlr anl))))
								(Lsyl anr (Lmpd (Lsyl anlr anr) (Lsyl (!! eal i) (Lsyl anlr anl))))
								(Lsyl anr anr)))))))
		(theorem F fem_tabOct ((bound i b set) (M class) (m set))
			#"m = fem_htab M -> word_below (fe_hz M) i -> b = fe_hval M i -> yOctet m i b"
			(fresh
				(begin (define inj '(sylc opInject (Lsyl anrl anl) (Lsyl anll anr)))
					`(exp
						(exp
							(iand
								(mpi (!! orderedPairExists t) (!! eximd t (exp (iand anr (sylib mMember (mpbird (Lsyl bCEval (Lsyl anll anl)) (mpbird (La1i fem_tabAt) (Lsyl iex (Lsyl iex (iand (iand anr (Lsyl anlr anl)) (Lsyl anr anl)))))))))))
								(!! iald u (Lcom12 (!! eex t (Lcom12 (exp (Lmpd (mpbid (La1i fem_tabAt) (mpbid (Lsyl bCEval (Lsyl anll anl)) (sylibr mMember anrr))) (Lcom12 (!! eex i2 (!! eex v2 (Lcom12 (exp (sylc eqtr (Lsyl anr ,inj) (Lsyl (bi1i mSetEq) (mEqTrd (Lsyl anr anr) (mEqTrd (Lsyl fem_hvalEq (Lsyl (bi2i mSetEq) (Lsyl eqcom (Lsyl anl ,inj)))) (Lsyl Teqcom (Lsyl anr (Lsyl anl anl))))))))))))))))))))))))
		(theorem F fem_tabAll ((M class) (m set)) #"m = fem_htab M -> fem_oct M -> fe_hall (fe_hz M) m"
			(fresh
				`(exp @ !! iald q @ exp @ Lmpd
					(Lsyl ws_natSet (Lsyl anl (Lmpd anr (Lsyl (!! eal q) (Lsyl anr anl))))) @ !! eximd b @ exp
					,(fem-app 'fem_tabOct '(an3l anlr anr)))))
		(theorem F fem_heapW ((bound m h set) (M class) (g d w set))
			#"zOp g d w -> state_at g h m -> h = fe_hM -> m = fem_htab M -> fem_oct M -> fe_hinit M w"
			(fresh
				(begin (define smem '(sylc state_memFrom an4l an3lr))
					(define oi (list 'Lmpd (fem-up 'anr 2) (list 'Lsyl '(!! eal i) (fem-up 'anr 3))))
					`(exp
						(exp
							(exp
								(exp (iand (Lsyl iex (Lsyl iex (iand (iand (iand anllr ,smem) ,(fem-app 'fem_tabEls '(anlr anr))) ,(fem-app 'fem_tabAll '(anlr anr))))) (!! iald i (exp (Lmpd (Lsyl ws_natSet (Lsyl anl (Lmpd anr (Lsyl (!! eal i) (Lsyl anr anl))))) (Lcom12 (!! eex b (Lcom12 (exp (!! ir_use q (La1i ir_setIsSet) (Lsyl iex (Lsyl iex (Lsyl iex (Lsyl iex (iand (iand (iand (iand (iand ,(fem-up 'anllr 3) ,(fem-up smem 3)) anr) (Lsyl anr anl)) (cv_bLit (Lsyl anl ,oi) (Lsyl anr ,oi) (Lsyl anr anl))) (mpbird (Lsyl octetCongQ (Lsyl (bi1i mSetEq) anr)) ,(fem-app 'fem_tabOct (list (fem-up 'anlr 3) (fem-up 'anr 2) '(Lsyl anr anl)))))))))))))))))))))))))
		# Some world holds the initial heap of `M` when its initial bytes are octets
		(theorem F fem_initEx ((bound w set) (M class)) #"fem_oct M -> E. w fe_hinit M w"
			(fresh
				`(Lmpd (Lsyl fem_tabSet Lid) @ Lcom12 @ !! eex m @ Lcom12 @ exp @ !! opsUse h
					(La1i ir_czIsSet) @ !! opsUse g0 (La1i emptySet) @ !! opsUse g
					(La1i (! graph_putExists g0 h m g)) @ !! opsUse d (La1i emptySet) @ Lmpd
					(La1i (! orderedPairExists g d w)) @ !! eximd w @ exp
					,(fem-app 'fem_heapW
						(list 'anr (list 'Lsyl 'graph_putAt (fem-cj 5 7)) (fem-cj 3 7) (fem-cj 2 7)
							(fem-cj 1 7))))))
		# The example module `ws_xMod` (one page, no data): its initial heap is 65536 zero octets
		(theorem F fem_imgEq ((A B Z class)) #"A = B -> ws_image A Z = ws_image B Z"
			(mm1-proof (tac-bind (ws-cc '(ws_image A Z) 'A) (lambda (%v2) (fresh %v2)))))
		(theorem F fem_xPages () #"pNat (ws_pages ws_xMod)"
			'(mpbir (ax_mp ws_getPages bNatCong) (pSuccNat pZeroNat)))
		(theorem F fem_xHz () #"fe_hz ws_xMod = ws_memSize ws_xMod"
			'(ax_mp (ax_mp fem_xPages (ax_mp ws_xValid fe_hzLe)) anl))
		(theorem F fem_zLt8 () #"paLT mz word_mod8"
			(chain 'pZeroNat 'word_bound0w1 1 8))
		(theorem F fem_xOct () #"fem_oct ws_xMod"
			(fresh
				(begin (define ms '(pMulNat fem_xPages tu10000))
					(define hv
						(list 'mEqTrd
							'(La1i
								(mEqTr (ws_ifT ws_xFits) (ws_atEq (mEqTr (fem_imgEq ws_getData) ws_xMemEq) mEqId)))
							(list 'Lmpd '(mpbid (La1i (ax_mp fem_xHz ordLtCongR)) (Lsyl anr anr))
								(list 'Lmpd '(Lsyl indNatCv (Lsyl anl anr)) (list 'La1i (list 'ax_mp ms 'ws_repAt0))))))
					`(ax_mp tru
						(!! iald i
							(exp
								(iand (mpbird (Lsyl bNatCong ,hv) (La1i pZeroNat)) (mpbird (Lsyl word_ltCongL ,hv) (La1i fem_zLt8)))))))))
		(def F fem_xGoal ((B class) (dummy c w set)) wff
			#"E. c E. w (fe_mworld word_V fe_xProg B ws_xMod w /\ fe_mentry ws_xMod ws_xArgs c w)")
		(theorem F fem_xGoalT ((B class) (hB #"ws_w64 B")) #"fem_xGoal B"
			(fresh
				(begin (define (x i) (fem-cj i 10)) (define (x1 i) (list 'Lsyl (fem-cj i 10) 'anl))
					(define world
						(list 'Lmpd (x1 4)
							(list 'Lmpd (x1 3) (list 'Lmpd (x1 2) (list 'sylc '(few_world hB) (x1 10) (x1 5))))))
					(define hinit
						(fem-app 'fem_heapW
							(list (x1 10) (list 'Lsyl 'graph_putAt (x1 9)) (x1 7) (x1 6) '(La1i fem_xOct))))
					`(ax_mp tru
						(!! opsUse z (La1i (! few_tabSet #"cz" #"mz" #"mz" z))
							(!! opsUse o (La1i (! few_tabSet #"ms mz" #"pMul (ms mz) u100000000" #"mz" o))
								(!! opsUse b (La1i (! few_tabSet #"ms mz" #"B" #"mz" b)) (!! opsUse d (La1i (! few_bank z o b)) (!! opsUse m (La1i (ax_mp fem_xOct (! fem_tabSet m #"ws_xMod"))) (!! opsUse h (La1i ir_czIsSet) (!! opsUse g0 (La1i emptySet) (!! opsUse g (La1i (! graph_putExists g0 h m g)) (!! opsUse w (La1i (! orderedPairExists g d w)) (Lmpd (Lmpd ,(x 3) (sylc few_entry ,(x 10) (Lsyl ,(few-cell 0) ,(x 5)))) (Lcom12 (!! eex c (Lcom12 (exp (Lsyl (!! iex c) (Lsyl (!! iex w) (iand (iand ,world (Lsyl anl ,hinit)) (iand anr ,hinit))))))))))))))))))))))
		# A typed world of budget `B` with the initial heap of `ws_xMod`, and an entry, exist
		(theorem F pub fe_xMemWorld ((bound c w set) (B class) (hB #"ws_w64 B"))
			#"E. c E. w (fe_mworld word_V fe_xProg B ws_xMod w /\ fe_mentry ws_xMod ws_xArgs c w)"
			'(fem_xGoalT hB))
		# A module whose data does not fit (one octet, no pages): a heap world exists, and instantiation traps
		(def F fe_nfMod () class #"ws_module (seq_cons ws_xFunc bytes_empty) mz (seq_cons mz bytes_empty)")
		(theorem F fem_nfMs () #"ws_memSize fe_nfMod = mz"
			'(mEqTr (ax_mp ws_getPages Tmuleq1) (Tmul01 tu10000)))
		(theorem F fem_nfHz () #"fe_hz fe_nfMod = mz"
			'(mEqTr
				(ws_ifT (ax_mp (ax_mp fer_w64z (ax_mp fe_czMz fem_w64Eq)) (ax_mp (Teqcom fem_nfMs) fem_w64Eq)))
				fem_nfMs))
		(theorem F fem_nfOct () #"fem_oct fe_nfMod"
			(fresh
				'(ax_mp tru @ !! iald i @ exp @ sylc absurd (Lsyl ordZeroLeast (Lsyl indNatCv (Lsyl anl anr)))
					(mpbid (La1i (ax_mp fem_nfHz ordLtCongR)) (Lsyl anr anr)))))
		(theorem F pub fe_nfWorld ((bound w set) (Args class))
			#"E. w fe_hinit fe_nfMod w /\ ws_boot fe_nfMod Args = ws_bounds mz"
			'(iani (ax_mp fem_nfOct fem_initEx)
				(ws_rejectActive (ws_natSet pZeroNat) (! seq_emptySeq seq_univ))))))
