# Transpiled once from R3.1.3/stagebe/R3.2.3/bk/flow.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stagebe R3.2.3 bk flow)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk table) F) R3.1.3/stagebe/R3.2.3/bk/table:)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk image) F) R3.1.3/stagebe/R3.2.3/bk/image:)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk exec) F) R3.1.3/stagebe/R3.2.3/bk/exec:)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk sAx) F) R3.1.3/stagebe/R3.2.3/bk/sAx:)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk bkScong) F) R3.1.3/stagebe/R3.2.3/bk/bkScong:)
		(only (R3.2.3 a64 sem) bkM-nat bkM-suc)
		(only (R3.1.3 stagebe R3.2.3 bk bkScong) bkSc-tab bkSc-cong)
		(only (R3.1.3 stagebe R3.2.3 bk dcell) sApp sEexs sElim sExps sH sIexs sQ sUp))
	(export F sPushPart sNumSets sNumNe sKinds sNeq sOkSel sOr sImmWord sElimC sImmPtr sBin sBr sBr%m sOrL sTB sJ sR)
	(begin
		(define F (unit "R3.1.3/stagebe/R3.2.3/bk/flow"))
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/table:F)
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/image:F)
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/exec:F)
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/sAx:F)
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/bkScong:F)
		# Memory cells: a write to one data cell keeps the cells above and below it
		(theorem F bkS_fnlt ((Y Z class)) #"pNat Y -> pNat Z -> ~ paLT (pAdd Y Z) Y"
			'(exp @ mtand (Lsyl ordIrrefl (sylc pAddNat anl anr)) @ Lmpd (word_leI anlr (La1i mEqId))
				(sylc wrW_ltLe (sylc pAddNat anll anlr) anr)))
		(theorem F bkS_fcaSep ((L D C E class))
			#"bk_src L D -> pNat C -> pNat E -> paLT C E -> ~ paLT (bk_ca L E) (pAdd (bk_ca L C) u8)"
			(mm1-proof
				(let*
					((src '(Lsyl anll anl)) (nC '(Lsyl anlr anl)) (nd '(Lsyl indNatCv anrl))
						(nX '(sylc bk_caNat (Lsyl anll anl) (Lsyl anlr anl))) (n8 '(La1i tu8)))
					(let* ((n8d (list 'sylc 'pMulNat n8 nd)))
						(let* ((ea (list 'mEqTrd '(opsSym anrr) (list 'DaddSass nC nd))))
							(let*
								((eq (list 'mEqTrd (list 'Taddeq2d (list 'Tmuleq2d ea)) (list 'mEqTrd (list 'opsSym (list 'Lmpd (list 'Lsyl 'pSuccNat nd) (list 'sylc 'bk_caPlus src nC))) (list 'mEqTrd (list 'Taddeq2d (list 'DmulS2 n8 nd)) (list 'mEqTrd (list 'opsSym (list 'Daddass nX n8d n8)) (list 'Daddrass nX n8d n8)))))))
								(refine (list 'exp (list 'exp (list 'Lcom12 (list '!! 'eex 'd (list 'Lcom12 (list 'exp (list 'mpbird (list 'noteqd (list 'Lsyl 'word_ltCongL eq)) (list 'sylc 'bkS_fnlt (list 'sylc 'pAddNat nX n8) n8d)))))))))))))))
		(theorem F bkS_fkeepHi ((L D C X E V class) (m m2 set))
			#"bk_src L D -> a64_wr m (bk_ca L C) X m2 -> pNat C -> pNat E -> paLT C E -> a64_rd m (bk_ca L E) V -> a64_rd m2 (bk_ca L E) V"
			(sExps 6
				(sApp 'bk_wrOther (sH 6 2) (sH 6 6) (list 'sylc 'bk_caNat (sH 6 1) (sH 6 3))
					(list 'sylc 'bk_caNat (sH 6 1) (sH 6 4))
					(list 'orrd (sApp 'bkS_fcaSep (sH 6 1) (sH 6 3) (sH 6 4) (sH 6 5))))))
		(theorem F bkS_fkeepLo ((L D C X E V class) (m m2 set))
			#"bk_src L D -> a64_wr m (bk_ca L C) X m2 -> pNat C -> pNat E -> paLT E C -> a64_rd m (bk_ca L E) V -> a64_rd m2 (bk_ca L E) V"
			(sExps 6
				(sApp 'bk_wrOther (sH 6 2) (sH 6 6) (list 'sylc 'bk_caNat (sH 6 1) (sH 6 3))
					(list 'sylc 'bk_caNat (sH 6 1) (sH 6 4))
					(list 'orld (sApp 'bkS_fcaSep (sH 6 1) (sH 6 4) (sH 6 3) (sH 6 5))))))
		(theorem F bkS_ffetchD ((G wff) (M A B class) (ha #"G -> A = B"))
			#"G -> (x_fetch M A <-> x_fetch M B)"
			'(aneqd (aneqd (Lsyl x_rxCong ha) (Lsyl bNatCong (Lsyl x_byteCong ha)))
				(Lsyl word_ltCongL (Lsyl x_byteCong ha))))
		(theorem F bkS_frdD ((G wff) (M A B X Y class) (ha #"G -> A = B") (hx #"G -> X = Y"))
			#"G -> (a64_rd M A X <-> a64_rd M B Y)"
			(let* ((f '(bkS_ffetchD (Lsyl Taddeq1 ha))) (c '(Lsyl x_byteCong (Lsyl Taddeq1 ha))))
				(let* ((half (list 'aneqd (list 'aneqd (list 'aneqd f f) f) f)))
					(list 'aneqd (list 'aneqd half half)
						(list 'Teqeqd 'hx
							(list 'x_digitEq c
								(list 'x_digitEq c (list 'x_digitEq c (list 'x_digitEq c (list 'x_digitEq c (list 'x_digitEq c (list 'x_digitEq c c))))))))))))
		# A write above the environment keeps every frame cell
		(theorem F bkS_fxaKeep ((L D N I C X V class) (m m2 set))
			#"bk_src L D -> a64_wr m (bk_ca L C) X m2 -> pNat C -> pNat N -> ~ paLT C N -> pNat I -> paLT I N -> a64_rd m (bk_xa L N (bk_num I)) V -> a64_rd m2 (bk_xa L N (bk_num I)) V"
			(mm1-proof
				(let* ((h (lambda (k) (list 'Lsyl (sH 8 k) 'anl))) (ns '(Lsyl indNatCv anrl)))
					(let* ((xe (sApp 'bk_xaCell (h 6) ns '(Lsyl anl anrr))))
						(refine
							(sExps 8
								(list 'Lmpd (sApp 'bkS_fslot (sH 8 4) (sH 8 6) (sH 8 7)) (sElim '(s) (list 'mpbird (list 'bkS_frdD xe '(La1i mEqId)) (sApp 'bkS_fkeepLo (h 1) (h 2) (h 3) ns (sApp 'bkS_fltLe ns (h 4) (h 3) '(Lsyl anr anrr) (h 5)) (list 'mpbid (list 'bkS_frdD xe '(La1i mEqId)) (h 8))))))))))))
		(theorem F bkS_fim1 ((a b d e wff) (h #"a /\ b -> d -> e")) #"a -> (b -> d) -> b -> e"
			'(exp @ exp @ Lmpd (Lmpd anr anlr) (Lsyl h (iand anll anr))))
		(theorem F bkS_frameWr ((L D J M T class) (g m m2 set) (C X class))
			#"bk_src L D -> a64_wr m (bk_ca L C) X m2 -> pNat C -> ~ paLT C (bk_en L J M T) -> bk_frame L D J M T g m -> bk_frame L D J M T g m2"
			(mm1-proof
				(let* ((h (lambda (k) (list 'Lsyl (sH 5 k) 'anl))))
					(refine
						(sExps 5
							(list 'Lmpd (sH 5 5)
								(list '!! 'alimd 'i (list 'bkS_fim1 (list '!! 'eximd 'x (list '!! 'eximd 'y (list 'anim2d (list 'anim2d (sApp 'bkS_fxaKeep (h 1) (h 2) (h 3) '(La1i bkS_enNat) (h 4) '(Lsyl indNatCv (Lsyl anl anr)) '(Lsyl anr anr))))))))))))))
		# Elements of naturals are naturals; `a < B` with `B` natural makes `a` natural (R3.2.2 `fw_ltFin`)
		(def F local bkS_fMemP ((dummy b x set)) class #"{b | finiteNat b /\ A. x (x es. b -> finiteNat x)}")
		(theorem F bkS_fMemAt ((t set) (bound x set))
			#"t ec. bkS_fMemP <-> finiteNat t /\ A. x (x es. t -> finiteNat x)"
			'(!! mBeta b @ aneqd bFin @ !! aleqd x @ imeq1d memREq))
		(theorem F bkS_fMemInd () #"zIndC bkS_fMemP"
			'(iani
				(!! ax_gen z @ Lsyl (bi2i bkS_fMemAt) @ iand finiteZero
					(!! iald x @ Lsyl absurd (!! eal x)))
				(!! ax_gen a @ !! ax_gen b @ exp @ Lsyl (bi2i bkS_fMemAt) @ iand
					(sylc finiteStep (Lsyl anl (Lsyl (bi1i (!! bkS_fMemAt aux1)) anl)) anr)
					(!! iald x @ exp @ Lmpd (mpbid (Lsyl (!! eal x) (Lsyl anr anl)) anr) @ eord
						(Lsyl (!! eal x) (Lsyl anr (Lsyl (bi1i bkS_fMemAt) (Lsyl anl anl))))
						(exp @ mpbird (Lsyl bFin anr) (Lsyl anl (Lsyl (bi1i (!! bkS_fMemAt aux2)) (Lsyl anl anll))))))))
		(theorem F bkS_fMemFin ((bound b x set)) #"finiteNat b -> x es. b -> finiteNat x"
			'(Lsyl (!! eal x) (Lsyl anr (Lsyl (bi1i bkS_fMemAt) (finiteInduction bkS_fMemInd)))))
		(def F local bkS_fAddP ((a set) (dummy d set)) class #"{d | finiteNat d /\ a ec. pAdd (ms a) d}")
		(theorem F bkS_fAddAt ((a t set)) #"t ec. bkS_fAddP a <-> finiteNat t /\ a ec. pAdd (ms a) t"
			'(!! mBeta d @ aneqd bFin @ Lsyl tagElt @ Lsyl Taddeq2 @ bi2i mSetEq))
		(theorem F bkS_fInSucc ((a set) (Y class)) #"a ec. Y -> a ec. ms Y"
			'(Lsyl (bi2i @ !! mBeta x @ oreqd clCong bEqSet1) orl))
		(theorem F bkS_fAddInd ((a set)) #"zIndC (bkS_fAddP a)"
			'(iani
				(!! ax_gen z @ Lsyl (bi2i bkS_fAddAt) @ iand finiteZero @ !! opsUse b
					(La1i (!! successorExists b)) @ mpbird
					(Lsyl tagElt @ mEqTrd (Lsyl Taddeq2 (Lsyl mZeroBridge anl))
						(!! opsUse c (La1i (!! ax_6 c)) @ opsAddBase (Lsyl mSuccBridge anlr) anll
							(mpbird (Lsyl plusZero anll) anr))) (La1i @ mpbir mSuccBit @ orr eqid))
				(!! ax_gen d @ !! ax_gen e @ exp @ Lsyl (bi2i bkS_fAddAt) @ iand
					(sylc finiteStep (Lsyl anl (Lsyl (bi1i bkS_fAddAt) anl)) anr) @ !! opsUse b
					(La1i (! successorExists a b)) @ !! opsUse y (La1i (! ax_6 y d)) @ !! opsUsePlus y u
					(mpbird (Lsyl bFin anr) (Lsyl anl (Lsyl (bi1i bkS_fAddAt) (Lsyl anl anll)))) @ !!
					opsUse v (La1i (! successorExists u v)) @ mpbird
					(Lsyl tagElt @ mEqTrd (Lsyl Taddeq2 (Lsyl mSuccBridge (Lsyl anr an4l)))
						(opsAddStep (Lsyl mSuccBridge an3lr) (Lsyl (bi2i mSetEq) anllr)
							(mpbird (Lsyl bFin anllr) (Lsyl anl (Lsyl (bi1i bkS_fAddAt) (Lsyl anl an4l))))
							(mpbird (Lsyl succEqL anllr) (Lsyl anr an4l)) anlr anr))
					(Lsyl bkS_fInSucc (Lsyl anr (Lsyl (bi1i bkS_fAddAt) (Lsyl anl an4l)))))))
		(theorem F bkS_fltFin ((B class) (bound a set)) #"paLT a B -> pNat B -> finiteNat a"
			'(!! eex d @ exp @ !! opsUse n anr @ sylc bkS_fMemFin (Lsyl anl anr) @ Lsyl (bi1i mMember) @
				mpbid (Lsyl tagElt @ mEqTrd (Lsyl anr (Lsyl anl anl)) (opsSym (Lsyl anr anr))) @ Lsyl anr
				@ Lsyl (bi1i bkS_fAddAt) @ Lsyl (finiteInduction bkS_fAddInd) (Lsyl anl (Lsyl anl anl))))
		# Congruences of the frame address, the encoding and `bk_val`
		(theorem F bkS_fxaCong ((L N X Y class)) #"X = Y -> bk_xa L N X = bk_xa L N Y"
			'(Taddeq2d @ Tmuleq2d @ Lsyl wrCode_theCong @ !! mAbsCond aux1 @ aneq2d @ !! exeqd aux2 @ aneq2d @ aneq1d @
				Lsyl Teqeq1 Lid))
		(theorem F bkS_fvalCong ((L D Y Y2 X class)) #"Y = Y2 -> (bk_val L D Y X <-> bk_val L D Y2 X)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				'(aneqd (exeqd @ exeqd @ aneq1d @ aneq1d @ Lsyl Teqeq2 Lid)
					(aleqd @ aleqd @ imeq1d @ Lsyl Teqeq1 Lid))))
		# Block `j` is in the program
		(theorem F bkS_fblkAt ((L D J class) (bound v s b set))
			#"bk_blockOk L D J -> E. v E. s E. b bk_at L J = ir_block v s b"
			(with-dummies (aux1 aux2 aux3 aux4) 'anll))
		(theorem F bkS_fblockIn ((L D class) (j set))
			#"bk_src L D -> word_below (bk_nb L) j -> ir_block (bk_bv L j) (bk_sig L j) (bk_body L j) e. bk_prog L"
			(mm1-proof
				(let* ((pa '(Lsyl bkS_fblockParts anlr)))
					(let*
						((aeq
								(list 'mEqTrd (list 'sylc 'ir_pairEq (list 'Lsyl 'anl pa) (list 'sylc 'ir_pairEq `(Lsyl anrl ,pa) `(Lsyl anrr ,pa))) (list 'mEqTrd '(Lsyl ir_eqcom anlr) '(Lsyl bkS_nthAt anr)))))
						(let*
							((fin (list 'Lsyl (list '!! 'iex 'y) (list 'iand (list 'opsSym aeq) (list 'mpbird '(La1i bkS_fprogEl) (list '!! 'put 'i (list 'exp (list 'iand '(mpbird (Lsyl xBelowIdx anl) (Lsyl anr (Lsyl anll anr))) '(mpbird (Lsyl bkS_LnthCongJ (Lsyl (bi2i mSetEq) anl)) (Lsyl anr anr))))))))))
							(let*
								((hget '(exp (exp (Lmpd (Lsyl bkS_fblkAt (Lmpd (mpbird (Lsyl xBelowIdx anll) anr) anlr)) (!! eximd v1 (!! eximd s1 (!! eximd b1 (bi1d (Lsyl Teqeq1 (Lsyl bkS_fatCong (Lsyl (bi2i mSetEq) anll))))))))))))
								(with-dummies (aux1 aux2 aux3) (sExps 2 (list 'Lmpd (list 'Lmpd 'anr (list 'Lsyl (list '!! 'get 'j2 hget) '(Lsyl anrl anl))) (sElim '(v1 s1 b1) (list 'Lmpd (sApp 'bkS_listNth '(Lsyl anll anll) '(Lsyl indNatCv (Lsyl anl anlr)) '(Lsyl anr anlr)) (sElim '(y) fin))))))))))))
		# An `exit` outcome exists for every value (UB when it is not a bit)
		(theorem F bkS_ft1I ((bound z set) (w set)) #"zEmpty z -> upair z z w -> yT1 w"
			'(exp (!! iex z)))
		(theorem F bkS_ft1Ex ((bound w set)) #"E. w yT1 w"
			'(!! eex z (mpi (!! pairExists w) @ !! eximd w bkS_ft1I) (!! emptySet z)))
		(theorem F bkS_fxI ((bound w t set) (o r set)) #"yT1 w -> upair r r t -> zOp w t o -> yX o r"
			'(exp @ exp @ Lsyl (!! iex w) @ iand anll (Lsyl (!! iex t) (iand anlr anr))))
		(theorem F bkS_fxEx ((bound o set) (r set)) #"E. o yX o r"
			'(!! eex w
				(!! eex t (Lcom12 @ exp @ mpi (!! orderedPairExists o) @ !! eximd o @ imp bkS_fxI)
					(!! pairExists t)) bkS_ft1Ex))
		(theorem F bkS_fexitEx ((V class) (r set) (bound o set)) #"E. o yExit V o r"
			'(cases (Lmpd (La1i bkS_fxEx) @ !! eximd o @ exp @ orld @ orld @ iand anl anr)
				(casesd
					(exp @ Lmpd (La1i bkS_fxEx) @ !! eximd o @ exp @ orld @ orrd @ iand (Lsyl anr anl) anr)
					(exp @ !! opsUseZero e0 @ !! put o @ exp @ orrd @ iand
						(iand (Lsyl anl (Lsyl anl anr)) (Lsyl anr (Lsyl anl anr)))
						(mpbird (Lsyl emptyCong anl) (Lsyl anr anr))))))
		# The outcome inclusion of `bk_srcAt`, folded so that its binder stays out of contexts
		(def F local bkS_foutSub ((L class) (s s0 set) (dummy o set)) wff
			#"A. o (ir_out word_V (bk_prog L) s o -> ir_out word_V (bk_prog L) s0 o)")
		# `bk_exitSrc` with the source position spelled out
		(theorem F bkS_fexit
			((L D class) (c0 J set) (T class) (g w s x c set) (bound v e c2 S b s0 z n t set))
			#"bk_ok L D -> word_below (bk_nb L) J -> T = ir_exit x -> ir_look g x c -> v = bk_bv L J -> zOp v e c2 -> yReach (bk_mach L) c0 c2 -> S = bk_sig L J -> ir_typed word_V (bk_prog L) e S -> b = bk_body L J -> ir_start b e s0 -> bkS_foutSub L s s0 -> E. z E. n E. t ((zEmpty z /\ zEmpty n) /\ (t = T /\ ir_state z t g w n s)) -> bk_exits L c0 c"
			(mm1-proof
				(let*
					((h (lambda (k) (list 'Lsyl (sH 12 k) 'anll)))
						(zb (lambda (p) (list 'Lsyl p '(Lsyl anr anl)))))
					(let*
						((src (list 'Lsyl 'anl (h 1)))
							(out0
								(list 'Lmpd (list 'mpbird (sApp 'bkS_srcExit (zb 'anll) (zb 'anlr) (h 4) (list 'mEqTrd (zb 'anrl) (h 3)) (zb 'anrr)) 'anr) (list 'Lsyl 'eal (h 12)))))
						(let*
							((blk (list 'mpbird (list 'Lsyl 'irt_elCong (list 'sylc 'ir_pairEq (h 5) (list 'sylc 'ir_pairEq (h 8) (h 10)))) (sApp 'bkS_fblockIn src (h 2)))))
							(let*
								((den (list 'Lsyl '(!! iex v) (list 'Lsyl '(!! iex e) (list 'iand (h 6) (list 'Lsyl '(!! iex S) (list 'Lsyl '(!! iex b) (list 'iand (list 'iand blk (h 9)) (list 'Lsyl '(!! iex s0) (list 'iand (h 11) out0))))))))))
								(let* ((run (list 'mpbird '(La1i ir_machineRun) (list 'iand (list 'Lsyl 'anr (list 'Lsyl 'anrr src)) (list 'mpbird '(La1i ir_denRun) den))))) (with-dummies (aux1 aux2) (sExps 12 (sElim '(z n t) (list 'Lmpd '(La1i bkS_fexitEx) (sElim '(o1) (list 'Lsyl '(!! iex c2) (list 'Lsyl '(!! iex o1) (list 'iand (list 'iand (h 7) run) 'anr)))))))))))))))
		# Advancing the source position: a step of every state at node `T` to a state at `k`, with the same outcomes
		(def F local bkS_foutIff ((L class) (s s2 set) (dummy o set)) wff
			#"A. o (ir_out word_V (bk_prog L) s o <-> ir_out word_V (bk_prog L) s2 o)")
		(def F local bkS_fstep ((L T class) (g w s k g2 w2 set) (dummy n s2 t z set)) wff
			#"A. z A. n A. t (zEmpty z -> zEmpty n -> t = T -> ir_state z t g w n s -> E. s2 (ir_state z k g2 w2 n s2 /\ bkS_foutIff L s s2))")
		(theorem F bkS_foutTr ((L class) (s s0 s2 set))
			#"bkS_foutSub L s s0 -> bkS_foutIff L s s2 -> bkS_foutSub L s2 s0"
			'(exp @ !! iald o7 @ exp @ Lmpd (mpbird (Lsyl eal anlr) anr) (Lsyl eal anll)))
		(theorem F bkS_fnext2
			((L class) (c0 J set) (T K class) (g w s k g2 w2 set) (bound v e c2 S b s0 z n t0 s2 set))
			#"v = bk_bv L J -> zOp v e c2 -> yReach (bk_mach L) c0 c2 -> S = bk_sig L J -> ir_typed word_V (bk_prog L) e S -> b = bk_body L J -> ir_start b e s0 -> bkS_foutSub L s s0 -> bkS_fstep L T g w s k g2 w2 -> K = k -> E. z E. n E. t0 ((zEmpty z /\ zEmpty n) /\ (t0 = T /\ ir_state z t0 g w n s)) -> E. s2 bk_srcAt L c0 J K g2 w2 s2"
			(mm1-proof
				(let*
					((h (lambda (k) (list 'Lsyl (sH 10 k) 'anl))) (zb (lambda (p) (list 'Lsyl p 'anr)))
						(hD (lambda (k) (list 'Lsyl (sH 10 k) 'anll)))
						(zD (lambda (p) (list 'Lsyl p '(Lsyl anr anl)))))
					(let*
						((step
								(list 'Lmpd (zb 'anrr) (list 'Lmpd (zb 'anrl) (list 'Lmpd (zb 'anlr) (list 'Lmpd (zb 'anll) (list 'Lsyl 'eal (list 'Lsyl 'eal (list 'Lsyl 'eal (h 9))))))))))
						(let*
							((ez (list 'Lsyl '(!! iex z) (list 'Lsyl '(!! iex n) (list '!! 'put 't (list 'exp (list 'iand (list 'iand (list 'Lsyl (zD 'anll) 'anr) (list 'Lsyl (zD 'anlr) 'anr)) (list 'iand (list 'mEqTrd '(Lsyl (bi2i mSetEq) anl) (list 'opsSym (list 'Lsyl (hD 10) 'anr))) '(mpbird (Lsyl sem_stCb anl) (Lsyl anl (Lsyl anr anr)))))))))))
							(let*
								((src (sIexs '(v e c2 S b s0) (list 'iand (list 'iand (list 'iand (hD 1) (hD 2)) (hD 3)) (list 'iand (list 'iand (list 'iand (hD 4) (hD 5)) (list 'iand (hD 6) (hD 7))) (list 'iand ez (sApp 'bkS_foutTr (hD 8) '(Lsyl anr anr))))))))
								(with-dummies (aux1) (sExps 10 (sElim '(z n t0) (list 'Lmpd step (list '!! 'eximd 's2 (list 'exp src))))))))))))
		(theorem F bkS_fnext ((L class) (c0 J set) (T K class) (g w s k g2 w2 set) (bound s2 set))
			#"bk_srcAt L c0 J T g w s -> bkS_fstep L T g w s k g2 w2 -> K = k -> E. s2 bk_srcAt L c0 J K g2 w2 s2"
			(mm1-proof
				(let* ((h (lambda (k) (list 'Lsyl (sH 3 k) 'anl))) (X1 '(Lsyl anl anr)) (X2 '(Lsyl anr anr)))
					(let* ((Sx (list 'Lsyl 'anll X2)) (Bx (list 'Lsyl 'anlr X2)) (Y (list 'Lsyl 'anr X2)))
						(with-dummies (aux1 aux2 aux3 aux4)
							(sExps 3
								(list 'Lmpd (sH 3 1) (sElim '(v e c2 S b s0) (sApp 'bkS_fnext2 (list 'Lsyl 'anll X1) (list 'Lsyl 'anlr X1) (list 'Lsyl 'anr X1) (list 'Lsyl 'anl Sx) (list 'Lsyl 'anr Sx) (list 'Lsyl 'anl Bx) (list 'Lsyl 'anr Bx) (list 'Lsyl 'anr Y) (h 2) (h 3) (list 'Lsyl 'anl Y))))))))))
		# Congruences in the node position
		(theorem F bkS_fxaCongN ((L N N2 X class)) #"N = N2 -> bk_xa L N X = bk_xa L N2 X"
			'(Taddeq2d @ Tmuleq2d @ Lsyl wrCode_theCong @ !! mAbsCond aux1 @ aneq2d @ !! exeqd aux2 @ aneq2d @ aneq2d @
				Lsyl Teqeq2 Lid))
		(theorem F bkS_fenCongT ((L J M T T2 class)) #"T = T2 -> bk_en L J M T = bk_en L J M T2"
			'(Lsyl Taddeq2 (Lsyl bkS_ucong Lid)))
		(theorem F bkS_ftyCongT ((L J M T T2 N Y class))
			#"T = T2 -> (bk_ty L J M T N Y <-> bk_ty L J M T2 N Y)"
			'(oreqd
				(oreqd (!! exeqd aux1 @ aneq2d @ aneq1d @ Lsyl Teqeq2 @ Lsyl bkS_fenCongT Lid)
					(!! exeqd aux2 @ aneqd (aneq1d @ Lsyl lit_belowLen Lid)
						(aneq1d @ Lsyl Teqeq2 @ Lsyl bkS_fenCongT Lid)))
				(!! exeqd aux3 @ aneq1d @ aneq2d @ Lsyl Teqeq1 @ Lsyl Taddeq1 @ Lsyl bkS_fenCongT Lid)))
		(theorem F bkS_fnodeCongT ((L J M T T2 class)) #"T = T2 -> bk_node L J M T = bk_node L J M T2"
			'(!! mAbsCond aux1 @ !! exeqd aux2 @ !! exeqd aux3 @ !! exeqd aux4 @ !! exeqd aux5 @ !! exeqd aux6 @ aneq2d @ aneq1d @ aneq2d @ Lsyl Teqeq2
				Lid))
		(theorem F bkS_fsrcCong ((L class) (c0 set) (J T T2 class) (g w s set))
			#"T = T2 -> (bk_srcAt L c0 J T g w s <-> bk_srcAt L c0 J T2 g w s)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
				'(exeqd @ exeqd @ exeqd @ exeqd @ exeqd @ exeqd @ aneq2d @ aneq2d @ aneq1d @ exeqd @ exeqd @
					exeqd @ aneq2d @ aneq1d @ Lsyl Teqeq2 Lid)))
		(theorem F bkS_fframeCongT ((L D J M T T2 class) (g m set))
			#"T = T2 -> (bk_frame L D J M T g m <-> bk_frame L D J M T2 g m)"
			'(!! aleqd aux1 @ imeqd (Lsyl lit_belowLen @ Lsyl bkS_fenCongT Lid) @ !! exeqd aux2 @ !! exeqd aux3 @ aneqd
				(aneq2d @ Lsyl bkS_ftyCongT Lid)
				(aneq2d @ bkS_frdD (Lsyl bkS_fxaCongN @ Lsyl bkS_fenCongT Lid) (La1i mEqId))))
		(theorem F bkS_fhereCongT ((L D class) (c0 set) (J M T T2 class) (g w s m set))
			#"T = T2 -> (bk_here L D c0 J M T g w s m <-> bk_here L D c0 J M T2 g w s m)"
			'(aneqd (Lsyl bkS_fsrcCong @ Lsyl bkS_fnodeCongT Lid) (aneq1d @ Lsyl bkS_fframeCongT Lid)))
		(theorem F bkS_fimim2 ((a b c d e wff) (h1 #"a /\ c -> b") (h2 #"a /\ c -> d -> e"))
			#"a -> (b -> d) -> c -> e"
			'(exp @ exp @ Lmpd (Lmpd (Lsyl h1 (iand anll anr)) anlr) (Lsyl h2 (iand anll anr))))
		# The frame at a node with the same environment size and the static types kept
		(def F local bkS_ftyImp ((L J M T M2 T2 class) (dummy N Y set)) wff
			#"A. N A. Y (pNat N -> bk_ty L J M T N Y -> bk_ty L J M2 T2 N Y)")
		(theorem F bkS_frameKeep ((L D J M T M2 T2 class) (g m set))
			#"bk_en L J M2 T2 = bk_en L J M T -> bkS_ftyImp L J M T M2 T2 -> bk_frame L D J M T g m -> bk_frame L D J M2 T2 g m"
			(mm1-proof
				(let* ((h (lambda (k) (list 'Lsyl (sH 3 k) 'anl))) (ni '(Lsyl indNatCv (Lsyl anl anr))))
					(refine
						(sExps 3
							(list 'Lmpd (sH 3 3)
								(list '!! 'alimd 'i (list 'bkS_fimim2 (list 'mpbid (list 'Lsyl 'lit_belowLen (h 1)) 'anr) (list '!! 'eximd 'x (list '!! 'eximd 'y (list 'animd (list 'anim2d (list 'Lmpd ni (list 'Lsyl 'eal (list 'Lsyl 'eal (h 2))))) (list 'anim2d (list 'bi1d (list 'bkS_frdD (list 'Lsyl 'bkS_fxaCongN (list 'opsSym (h 1))) '(La1i mEqId)))))))))))))))
		# From `G /\ b /\ c -> d -> e`: rewrite the conclusion of a two-premise implication
		(theorem F bkS_fim2 ((a b c d e wff) (h #"a /\ b /\ c -> d -> e"))
			#"a -> (b -> c -> d) -> b -> c -> e"
			'(exp @ exp @ exp @ Lmpd (Lmpd anr (Lmpd anlr anllr)) (Lsyl h (iand (iand an3l anlr) anr))))
		# Frozen interface: source transitions at the node level
		# The start: block 0, node 0 with the loaded image
		# An argument of static type `Y`: its value and the encoded value in its frame cell
		(theorem F pub bk_hereArg ((L D class) (c0 set) (J M T class) (g w s m x set) (Y class) (bound v set))
			#"bk_here L D c0 J M T g w s m -> bk_arg L J M T x Y -> E. v (ir_look g x v /\ (bk_val L D Y v /\ a64_rd m (bk_xa L (bk_en L J M T) x) (bk_enc L D Y v)))"
			(mm1-proof
				(let*
					((here '(Lsyl anll anl)) (xe '(Lsyl anrl anl)) (lt '(Lsyl anl (Lsyl anrr anl)))
						(tyY '(Lsyl anr (Lsyl anrr anl))) (nth '(Lsyl anll anr)) (ty2 '(Lsyl anlr anr))
						(val '(Lsyl anrl anr)) (rd '(Lsyl anrr anr)))
					(let* ((fin (sApp 'bkS_fltFin lt '(La1i bkS_enNat))))
						(let* ((nn (list 'Lsyl 'indNatCv fin)))
							(let* ((ye (sApp 'bkS_tyFun nn ty2 tyY)))
								(let* ((body (list 'iand (list 'mpbird (sApp 'bkS_lookNth nn xe) nth) (list 'iand (list 'mpbid (list 'Lsyl 'bkS_fvalCong ye) val) (list 'mpbid (list 'bkS_frdD (list 'Lsyl 'bkS_fxaCong (list 'opsSym xe)) (list 'Lsyl 'bkS_fencCong ye)) rd))))) (let* ((cfin (sApp 'bkS_fltFin '(Lsyl anl anrr) '(La1i bkS_enNat)))) (refine (sExps 2 (list 'Lmpd (sH 2 2) (sElim '(n) (list 'Lmpd (list 'Lmpd (list 'iand cfin '(Lsyl anl anrr)) (list 'Lsyl '(!! eal n) '(Lsyl anrl anll))) (list '!! 'eximd 'v (sElim '(y2) body)))))))))))))))
		# Writes outside the environment's frame cells and the tables keep the position
		(theorem F pub bk_worldWr ((L D class) (w m m2 set) (C X class))
			#"bk_ok L D -> bk_world L D w m -> a64_wr m (bk_ca L C) X m2 -> pNat C -> paLT C bk_fs -> bk_world L D w m2"
			(mm1-proof
				(let* ((q (lambda (k) (sQ '(l l) 5 k))))
					(let* ((nr '(Lsyl indNatCv (Lsyl anl anlr))) (ni '(Lsyl indNatCv (Lsyl anl anr))))
						(let* ((nIn (list 'sylc 'pAddNat (list 'sylc 'pMulNat nr '(La1i pTheNat)) ni)))
							(let*
								((keep (sApp 'bkS_fkeepHi (list 'Lsyl 'anl (q 1)) (q 3) (q 4) (list 'sylc 'pAddNat '(La1i tu40) nIn) (sApp 'wrW_ltAddR (q 4) nIn (q 5)))))
								(with-dummies (aux1 aux2 aux3) (sExps 5 (list 'Lmpd (sH 5 2) (list '!! 'alimd 'r (list '!! 'alimd 'i (list 'bkS_fim2 (list '!! 'eximd 'x (list '!! 'eximd 'h (list '!! 'eximd 'y (list 'anim2d (list 'anim2d keep)))))))))))))))))
		(theorem F pub bk_hereWr ((L D class) (c0 set) (J M T class) (g w s m m2 set) (C X class))
			#"bk_ok L D -> bk_here L D c0 J M T g w s m -> a64_wr m (bk_ca L C) X m2 -> pNat C -> ~ paLT C (bk_en L J M T) -> paLT C bk_fs -> bk_here L D c0 J M T g w s m2"
			(sExps 6
				(list 'iand (list 'Lsyl 'anl (sH 6 2))
					(list 'iand
						(sApp 'bkS_frameWr (list 'Lsyl 'anl (sH 6 1)) (sH 6 3) (sH 6 4) (sH 6 5)
							(list 'Lsyl 'anrl (sH 6 2)))
						(sApp 'bk_worldWr (sH 6 1) (list 'Lsyl 'anrr (sH 6 2)) (sH 6 3) (sH 6 4) (sH 6 6))))))
		# Pushing a result: the new index 0 is in frame cell `en`, index `j + 1` is old index `j`
		(theorem F bkS_fnumCong ((N N2 class)) #"N = N2 -> bk_num N = bk_num N2"
			'(!! mAbsCond aux1 @ !! exeqd aux2 @ !! exeqd aux3 @ !! exeqd aux4 @ aneq1d @ aneq2d @ Lsyl Teqeq2 Lid))
		(theorem F bkS_ftyCongN ((L J M T N N2 Y class))
			#"N = N2 -> (bk_ty L J M T N Y <-> bk_ty L J M T N2 Y)"
			'(oreqd
				(oreqd (!! exeqd aux1 @ aneq2d @ aneq1d @ Lsyl Teqeq1 @ Lsyl Taddeq1 @ Lsyl Taddeq2 Lid)
					(!! exeqd aux2 @ aneq2d @ aneq1d @ Lsyl Teqeq1 @ Lsyl Taddeq1 @ Lsyl Taddeq2 Lid))
				(!! exeqd aux3 @ aneq1d @ aneq2d @ Lsyl Teqeq2 @ Lsyl Taddeq1 Lid)))
		(def F local bkS_ftyShift ((L J M T M2 T2 class) (dummy N Y set)) wff
			#"A. N A. Y (pNat N -> bk_ty L J M T N Y -> bk_ty L J M2 T2 (ms N) Y)")
		(def F local bkS_fslotP ((L D J M T class) (g m i set) (dummy x y set)) wff
			#"E. x E. y ((bk_nth g i x /\ bk_ty L J M T i y) /\ (bk_val L D y x /\ a64_rd m (bk_xa L (bk_en L J M T) (bk_num i)) (bk_enc L D y x)))")
		(define (sPushPart which)
			(let*
				((hC (lambda (k) (list 'Lsyl (sH 8 k) 'anl))) (hD (lambda (k) (list 'Lsyl (sH 8 k) 'anll)))
					(hE (lambda (k) (list 'Lsyl (sH 8 k) 'anll))) (nEn '(La1i bkS_enNat)))
				(let*
					((hF (lambda (k) (list 'Lsyl (hE k) 'anl)))
						(ieqE '(mEqTrd (opsSym anrr) (Dadd11 (Lsyl indNatCv anrl))))
						(njE '(Lsyl indNatCv anrl)))
					(let*
						((ieqF (list 'Lsyl ieqE 'anl)) (njF (list 'Lsyl njE 'anl))
							(niF '(Lsyl indNatCv (Lsyl anl (Lsyl anlr anl)))))
						(let*
							((eq0 (list 'mEqTrd (list 'Lsyl 'Taddeq1 (list 'Dadd02 nEn)) (list 'mEqTrd '(La1i (Taddeq2 Tb10)) (list 'mEqTrd (list 'Dadd12 nEn) (list 'opsSym (hD 2)))))))
							(let*
								((case0 (sIexs '(x y0) (list 'iand (list 'iand (list 'mpbid '(Lsyl bkS_LnthCongJ anr) (list 'Lsyl 'bkS_nthZero (hD 7))) (list 'mpbid '(Lsyl bkS_ftyCongN anr) (hD 4))) (list 'iand (hD 5) (list 'mpbird (list 'bkS_frdD (list 'mEqTrd '(Lsyl bkS_fxaCong (Lsyl bkS_fnumCong (Lsyl Teqcom anr))) (sApp 'bk_xaCell '(La1i pZeroNat) nEn eq0)) '(La1i mEqId)) (list 'Lsyl 'bk_wrRd (hD 6))))))))
								(let* ((ltj (list 'ordSuccDown njE nEn (list 'mpbid (list 'Lsyl 'word_ltCongL ieqE) (list 'mpbid (list 'Lsyl 'ordLtCongR (hE 2)) '(Lsyl anr anlr)))))) (let* ((xa1 (sApp 'bk_xaCell njF '(Lsyl indNatCv anrl) '(Lsyl anl anrr))) (xa2 (sApp 'bk_xaCell niF '(Lsyl indNatCv anrl) (list 'mEqTrd (list 'Lsyl 'Taddeq1 (list 'Taddeq2d ieqF)) (list 'mEqTrd (list 'Lsyl 'Taddeq1 (list 'DaddS2 '(Lsyl indNatCv anrl) njF)) (list 'mEqTrd (list 'DaddS1 (list 'sylc 'pAddNat '(Lsyl indNatCv anrl) njF) '(La1i tu1)) (list 'mEqTrd '(Tsuceqd (Lsyl anl anrr)) (list 'opsSym (hF 2))))))))) (let* ((rd (list 'exp (list 'mpbird (list 'bkS_frdD (list 'Lsyl xa2 'anl) '(La1i mEqId)) (list 'Lmpd (list 'mpbid (list 'bkS_frdD (list 'Lsyl xa1 'anl) '(La1i mEqId)) 'anr) (sApp 'bkS_fkeepLo (list 'Lsyl (hF 1) 'anl) (list 'Lsyl (hF 6) 'anl) (list 'La1i 'bkS_enNat) '(Lsyl indNatCv (Lsyl anrl anl)) '(Lsyl anr (Lsyl anrr anl)))))))) (let* ((caseP (sElim '(j) (list 'Lmpd (sApp 'bkS_fslot nEn njE ltj) (sElim '(s1) (list 'Lmpd (list 'Lmpd (list 'iand '(Lsyl anrl anl) (list 'Lsyl ltj 'anl)) (list 'Lsyl '(!! eal j) (hF 8))) (list '!! 'eximd 'x1 (list '!! 'eximd 'y1 (list 'animd (list 'animd (list 'bi2d (list 'bitrd (list 'Lsyl 'bkS_LnthCongJ ieqF) (sApp 'bkS_nthSucc njF (hF 7)))) (list 'syld (list 'Lmpd njF (list 'Lsyl 'eal (list 'Lsyl 'eal (hF 3)))) (list 'bi1d (list 'Lsyl 'bkS_ftyCongN (list 'Lsyl 'Teqcom ieqF))))) (list 'anim2d rd)))))))))) (if (= which 0) case0 caseP)))))))))))
		(theorem F bkS_fpush0 ((L D J M T M2 T2 class) (g g2 m m2 i set) (bound x y0 set))
			#"bk_src L D -> bk_en L J M2 T2 = ms (bk_en L J M T) -> bkS_ftyShift L J M T M2 T2 -> bk_ty L J M2 T2 mz y0 -> bk_val L D y0 x -> a64_wr m (bk_ca L (bk_en L J M T)) (bk_enc L D y0 x) m2 -> zOp x g g2 -> bk_frame L D J M T g m -> word_below (bk_en L J M2 T2) i -> mz = i -> bkS_fslotP L D J M2 T2 g2 m2 i"
			(sExps 10 (sPushPart 0)))
		(theorem F bkS_fpushS ((L D J M T M2 T2 class) (g g2 m m2 i set) (bound x y0 set))
			#"bk_src L D -> bk_en L J M2 T2 = ms (bk_en L J M T) -> bkS_ftyShift L J M T M2 T2 -> bk_ty L J M2 T2 mz y0 -> bk_val L D y0 x -> a64_wr m (bk_ca L (bk_en L J M T)) (bk_enc L D y0 x) m2 -> zOp x g g2 -> bk_frame L D J M T g m -> word_below (bk_en L J M2 T2) i -> paLT mz i -> bkS_fslotP L D J M2 T2 g2 m2 i"
			(sExps 9 (sPushPart 1)))
		(theorem F bkS_framePush ((L D J M T M2 T2 class) (g g2 m m2 set) (bound x y0 set))
			#"bk_src L D -> bk_en L J M2 T2 = ms (bk_en L J M T) -> bkS_ftyShift L J M T M2 T2 -> bk_ty L J M2 T2 mz y0 -> bk_val L D y0 x -> a64_wr m (bk_ca L (bk_en L J M T)) (bk_enc L D y0 x) m2 -> zOp x g g2 -> bk_frame L D J M T g m -> bk_frame L D J M2 T2 g2 m2"
			(mm1-proof
				(let*
					((hs
							(lambda (f)
								(list 'exp (sApp f (sQ '(l l) 8 1) (sQ '(l l) 8 2) (sQ '(l l) 8 3) (sQ '(l l) 8 4) (sQ '(l l) 8 5) (sQ '(l l) 8 6) (sQ '(l l) 8 7) (sQ '(l l) 8 8) 'anlr 'anr)))))
					(with-dummies (aux1 aux2)
						(sExps 8
							(list '!! 'iald 'i
								(list 'exp (list 'Lmpd '(Lsyl bkS_TzeroLe (Lsyl indNatCv (Lsyl anl anr))) (list 'eord (hs 'bkS_fpush0) (hs 'bkS_fpushS))))))))))
		(theorem F bkS_ftyCongM ((L J M M2 T N Y class))
			#"M = M2 -> (bk_ty L J M T N Y <-> bk_ty L J M2 T N Y)"
			'(oreqd
				(oreqd
					(!! exeqd aux1 @ aneqd (aneq1d @ Lsyl lit_belowLen Lid)
						(aneq1d @ Lsyl Teqeq2 @ bkS_nenCongM Lid))
					(!! exeqd aux2 @ aneqd (aneq2d @ Lsyl bkS_nisOpCong @ Lsyl bkS_nCongM Lid)
						(aneqd
							(Teqeqd (Lsyl Taddeq1 @ Lsyl Taddeq1 @ bkS_nenCongM Lid) (bkS_nenCongM Lid))
							(Lsyl bkS_nresCong @ Lsyl bkS_nCongM Lid))))
				(!! exeqd aux3 @ aneq1d @ aneq2d @ Lsyl Teqeq1 @ Lsyl Taddeq1 @ bkS_nenCongM Lid)))
		(theorem F bkS_fframeCongM ((L D J M M2 T class) (g m set))
			#"M = M2 -> (bk_frame L D J M T g m <-> bk_frame L D J M2 T g m)"
			'(!! aleqd aux1 @ imeqd (Lsyl lit_belowLen @ bkS_nenCongM Lid) @ !! exeqd aux2 @ !! exeqd aux3 @ aneqd
				(aneq2d @ Lsyl bkS_ftyCongM Lid)
				(aneq2d @ bkS_frdD (Lsyl bkS_fxaCongN @ bkS_nenCongM Lid) (La1i mEqId))))
		(theorem F bkS_fhereCongM ((L D class) (c0 set) (J M M2 T class) (g w s m set))
			#"M = M2 -> (bk_here L D c0 J M T g w s m <-> bk_here L D c0 J M2 T g w s m)"
			'(aneqd (Lsyl bkS_fsrcCong @ Lsyl bkS_nCongM Lid) (aneq1d @ Lsyl bkS_fframeCongM Lid)))
		# Advancing past an operation at an explicit next node `(M2, T2)`
		(theorem F bkS_fadv
			((L D class) (c0 J set) (M T M2 T2 class) (g w s m k g2 m2 set) (bound x y0 s2 set))
			#"bk_ok L D -> bk_here L D c0 J M T g w s m -> bk_node L J M2 T2 = k -> bk_en L J M2 T2 = ms (bk_en L J M T) -> bkS_ftyShift L J M T M2 T2 -> bk_ty L J M2 T2 mz y0 -> bk_val L D y0 x -> a64_wr m (bk_ca L (bk_en L J M T)) (bk_enc L D y0 x) m2 -> zOp x g g2 -> bkS_fstep L (bk_node L J M T) g w s k g2 w -> paLT (bk_en L J M T) bk_fs -> E. s2 bk_here L D c0 J M2 T2 g2 w s2 m2"
			(mm1-proof
				(let* ((h (lambda (k) (sH 11 k))))
					(refine
						(sExps 11
							(list 'Lmpd (sApp 'bkS_fnext (list 'Lsyl 'anl (h 2)) (h 10) (h 3))
								(list '!! 'eximd 's2 (list 'exp (list 'iand 'anr (list 'iand (list 'Lsyl (sApp 'bkS_framePush (list 'Lsyl 'anl (h 1)) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9) (list 'Lsyl 'anrl (h 2))) 'anl) (list 'Lsyl (sApp 'bk_worldWr (h 1) (list 'Lsyl 'anrr (h 2)) (h 8) '(La1i bkS_enNat) (h 11)) 'anl)))))))))))
		# Advancing past an operation to `(bk_fwM M T, bk_fwT T)`
		(theorem F bkS_fadvW ((L D class) (c0 J M T g w s m f a k g2 m2 set) (bound x y0 s2 set))
			#"bk_ok L D -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> bk_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f a k -> bk_resTy (bk_node L J M T) y0 -> bk_val L D y0 x -> a64_wr m (bk_ca L (bk_en L J M T)) (bk_enc L D y0 x) m2 -> zOp x g g2 -> bkS_fstep L (bk_node L J M T) g w s k g2 w -> paLT (bk_en L J M T) bk_fs -> E. s2 bk_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(mm1-proof
				(let* ((h (lambda (k) (list 'Lsyl (sH 11 k) 'anl))))
					(let*
						((nM (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (h 2))))
							(nT (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (h 3))))
							(isOp (list 'Lsyl 'bkS_isOpI (h 5))) (up2 (lambda (p) (list 'Lsyl p 'anll)))
							(tr
								(lambda (r eM eT) (list 'Lmpd r (list '!! 'eximd 's2 (list 'exp (list 'mpbid (list 'bitrd (list 'Lsyl 'bkS_fhereCongM (list 'Lsyl eM 'anl)) (list 'Lsyl 'bkS_fhereCongT (list 'Lsyl eT 'anl))) 'anr)))))))
						(let* ((cT '(Lsyl bkS_nCongT anr)))
							(let* ((nd0 (list 'mEqTrd (list 'opsSym cT) (h 5))))
								(let* ((cz (tr (sApp 'bkS_fadv (h 1) (h 4) (sApp 'bkS_nodeNextS nM (list 'orld nd0)) (list 'mEqTrd (sApp 'bkS_enOpS nM (list 'Lsyl 'bkS_isOpI nd0)) (list 'Tsuceqd '(bkS_nenCongT (Lsyl Teqcom anr)))) (list '!! 'iald 'N7 (list '!! 'iald 'Y7 (list 'exp (list 'exp (sApp 'bkS_tyOpS (up2 nM) (up2 (list 'Lsyl 'bkS_isOpI nd0)) 'anlr (list 'mpbid (list 'Lsyl 'bkS_ftyCongT (up2 'anr)) 'anr)))))) (sApp 'bkS_tyResS nM (list 'mpbid (list 'Lsyl 'bkS_nresCong cT) (h 6))) (h 7) (h 8) (h 9) (h 10) (h 11)) '(opsSym (Lsyl wr_iteT anr)) '(opsSym (Lsyl wr_iteT anr)))) (cn (tr (sApp 'bkS_fadv (h 1) (h 4) (sApp 'bkS_nodeNextT nM nT (list 'orld (h 5))) (sApp 'bkS_enOpT nM nT isOp) (list '!! 'iald 'N7 (list '!! 'iald 'Y7 (list 'exp (list 'exp (sApp 'bkS_tyOpT (up2 nM) (up2 nT) (up2 isOp) 'anlr 'anr))))) (sApp 'bkS_tyResT nM nT (h 6)) (h 7) (h 8) (h 9) (h 10) (h 11)) '(opsSym (Lsyl wr_iteF anr)) '(opsSym (Lsyl wr_iteF anr))))) (refine (sExps 11 (list 'casesd (list 'exp cz) (list 'exp cn)))))))))))
		# Operations with different head tags differ
		(theorem F bkS_fhd
			((A B X Y class) (f set) (hA #"ir_isSet A") (hB #"ir_isSet B") (hX #"ir_isSet X")
				(hY #"ir_isSet Y") (ne #"~ A = B"))
			#"f = ir_pair A X -> ~ f = ir_pair B Y"
			'(mtd (La1i ne)
				(exp
					(Lsyl anl
						(Lsyl (ax_mp hY (ax_mp hB (ax_mp hX (ax_mp hA ir_pairInjC)))) (sylc ir_eqtr3 anl anr))))))
		(define sNumSets
			'(ir_czIsSet ir_catS1 ir_catS2 ir_catS3 ir_catS4 ir_catS5 ir_catS6 ir_catS7 ir_catS8 ir_catS9
				ir_catS10 ir_n11IsSet))
		(define (sNumNe i j)
			(if (= i 0) 'ir_catZNe
				(if (= j 0) '(mt ir_eqcom ir_catZNe)
					(list 'ir_catSNe (sNumNe (- i 1) (- j 1)) (mm1-nth (- i 1) sNumSets)
						(mm1-nth (- j 1) sNumSets)))))
		(define sKinds
			'((0 ir_setIsSet) (1 ir_setIsSet) (2 ir_czIsSet) (3 ir_czIsSet) (4 ir_czIsSet) (8 ir_catPS)
				(10 ir_catPS) (7 ir_setIsSet) (11 ir_czIsSet)))
		(define (sNeq mine other p q)
			(let ((%m0 mine))
				(cond
					((and (mm1-pair? %m0) (mm1-pair? (cdr %m0)) (mm1-null? (cdr (cdr %m0))))
						(let* ((mt (car %m0)) (ms (car (cdr %m0))))
							(let ((%m1 other))
								(cond ((and (mm1-pair? %m1) (mm1-pair? (cdr %m1)) (mm1-null? (cdr (cdr %m1)))) (let* ((ot (car %m1)) (os (car (cdr %m1)))) (list 'sylc 'absurd (list 'Lsyl (list 'bkS_fhd (mm1-nth mt sNumSets) (mm1-nth ot sNumSets) ms os (sNumNe mt ot)) p) q))) (else (error "match: no arm matches" %m1))))))
					(else (error "match: no arm matches" %m0)))))
		(define (sOkSel mine)
			(let* ((mk (mm1-nth mine sKinds)) (p '(Lsyl anl anl)))
				(let*
					((ex (lambda (k vs q) (if (= k mine) 'idd (sElim vs (sNeq mk (mm1-nth k sKinds) p q)))))
						(bin
							(if (mm1-truthy (if (= mine 8) #true (and (>= mine 2) (<= mine 4)))) 'idd
								(list 'syl5 'anl (list 'eord (list 'eord (list 'eord (list 'exp (sNeq mk (mm1-nth 2 sKinds) p 'anr)) (list 'exp (sNeq mk (mm1-nth 3 sKinds) p 'anr))) (list 'exp (sNeq mk (mm1-nth 4 sKinds) p 'anr))) (list 'exp (sNeq mk (mm1-nth 8 sKinds) p 'anr)))))))
					(list 'exp
						(list 'Lmpd 'anr
							(list 'eord
								(list 'eord (list 'eord (list 'eord (list 'eord (ex 0 '(l9) '(Lsyl anll anr)) (ex 1 '(l9) '(Lsyl anll anr))) bin) (ex 5 '(v9 s9) '(Lsyl anll anr))) (ex 6 '(h9 e9) '(Lsyl anll anr)))
								(ex 7 '(e9) '(Lsyl anl anr))))))))
		(theorem F bkS_fokS1 ((L D J M T class) (f a l set))
			#"f = ir_fConst1 l -> bkS_fokC L D J M T f a -> bkS_fk1 f a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (sOkSel 0)))
		(theorem F bkS_fokS64 ((L D J M T class) (f a l set))
			#"f = ir_fConst64 l -> bkS_fokC L D J M T f a -> bkS_fk2 f a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (sOkSel 1)))
		(theorem F bkS_fokSAddr ((L D J M T class) (f a v s set))
			#"f = ir_fAddr v s -> bkS_fokC L D J M T f a -> bkS_fk4 L f a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5) (sOkSel 5)))
		(theorem F bkS_fokSTab ((L D J M T class) (f a h e set))
			#"f = ir_fTable h e -> bkS_fokC L D J M T f a -> bkS_fk5 D f a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (sOkSel 6)))
		(theorem F bkS_fokSGet ((L D J M T class) (f a e set))
			#"f = ir_fGet e -> bkS_fokC L D J M T f a -> bkS_fk6 L J M T f a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5) (sOkSel 7)))
		(theorem F bkU_fokSLt ((L D J M T class) (f a set))
			#"f = ir_fLtU64 -> bkS_fokC L D J M T f a -> bkS_fk3 L J M T f a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5) (sOkSel 8)))
		(theorem F bkS_fokSEq ((L D J M T class) (f a set))
			#"f = ir_fEq64 -> bkS_fokC L D J M T f a -> bkS_fk3 L J M T f a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5) (sOkSel 2)))
		(theorem F bkS_fokSAdd ((L D J M T class) (f a set))
			#"f = ir_fAdd64 -> bkS_fokC L D J M T f a -> bkS_fk3 L J M T f a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5) (sOkSel 3)))
		(theorem F bkS_fokSSub ((L D J M T class) (f a set))
			#"f = ir_fSub64 -> bkS_fokC L D J M T f a -> bkS_fk3 L J M T f a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5) (sOkSel 4)))
		# A source step pushing `x`, in the form of the `bkS_src*` lemmas
		(def F local bkS_fstepX ((L T class) (g w s k x set) (dummy g2 n s2 t z set)) wff
			#"A. z A. n A. t (zEmpty z -> zEmpty n -> t = T -> ir_state z t g w n s -> E. g2 E. s2 ((zOp x g g2 /\ ir_state z k g2 w n s2) /\ bkS_foutIff L s s2))")
		(theorem F bkS_fstepXY ((L T class) (g w s k x g2 set))
			#"bkS_fstepX L T g w s k x -> zOp x g g2 -> bkS_fstep L T g w s k g2 w"
			(mm1-proof
				(let* ((c (lambda (k) (sH 5 k))) (g2p (lambda (k) (list 'Lsyl (sH 2 k) (sH 5 1)))))
					(let*
						((inst
								(list 'Lmpd (c 5) (list 'Lmpd (c 4) (list 'Lmpd (c 3) (list 'Lmpd (c 2) (list 'Lsyl 'eal (list 'Lsyl 'eal (list 'Lsyl 'eal (g2p 1))))))))))
						(refine
							(sExps 2
								(list '!! 'iald 'z (list '!! 'iald 'n (list '!! 'iald 't (sExps 5 (list 'Lmpd inst (list 'Lcom12 (list '!! 'eex 'g3 (list 'Lcom12 (list '!! 'eximd 's2 (list 'exp (list 'iand (list 'mpbid (list 'Lsyl 'sem_stCg (list 'sylc 'opUnique '(Lsyl anll anr) (list 'Lsyl (g2p 2) 'anl))) '(Lsyl anlr anr)) '(Lsyl anr anr))))))))))))))))))
		(theorem F bkS_fwrCongX ((m A X Y m2 class)) #"X = Y -> (a64_wr m A X m2 <-> a64_wr m A Y m2)"
			(with-dummies (aux1) '(aneq1d @ aneq2d @ bkS_frdD (La1i mEqId) Lid)))
		# Advancing past an operation with result `x` written encoded at type `y0`
		(theorem F bkS_fadvV ((L D class) (c0 J M T g w s m f a k m2 set) (bound x y0 g2 s2 set))
			#"bk_ok L D -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> bk_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f a k -> paLT (bk_en L J M T) bk_fs -> bkS_fstepX L (bk_node L J M T) g w s k x -> E. y0 (bk_resTy (bk_node L J M T) y0 /\ (bk_val L D y0 x /\ a64_wr m (bk_ca L (bk_en L J M T)) (bk_enc L D y0 x) m2)) -> E. g2 E. s2 bk_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(mm1-proof
				(let* ((h (lambda (k) (list 'Lsyl (sH 7 k) 'anll))) (yf '(Lsyl anr anl)))
					(refine
						(sExps 7
							(sElim '(y0)
								(list 'Lmpd '(La1i (! orderedPairExists x g g2)) (list '!! 'eximd 'g2 (list 'exp (sApp 'bkS_fadvW (h 1) (h 2) (h 3) (h 4) (h 5) (list 'Lsyl 'anl yf) (list 'Lsyl 'anl (list 'Lsyl 'anr yf)) (list 'Lsyl 'anr (list 'Lsyl 'anr yf)) 'anr (sApp 'bkS_fstepXY (h 7) 'anr) (h 6)))))))))))
		# Result types of operations
		(def F local bkS_fresC ((f set) (Y class) (dummy e h l s v set)) wff
			#"(E. l f = ir_fConst1 l /\ Y = ir_tWord ir_w1) \/ (E. l f = ir_fConst64 l /\ Y = ir_tWord ir_w64) \/ ((f = ir_fEq64 \/ f = ir_fLtU64) /\ Y = ir_tWord ir_w1) \/ ((f = ir_fAdd64 \/ f = ir_fSub64) /\ Y = ir_tWord ir_w64) \/ E. v E. s (f = ir_fAddr v s /\ Y = ir_tCode s) \/ E. h E. e (f = ir_fTable h e /\ Y = ir_tTable ir_w64 e) \/ E. e (f = ir_fGet e /\ Y = e)")
		(theorem F bkS_fresT ((f f1 set) (Y class)) #"f = f1 -> bkS_fresC f Y -> bkS_fresC f1 Y"
			(mm1-proof
				(let* ((F% '(Lsyl Teqeq1 Lid)))
					(refine
						(list 'bi1d
							(list 'oreqd
								(list 'oreqd (list 'oreqd (list 'oreqd (list 'oreqd (list 'oreqd (list 'aneq1d (list '!! 'exeqd 'aux1 F%)) (list 'aneq1d (list 'exeqd F%))) (list 'aneq1d (list 'oreqd F% F%))) (list 'aneq1d (list 'oreqd F% F%))) (list '!! 'exeqd 'aux2 (list '!! 'exeqd 'aux3 (list 'aneq1d F%)))) (list '!! 'exeqd 'aux4 (list '!! 'exeqd 'aux5 (list 'aneq1d F%))))
								(list 'exeqd (list 'aneq1d F%))))))))
		(theorem F bkS_fresI ((X Y class) (f a k set)) #"X = ir_op f a k -> bkS_fresC f Y -> bk_resTy X Y"
			(mm1-proof
				(let*
					((kk '(Lsyl (bi2i mSetEq) anl)) (aa '(Lsyl (bi2i mSetEq) anrl))
						(ff% '(Lsyl (bi2i mSetEq) (Lsyl anl anrr))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5)
						(list 'exp
							(list '!! 'put 'f1
								(list 'exp (list '!! 'put 'a1 (list 'exp (list '!! 'put 'k1 (list 'exp (list 'iand (list 'mEqTrd '(Lsyl anl (Lsyl anr anrr)) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (list 'opsSym ff%) (list 'sylc 'ir_pairEq (list 'opsSym aa) (list 'opsSym kk))))) (sApp 'bkS_fresT (list 'opsSym ff%) '(Lsyl anr (Lsyl anr anrr)))))))))))))))
		(theorem F bkS_fhdEq ((A X Y class) (f set) (hA #"ir_isSet A") (hX #"ir_isSet X") (hY #"ir_isSet Y"))
			#"f = ir_pair A X -> f = ir_pair A Y -> X = Y"
			'(exp
				(Lsyl anr
					(Lsyl (ax_mp hY (ax_mp hA (ax_mp hX (ax_mp hA ir_pairInjC)))) (sylc ir_eqtr3 anl anr)))))
		(define (sOr n k h) (if (= n 1) h (if (= k n) (list 'orrd h) (list 'orld (sOr (- n 1) k h)))))
		(define (sImmWord w)
			(let*
				((h (lambda (k) (list 'Lsyl (sH 9 k) 'anl))) (tagS (if (= w 1) 'ir_czIsSet 'ir_catS1))
					(wS (if (= w 1) 'ir_czIsSet 'ir_catS2)))
				(let*
					((le (list 'sylc (list 'bkS_fhdEq tagS 'ir_setIsSet 'ir_setIsSet) (h 9) '(Lsyl anll anr)))
						(aeq '(Lsyl anlr anr)))
					(let*
						((wbl
								(list 'mpbid (list 'Lsyl 'bkS_sbelowCong (list 'Lsyl '(bi1i mSetEq) (list 'opsSym le))) '(Lsyl anr anr)))
							(b (lambda (p) (list 'Lsyl p 'anl))) (c5 (lambda (p) (list 'Lsyl p (sH 5 1))))
							(fhd1 (list 'bkS_fhd 'ir_czIsSet 'ir_catS1 wS 'ir_setIsSet (sNumNe 0 1)))
							(fhd3 (list 'bkS_fhd 'ir_czIsSet 'ir_catS3 wS 'ir_catPS (sNumNe 0 3))))
						(let*
							((opeq (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (c5 (h 9)) (list 'sylc 'ir_pairEq (c5 aeq) '(La1i mEqId))))))
							(let*
								((step (list '!! 'iald 'z (list '!! 'iald 'n (list '!! 'iald 't (sExps 5 (sApp (if (= w 1) 'bkS_srcConst1 'bkS_srcConst64) (sH 5 2) (sH 5 3) (c5 wbl) (list 'mEqTrd (sH 5 4) (list 'mEqTrd (c5 (h 5)) opeq)) (sH 5 5))))))) (yb (list 'iand (sApp 'bkS_fresI (b (h 5)) (sOr 7 (+ w 0) (list 'iand (list 'Lsyl '(!! iex l) (b (h 9))) 'anr))) (list 'iand (list 'iand (list '!! 'put 'y8 (list 'exp (list '!! 'put 'x8 (list 'exp (list 'iand '(iand (Lsyl (bi2i mSetEq) anrl) (Lsyl (bi2i mSetEq) anl)) (list 'mpbird (list 'Lsyl (if (= w 1) 'bkS_valW1 'bkS_valW64) '(mEqTrd (Lsyl (bi2i mSetEq) anrl) (Lsyl anr (Lsyl anr anr)))) (list 'mpbid '(Lsyl bkS_sbelowCong (Lsyl eqcom anl)) (list 'Lsyl (b wbl) '(Lsyl anr anr))))))))) (list '!! 'iald 'w9 (list '!! 'iald 'e9 (list 'exp (list 'sylc 'absurd (list 'Lsyl fhd3 '(Lsyl anr anl)) 'anr))))) (list 'mpbird (list 'Lsyl 'bkS_fwrCongX (list 'mEqTrd (list 'Lsyl 'wr_iteF (list '!! 'nexd 's9 (list 'Lsyl fhd1 'anr))) (list 'Lsyl 'wr_iteF (list '!! 'nexd 'w9 (list '!! 'nexd 'e9 (list 'Lsyl fhd3 'anr)))))) (b (h 8)))))))
								(sExps 9 (list 'Lmpd (sApp (if (= w 1) 'bkS_fokS1 'bkS_fokS64) (sH 9 9) (sH 9 7)) (sElim '(l1) (sApp 'bkS_fadvV (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) step (list 'Lmpd (list 'La1i (list 'ir_pairIsSet 'ir_czIsSet wS)) (list '!! 'eximd 'y0 (list 'exp yb)))))))))))))
		(theorem F bkS_fimm1 ((L D class) (c0 J M T g w s m f a k m2 set) (bound l g2 s2 set))
			#"bk_ok L D -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> bk_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f a k -> paLT (bk_en L J M T) bk_fs -> bkS_fokC L D J M T f a -> a64_wr m (bk_ca L (bk_en L J M T)) l m2 -> f = ir_fConst1 l -> E. g2 E. s2 bk_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (sImmWord 1)))
		(theorem F bkS_fimm64 ((L D class) (c0 J M T g w s m f a k m2 set) (bound l g2 s2 set))
			#"bk_ok L D -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> bk_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f a k -> paLT (bk_en L J M T) bk_fs -> bkS_fokC L D J M T f a -> a64_wr m (bk_ca L (bk_en L J M T)) l m2 -> f = ir_fConst64 l -> E. g2 E. s2 bk_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (sImmWord 2)))
		(define (sElimC vs1 vs2 h)
			(list 'Lcom12 (sEexs vs1 (list 'Lcom12 (list 'impd (list 'exp (sElim vs2 h)))))))
		(define (sImmPtr kind)
			(let*
				((h (lambda (k) (list 'Lsyl (sH 9 k) 'anll))) (hf '(Lsyl anl anlr)) (aeq '(Lsyl anr anlr))
					(R 'anr) (b (lambda (p) (list 'Lsyl p 'anl))) (c5 (lambda (p) (list 'Lsyl p (sH 5 1))))
					(tag (if (= kind 5) 'ir_catS8 'ir_catS10)))
				(let*
					((inj
							(list 'Lsyl 'ir_pairInj
								(list 'sylc (list 'bkS_fhdEq tag 'ir_catPS 'ir_catPS) (h 9) hf))))
					(let*
						((e1 (list 'opsSym (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'anl inj))))
							(e2 (list 'opsSym (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'anr inj))))
							(opeq
								(list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (c5 (h 9)) (list 'sylc 'ir_pairEq (c5 aeq) '(La1i mEqId))))))
						(let* ((parts (list 'Lsyl 'bkS_fblockParts (list 'Lsyl 'anr R))))
							(let*
								((blkv (list 'Lsyl '(!! iex b) (list 'mpbid (list 'Lsyl 'irt_elCong (list 'sylc 'ir_pairEq e1 (list 'sylc 'ir_pairEq e2 '(La1i mEqId)))) (list 'mpbid (list 'Lsyl 'irt_elCong (list 'sylc 'ir_pairEq (list 'Lsyl 'anl parts) (list 'sylc 'ir_pairEq (list 'Lsyl 'anrl parts) (list 'Lsyl 'anrr parts)))) (sApp 'bkS_fblockIn (list 'Lsyl 'anl (h 1)) (list 'Lsyl 'anl R)))))))
								(let* ((step (list '!! 'iald 'z (list '!! 'iald 'n (list '!! 'iald 't (sExps 5 (if (= kind 5) (sApp 'bkS_srcAddr (sH 5 2) (sH 5 3) (c5 blkv) (list 'mEqTrd (sH 5 4) (list 'mEqTrd (c5 (h 5)) opeq)) (sH 5 5)) (sApp 'bkS_srcTable (sH 5 2) (sH 5 3) (list 'mEqTrd (sH 5 4) (list 'mEqTrd (c5 (h 5)) opeq)) (sH 5 5)))))))) (isY (if (= kind 5) '(ir_pairIsSet ir_catS1 ir_setIsSet) '(ir_pairIsSet ir_catS3 (ir_pairIsSet ir_catS2 ir_setIsSet)))) (y8 '(mEqTrd (Lsyl (bi2i mSetEq) anrl) (Lsyl anr (Lsyl anr anr)))) (fhd13 `(bkS_fhd ir_catS1 ir_catS3 ir_setIsSet ir_catPS ,(sNumNe 1 3))) (fhd31 `(bkS_fhd ir_catS3 ir_catS1 (ir_pairIsSet ir_catS2 ir_setIsSet) ir_setIsSet ,(sNumNe 3 1)))) (let* ((res (sApp 'bkS_fresI (b (h 5)) (sOr 7 kind (list 'Lsyl (if (= kind 5) '(!! iex v) '(!! iex h)) (list 'Lsyl (if (= kind 5) '(!! iex q) '(!! iex e)) (list 'iand (b (h 9)) 'anr)))))) (ival (if (= kind 5) (list 'mpbird (list 'Lsyl '(ax_mp ir_setIsSet ir_valCode) y8) (list 'mpbird '(Lsyl bkS_sblkCong anl) (list 'Lsyl (b blkv) '(Lsyl anr anr)))) (list 'Lsyl '(ax_mp ir_setIsSet (ax_mp ir_catS2 ir_valTable)) y8))) (decl (if (= kind 5) (list '!! 'iald 'w9 (list '!! 'iald 'e9 (list 'exp (list 'sylc 'absurd (list 'Lsyl fhd13 '(Lsyl anr anl)) 'anr)))) (let* ((ee (list 'Lsyl 'anr (list 'Lsyl '(ax_mp ir_setIsSet (ax_mp ir_setIsSet (ax_mp ir_setIsSet (ax_mp ir_catS2 ir_pairInjC)))) (list 'sylc '(bkS_fhdEq ir_catS3 (ir_pairIsSet ir_catS2 ir_setIsSet) ir_catPS) '(Lsyl anr anl) 'anr)))) (bb (lambda (p) (list 'Lsyl p '(Lsyl anl anl))))) (list '!! 'iald 'w9 (list '!! 'iald 'e9 (list 'exp (list 'Lsyl '(!! iex r) (list 'iand (bb '(Lsyl anl anr)) (list 'iand (list 'mEqTrd (bb '(Lsyl anrl anr)) (bb e1)) (list 'mEqTrd (bb '(Lsyl anrr anr)) (list 'mEqTrd (bb e2) ee))))))))))) (enc (if (= kind 5) '(Lsyl wr_iteT (Lsyl (!! iex q) anr)) (list 'mEqTrd (list 'Lsyl 'wr_iteF (list '!! 'nexd 's9 (list 'Lsyl fhd31 'anr))) (list 'Lsyl 'wr_iteT (list 'Lmpd '(La1i ir_catS2) (list '!! 'eximd 'a8 (list 'exp (list 'Lsyl '(!! iex e) (list 'mEqTrd '(Lsyl anr anl) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq '(Lsyl ir_eqcom anr) '(La1i mEqId))))))))))))) (let* ((yb (list 'iand res (list 'iand (list 'iand (list '!! 'put 'y8 (list 'exp (list '!! 'put 'x8 (list 'exp (list 'iand '(iand (Lsyl (bi2i mSetEq) anrl) (Lsyl (bi2i mSetEq) anl)) ival))))) decl) (list 'mpbird (list 'Lsyl 'bkS_fwrCongX enc) (b (h 8))))))) (sExps 9 (list 'Lmpd (sApp (if (= kind 5) 'bkS_fokSAddr 'bkS_fokSTab) (sH 9 9) (sH 9 7)) (sElimC (if (= kind 5) '(v1 s1) '(h1 e1)) (if (= kind 5) '(j b) '(r)) (sApp 'bkS_fadvV (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) step (list 'Lmpd (list 'La1i isY) (list '!! 'eximd 'y0 (list 'exp yb))))))))))))))))
		(theorem F bkS_fimmA ((L D class) (c0 J M T g w s m f a k m2 set) (bound v q g2 s2 set))
			#"bk_ok L D -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> bk_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f a k -> paLT (bk_en L J M T) bk_fs -> bkS_fokC L D J M T f a -> a64_wr m (bk_ca L (bk_en L J M T)) (bk_cv L v) m2 -> f = ir_fAddr v q -> E. g2 E. s2 bk_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (sImmPtr 5)))
		(theorem F bkS_fimmT ((L D class) (c0 J M T g w s m f a k m2 set) (bound h e g2 s2 set))
			#"bk_ok L D -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> bk_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f a k -> paLT (bk_en L J M T) bk_fs -> bkS_fokC L D J M T f a -> a64_wr m (bk_ca L (bk_en L J M T)) (bk_ta L D (bk_tix D h)) m2 -> f = ir_fTable h e -> E. g2 E. s2 bk_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (sImmPtr 6)))
		# Binary operations: the source result is the one written
		(theorem F bkS_feqFun ((P wff) (x c set))
			#"(P /\ x = c1 \/ ~ P /\ x = cz) -> (P /\ c = c1 \/ ~ P /\ c = cz) -> x = c"
			'(exp
				(Lmpd anl
					(eord
						(exp
							(Lmpd (Lsyl anr anl)
								(eord (exp (mEqTrd (Lsyl anr anlr) (opsSym (Lsyl anr anr)))) (exp (sylc absurd (Lsyl anl anr) (Lsyl anl anlr))))))
						(exp
							(Lmpd (Lsyl anr anl)
								(eord (exp (sylc absurd (Lsyl anl anlr) (Lsyl anl anr))) (exp (mEqTrd (Lsyl anr anlr) (opsSym (Lsyl anr anr)))))))))))
		(define (sBin op)
			(let* ((S13 (lambda (k) (list 'Lsyl (sH 13 k) 'anl))))
				(let*
					((n5
							(list 'mEqTrd (S13 5)
								'(sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (opsSym anr) (La1i mEqId)))))))
					(let*
						((g13 (lambda (k) (list 'Lsyl (S13 k) (list 'Lsyl (sH 5 1) 'anl))))
							(hb (lambda (k) (list 'Lsyl (S13 k) 'anl)))
							(wS (if (>= op 2) 'ir_czIsSet 'ir_catS2)))
						(let*
							((teq (list 'mEqTrd (sH 5 4) (list 'mEqTrd (list 'Lsyl (S13 5) (sH 5 1)) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (list 'Lsyl (S13 11) (sH 5 1)) '(La1i mEqId))))))
								(ceq (list 'sylc (if (= op 0) '(ax_mp word_mod64Nat bkS_saddFun) (if (= op 1) 'bkS_ssubFun 'bkS_feqFun)) '(Lsyl anll anr) (g13 12)))
								(fhd1 (list 'bkS_fhd 'ir_czIsSet 'ir_catS1 wS 'ir_setIsSet (sNumNe 0 1)))
								(fhd3 (list 'bkS_fhd 'ir_czIsSet 'ir_catS3 wS 'ir_catPS (sNumNe 0 3)))
								(wc (if (= op 0) (list 'Lsyl 'anr (list 'Lsyl 'anl (hb 12))) (if (= op 1) (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anl (hb 12)))) (list 'Lmpd (hb 12) '(eord (exp (Lsyl bkS_sc1Below (Lsyl anr anr))) (exp (Lsyl bkS_sczBelow (Lsyl anr anr)))))))))
							(let*
								((step (list '!! 'iald 'z (list '!! 'iald 'n (list '!! 'iald 't (sExps 5 (list 'Lmpd (sApp (if (= op 0) 'bkS_srcAdd (if (= op 1) 'bkS_srcSub (if (= op 2) 'bkS_srcEq 'bkU_srcLt))) (sH 5 2) (sH 5 3) (list 'Lsyl (S13 7) (sH 5 1)) (list 'Lsyl (S13 8) (sH 5 1)) (list 'Lsyl (S13 9) (sH 5 1)) (list 'Lsyl (S13 10) (sH 5 1)) teq (sH 5 5)) (list 'Lcom12 (list '!! 'eex 'c9 (list 'Lcom12 (list '!! 'eximd 'g2 (list '!! 'eximd 's2 (list 'exp (list 'iand (list 'iand (list 'mpbid (list 'Lsyl 'opCongA (list 'Lsyl '(bi1i mSetEq) ceq)) '(Lsyl anlr anr)) '(Lsyl anrl anr)) '(Lsyl anrr anr)))))))))))))) (yb (list 'iand (sApp 'bkS_fresI (list 'Lsyl n5 'anl) (if (>= op 2) (sOr 7 3 (list 'iand (list (if (= op 2) 'orld 'orrd) (list 'Lsyl (S13 11) 'anl)) 'anr)) (sOr 7 4 (list 'iand (list (if (= op 0) 'orld 'orrd) (list 'Lsyl (S13 11) 'anl)) 'anr)))) (list 'iand (list 'iand (list '!! 'put 'y8 (list 'exp (list '!! 'put 'x8 (list 'exp (list 'iand '(iand (Lsyl (bi2i mSetEq) anrl) (Lsyl (bi2i mSetEq) anl)) (list 'mpbird (list 'Lsyl (if (>= op 2) 'bkS_valW1 'bkS_valW64) '(mEqTrd (Lsyl (bi2i mSetEq) anrl) (Lsyl anr (Lsyl anr anr)))) (list 'mpbid '(Lsyl bkS_sbelowCong (Lsyl eqcom anl)) (list 'Lsyl wc '(Lsyl anr anr))))))))) (list '!! 'iald 'w9 (list '!! 'iald 'e9 (list 'exp (list 'sylc 'absurd (list 'Lsyl fhd3 '(Lsyl anr anl)) 'anr))))) (list 'mpbird (list 'Lsyl 'bkS_fwrCongX (list 'mEqTrd (list 'Lsyl 'wr_iteF (list '!! 'nexd 's9 (list 'Lsyl fhd1 'anr))) (list 'Lsyl 'wr_iteF (list '!! 'nexd 'w9 (list '!! 'nexd 'e9 (list 'Lsyl fhd3 'anr)))))) (hb 13))))))
								(sExps 13 (list 'Lmpd '(La1i ir_catL2S) (sElim '(a9) (sApp 'bkS_fadvV (S13 1) (S13 2) (S13 3) (S13 4) n5 (S13 6) step (list 'Lmpd (list 'La1i (list 'ir_pairIsSet 'ir_czIsSet wS)) (list '!! 'eximd 'y0 (list 'exp yb)))))))))))))
		(theorem F bkS_fbinA ((L D class) (c0 J M T g w s m f x y k va vb m2 set) (bound c g2 s2 set))
			#"bk_ok L D -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> bk_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f (ir_l2 x y) k -> paLT (bk_en L J M T) bk_fs -> ir_look g x va -> ir_look g y vb -> word_below word_mod64 va -> word_below word_mod64 vb -> f = ir_fAdd64 -> word_addAt word_mod64 va vb c -> a64_wr m (bk_ca L (bk_en L J M T)) c m2 -> E. g2 E. s2 bk_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (sBin 0)))
		(theorem F bkS_fbinS ((L D class) (c0 J M T g w s m f x y k va vb m2 set) (bound c g2 s2 set))
			#"bk_ok L D -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> bk_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f (ir_l2 x y) k -> paLT (bk_en L J M T) bk_fs -> ir_look g x va -> ir_look g y vb -> word_below word_mod64 va -> word_below word_mod64 vb -> f = ir_fSub64 -> word_subAt word_mod64 va vb c -> a64_wr m (bk_ca L (bk_en L J M T)) c m2 -> E. g2 E. s2 bk_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (sBin 1)))
		(theorem F bkS_fbinE ((L D class) (c0 J M T g w s m f x y k va vb m2 set) (bound c g2 s2 set))
			#"bk_ok L D -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> bk_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f (ir_l2 x y) k -> paLT (bk_en L J M T) bk_fs -> ir_look g x va -> ir_look g y vb -> word_below word_mod64 va -> word_below word_mod64 vb -> f = ir_fEq64 -> (va = vb /\ c = c1 \/ ~ va = vb /\ c = cz) -> a64_wr m (bk_ca L (bk_en L J M T)) c m2 -> E. g2 E. s2 bk_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (sBin 2)))
		(theorem F bkU_fbinLt ((L D class) (c0 J M T g w s m f x y k va vb m2 set) (bound c g2 s2 set))
			#"bk_ok L D -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> bk_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f (ir_l2 x y) k -> paLT (bk_en L J M T) bk_fs -> ir_look g x va -> ir_look g y vb -> word_below word_mod64 va -> word_below word_mod64 vb -> f = ir_fLtU64 -> (paLT va vb /\ c = c1 \/ ~ paLT va vb /\ c = cz) -> a64_wr m (bk_ca L (bk_en L J M T)) c m2 -> E. g2 E. s2 bk_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (sBin 3)))
		# Word arguments of a binary operation, and the written value is the source result
		(theorem F bkS_fvalW64 ((L D class) (v set))
			#"bk_val L D (ir_tWord ir_w64) v -> word_below word_mod64 v"
			(with-dummies (aux1 aux2 aux3)
				(list 'Lmpd 'anl
					(sElim '(y9 x9)
						(list 'mpbid '(Lsyl bkS_sbelowCong (Lsyl (bi1i mSetEq) (Lsyl anlr anr)))
							'(mpbid (Lsyl bkS_valW64 (Lsyl anll anr)) (Lsyl anr anr)))))))
		(theorem F bkS_fargCong ((L J M T X X2 Y class))
			#"X = X2 -> (bk_arg L J M T X Y <-> bk_arg L J M T X2 Y)"
			'(!! exeqd aux1 @ aneq1d @ Lsyl Teqeq1 Lid))
		(theorem F bkS_fwordArg ((L D class) (c0 set) (J M T class) (g w s m x va set))
			#"bk_here L D c0 J M T g w s m -> bk_arg L J M T x (ir_tWord ir_w64) -> ir_look g x va -> word_below word_mod64 va"
			(sExps 3
				(list 'Lmpd (sApp 'bk_hereArg (sH 3 1) (sH 3 2))
					(sElim '(v9)
						(list 'mpbid
							(list 'Lsyl 'bkS_sbelowCong (list 'Lsyl 'eqcom (list 'sylc 'ir_lookFun (list 'Lsyl (sH 3 3) 'anl) '(Lsyl anl anr))))
							'(Lsyl bkS_fvalW64 (Lsyl anrl anr)))))))
		(theorem F bkS_fbinArgs ((L D class) (c0 set) (J M T class) (g w s m f a x y va vb set))
			#"bk_here L D c0 J M T g w s m -> a = ir_l2 x y -> bkS_fk3 L J M T f a -> ir_look g x va -> ir_look g y vb -> word_below word_mod64 va /\ word_below word_mod64 vb"
			(mm1-proof
				(let*
					((xy
							(list 'Lsyl 'ir_catL2E
								(list 'mEqTrd '(opsSym (Lsyl anl anr)) (list 'Lsyl (sH 5 2) 'anl)))))
					(refine
						(sExps 5
							(list 'Lmpd (list 'Lsyl 'anr (sH 5 3))
								(sElim '(x1 y1) (list 'iand (sApp 'bkS_fwordArg (list 'Lsyl (sH 5 1) 'anl) (list 'mpbid (list 'Lsyl 'bkS_fargCong (list 'Lsyl 'anl xy)) '(Lsyl anrl anr)) (list 'Lsyl (sH 5 4) 'anl)) (sApp 'bkS_fwordArg (list 'Lsyl (sH 5 1) 'anl) (list 'mpbid (list 'Lsyl 'bkS_fargCong (list 'Lsyl 'anr xy)) '(Lsyl anrr anr)) (list 'Lsyl (sH 5 5) 'anl))))))))))
		(theorem F bkS_fRadd ((R class) (va vb c set))
			#"R = a64_wrap (pAdd va vb) -> word_addAt word_mod64 va vb c -> R = c"
			'(exp
				(mEqTrd anl
					(Lsyl bkM_wrapEq
						(iand (Lsyl indNatCv (Lsyl anl (Lsyl anr (Lsyl anl anr)))) (Lsyl anr anr))))))
		(theorem F bkS_fRsub ((R class) (va vb c set))
			#"x_word R -> a64_wrap (pAdd vb R) = va -> word_subAt word_mod64 va vb c -> R = c"
			(mm1-proof
				(let*
					((h (lambda (k) (list 'Lsyl (sH 3 k) 'anl))) (hh (lambda (k) (list 'Lsyl (sH 3 k) 'anll))))
					(let*
						((nT
								(list 'sylc 'pAddNat (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl (h 3)))))) '(Lsyl indNatCv anrl)))
							(rR2 '(Lsyl anrr anl)))
						(let*
							((wq '(Lsyl bkM_wrapEq (iand (Lsyl indNatCv anrl) anrr)))
								(wR (list 'mEqTrd (list 'Lsyl 'bkM_wrapCong (list 'Taddeq2d rR2)) (hh 2))))
							(let*
								((sub (list 'iand (list 'iand (list 'iand (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl (hh 3)))) (list 'iand '(Lsyl anrl anl) (list 'mpbird (list 'Lsyl 'word_ltCongL rR2) (list 'Lsyl 'anr (hh 1))))) (list 'Lsyl 'anr (list 'Lsyl 'anl (hh 3)))) (list 'mpbid (list 'Lsyl 'word_remCongR (list 'mEqTrd (list 'opsSym wq) wR)) 'anrr))))
								(refine (sExps 3 (list 'Lmpd (list 'Lsyl 'anl (sH 3 1)) (sElim '(r) (list 'Lmpd (list 'Lsyl '(ax_mp word_m64Positive (ax_mp word_mod64Nat word_remTotal)) nT) (sElim '(q) (list 'mEqTrd (list 'opsSym rR2) (sApp 'bkS_ssubFun sub (hh 3)))))))))))))))
		(theorem F bkS_fReq ((R class) (P wff) (c set))
			#"(P /\ R = u1 \/ ~ P /\ R = mz) -> (P /\ c = c1 \/ ~ P /\ c = cz) -> R = c"
			'(exp
				(Lmpd anl
					(eord
						(exp
							(Lmpd (Lsyl anr anl) (eord (exp (mEqTrd (Lsyl anr anlr) (mEqTrd (La1i Tb10) (mEqTrd (La1i mEqId) (opsSym (Lsyl anr anr)))))) (exp (sylc absurd (Lsyl anl anr) (Lsyl anl anlr))))))
						(exp
							(Lmpd (Lsyl anr anl) (eord (exp (sylc absurd (Lsyl anl anlr) (Lsyl anl anr))) (exp (mEqTrd (Lsyl anr anlr) (mEqTrd (La1i bkS_LmzCz) (opsSym (Lsyl anr anr))))))))))))
		# Straight-line nodes: the result stored in frame cell `en` gives the position at the next node
		(theorem F pub bk_advImm
			((L D class) (c0 J M T g w s m f a k set) (V class) (m2 set) (bound g2 s2 set))
			#"bk_ok L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> bk_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f a k -> bk_immV L D f V -> a64_wr m (bk_ca L (bk_en L J M T)) V m2 -> E. g2 E. s2 bk_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(mm1-proof
				(let*
					((b (lambda (k) (list 'Lsyl (sH 8 k) 'anl))) (c (lambda (k) (list 'Lsyl (sH 8 k) 'anll))))
					(let*
						((ok
								(mm1-efn (lambda (h) (mm1-lazy (tac-bind (tac-bind (tac-bind (mm1-call h 1) (lambda (%v3) (tac-return (list 'Lsyl 'anl %v3)))) (lambda (%v4) (tac-bind (mm1-call h 2) (lambda (%v5) (tac-bind (mm1-call h 3) (lambda (%v6) (tac-bind (mm1-call h 4) (lambda (%v7) (tac-bind (mm1-call h 6) (lambda (%v8) (tac-return (sApp 'bkS_fopOk %v4 %v5 %v6 %v7 %v8)))))))))))) (lambda (op) (tac-bind (mm1-call h 6) (lambda (%v9) (tac-return (sApp 'bkS_fokE op %v9)))))))))))
						(let*
							((use (mm1-efn (lambda (th h wr hf) (mm1-lazy (tac-bind (mm1-call h 1) (lambda (%v12) (tac-bind (mm1-call h 3) (lambda (%v13) (tac-bind (mm1-call h 4) (lambda (%v14) (tac-bind (mm1-call h 5) (lambda (%v15) (tac-bind (mm1-call h 6) (lambda (%v16) (tac-bind (tac-bind (mm1-call ok h) (lambda (%v10) (tac-return (list 'Lsyl 'anl %v10)))) (lambda (%v17) (tac-bind (tac-bind (mm1-call ok h) (lambda (%v11) (tac-return (list 'Lsyl 'anr %v11)))) (lambda (%v18) (tac-return (sApp th %v12 %v13 %v14 %v15 %v16 %v17 %v18 wr hf))))))))))))))))))))
								(wr (mm1-efn (lambda (h veq) (mm1-lazy (tac-bind (mm1-call h 8) (lambda (%v19) (tac-return (list 'mpbid (list 'Lsyl 'bkS_fwrCongX veq) %v19)))))))))
							(tac-bind
								(tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call wr c '(Lsyl anr anlr)) (lambda (%v20) (mm1-call use 'bkS_fimm1 c %v20 'anr))) (lambda (%v21) (tac-return (list 'exp %v21)))) (lambda (%v24) (tac-bind (tac-bind (tac-bind (mm1-call wr c '(Lsyl anr anlr)) (lambda (%v22) (mm1-call use 'bkS_fimm64 c %v22 'anr))) (lambda (%v23) (tac-return (list 'exp %v23)))) (lambda (%v25) (tac-return (list 'eord %v24 %v25)))))) (lambda (%v26) (tac-return (list 'Lmpd '(Lsyl anl anr) %v26)))) (lambda (%v27) (tac-return (sElim '(l5) %v27)))) (lambda (%v30) (tac-bind (tac-bind (tac-bind (mm1-call wr b '(Lsyl anr anr)) (lambda (%v28) (mm1-call use 'bkS_fimmA b %v28 '(Lsyl anl anr)))) (lambda (%v29) (tac-return (sElim '(v5 s5) %v29)))) (lambda (%v31) (tac-return (list 'eord %v30 %v31)))))) (lambda (%v34) (tac-bind (tac-bind (tac-bind (mm1-call wr b '(Lsyl anr anr)) (lambda (%v32) (mm1-call use 'bkS_fimmT b %v32 '(Lsyl anl anr)))) (lambda (%v33) (tac-return (sElim '(h5 e5) %v33)))) (lambda (%v35) (tac-return (list 'eord %v34 %v35)))))) (lambda (%v36) (tac-return (list 'Lmpd (sH 8 7) %v36)))) (lambda (%v37) (tac-return (sExps 8 %v37))))
								(lambda (%v38) (refine %v38))))))))
		(theorem F pub bk_advBin
			((L D class) (c0 J M T g w s m f x y k va vb set) (R class) (m2 set) (bound g2 s2 set))
			#"bk_ok L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> bk_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f (ir_l2 x y) k -> ir_look g x va -> ir_look g y vb -> (f = ir_fAdd64 /\ R = a64_wrap (pAdd va vb) \/ f = ir_fSub64 /\ (x_word R /\ a64_wrap (pAdd vb R) = va) \/ f = ir_fEq64 /\ (va = vb /\ R = u1 \/ ~ va = vb /\ R = mz) \/ f = ir_fLtU64 /\ bk_ltResult va vb R) -> a64_wr m (bk_ca L (bk_en L J M T)) R m2 -> E. g2 E. s2 bk_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(mm1-proof
				(let* ((H (lambda (k) (list 'Lsyl (sH 10 k) 'anl))))
					(let*
						((nd
								(list 'mEqTrd (H 6) '(sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (opsSym anr) (La1i mEqId)))))))
						(let*
							((E (sApp 'bkS_fokE (sApp 'bkS_fopOk (list 'Lsyl 'anl (H 1)) (H 2) (H 3) (H 4) nd) nd)))
							(let*
								((br (lambda (fok shc kind rc) (let* ((C (lambda (p) (list 'Lsyl p 'anl))) (B2 (lambda (k) (list 'Lsyl (sH 10 k) '(Lsyl anl (Lsyl anl anl)))))) (let* ((args (sApp 'bkS_fbinArgs (C (H 5)) '(Lsyl anr anl) (sApp fok '(Lsyl anl anr) (C (list 'Lsyl 'anr E))) (C (H 7)) (C (H 8))))) (list 'exp (list 'Lmpd shc (sElim '(c) (sApp kind (B2 1) (B2 3) (B2 4) (B2 5) (B2 6) (list 'Lsyl 'anl (list 'Lsyl E '(Lsyl anl anl))) (B2 7) (B2 8) (list 'Lsyl 'anl (list 'Lsyl args 'anl)) (list 'Lsyl 'anr (list 'Lsyl args 'anl)) '(Lsyl anl (Lsyl anr anl)) 'anr (list 'mpbid (list 'Lsyl 'bkS_fwrCongX rc) (B2 10)))))))))))
								(let* ((args0 (lambda (fok) (sApp 'bkS_fbinArgs (list 'Lsyl (H 5) 'anl) '(Lsyl anr anl) (sApp fok '(Lsyl anl anr) (list 'Lsyl (list 'Lsyl 'anr E) 'anl)) (list 'Lsyl (H 7) 'anl) (list 'Lsyl (H 8) 'anl))))) (refine (sExps 10 (list 'Lmpd '(La1i ir_catL2S) (sElim '(a9) (list 'Lmpd (H 9) (list 'eord (list 'eord (list 'eord (br 'bkS_fokSAdd (list 'Lsyl 'bkS_shcAdd (args0 'bkS_fokSAdd)) 'bkS_fbinA (sApp 'bkS_fRadd '(Lsyl anr (Lsyl anr anl)) 'anr)) (br 'bkS_fokSSub (list 'Lsyl 'bkS_shcSub (args0 'bkS_fokSSub)) 'bkS_fbinS (sApp 'bkS_fRsub '(Lsyl anl (Lsyl anr (Lsyl anr anl))) '(Lsyl anr (Lsyl anr (Lsyl anr anl))) 'anr))) (br 'bkS_fokSEq 'bkS_shcEq 'bkS_fbinE (sApp 'bkS_fReq '(Lsyl anr (Lsyl anr anl)) 'anr))) (br 'bkU_fokSLt 'bkS_shcEq 'bkU_fbinLt (sApp 'bkS_fReq '(Lsyl anr (Lsyl anr anl)) 'anr)))))))))))))))
		# Tables: declared element types are value types; a handle value is a declared handle; values of value types
		(theorem F bkS_fdataTab ((L D class) (bound r set))
			#"bk_src L D -> word_below (bk_nt D) r -> bk_valTy (bk_te D r)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
				'(exp @ Lsyl anll @ Lmpd anr @ Lsyl eal @ Lsyl anr @ Lsyl anr @ Lsyl anr @ Lsyl anr @ Lsyl anl
					@ Lsyl anrr anl)))
		(theorem F bkS_fvalTab ((L D class) (e v set) (bound r set))
			#"bk_val L D (ir_tTable ir_w64 e) v -> E. r (word_below (bk_nt D) r /\ (bk_th D r = v /\ bk_te D r = e))"
			(with-dummies (aux1 aux2)
				(list 'Lmpd '(La1i ir_catS2)
					(sElim '(a9)
						'(!! opsUse e9 (La1i (! bkS_Lcp e e9))
							(Lmpd
								(Lmpd (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (opsSym (Lsyl anr anl)) (opsSym (Lsyl (bi2i mSetEq) anr)))) (Lsyl eal (Lsyl eal (Lsyl anr (Lsyl anl anl)))))
								(!! eximd r (exp (iand (Lsyl anl anr) (iand (Lsyl anrl anr) (mEqTrd (Lsyl anrr anr) (Lsyl (bi2i mSetEq) (Lsyl anr anl)))))))))))))
		(theorem F bkS_fvalVT ((L D class) (y x set))
			#"bk_valTy y -> ir_val word_V (bk_prog L) y x -> bk_val L D y x"
			(mm1-proof
				(let*
					((no (lambda (fhd) (list 'exp (list 'sylc 'absurd (list 'Lsyl fhd 'anr) '(Lsyl anr anl))))))
					(with-dummies (aux1)
						(list 'exp
							(list 'iand
								'(!! put y8 (exp (!! put x8 (exp (iand (iand (Lsyl (bi2i mSetEq) anrl) (Lsyl (bi2i mSetEq) anl)) (mpbird (sylc ir_valCong anrl anl) (Lsyl anr (Lsyl anr anr))))))))
								(list '!! 'iald 'w9 (list '!! 'iald 'e9 (list 'exp (list 'Lmpd '(Lsyl anl anl) (list 'eord (list 'eord (no (list 'bkS_fhd 'ir_czIsSet 'ir_catS3 'ir_czIsSet 'ir_catPS (sNumNe 0 3))) (no (list 'bkS_fhd 'ir_czIsSet 'ir_catS3 'ir_catS2 'ir_catPS (sNumNe 0 3)))) (sElim '(s9) (list 'sylc 'absurd (list 'Lsyl (list 'bkS_fhd 'ir_catS1 'ir_catS3 'ir_setIsSet 'ir_catPS (sNumNe 1 3)) 'anr) '(Lsyl anr anl))))))))))))))
		# The cell `u` read by a `get` of a declared table is a value of its element type
		(theorem F bkS_fgetVal ((L D class) (w m e vt vi u set) (bound r set))
			#"bk_src L D -> bk_world L D w m -> word_below (bk_nt D) r -> bk_th D r = vt -> bk_te D r = e -> paLT vi (bk_ncell D) -> table_cell w vt vi u -> bk_val L D e u /\ ir_val word_V (bk_prog L) e u"
			(mm1-proof
				(let* ((G '(Lsyl anl anl)) (I '(Lsyl anr anl)))
					(let* ((H (lambda (k) (list 'Lsyl (sH 7 k) G))))
						(let*
							((h1vt (list 'mEqTrd '(Lsyl anll anr) (H 4)))
								(y1e (list 'mEqTrd '(Lsyl anl (Lsyl anrl anr)) (H 5))))
							(let*
								((cellvt (list 'mpbid (list 'sylc 'bkS_wCellCong (list 'Lsyl '(bi1i mSetEq) h1vt) I) '(Lsyl anlr anr))))
								(let* ((ux (list 'sylc 'bkS_cellFun cellvt (H 7)))) (let* ((ival (list 'mpbid (list 'sylc 'ir_valCong (list 'Lsyl '(bi1i mSetEq) y1e) (list 'Lsyl 'eqcom ux)) '(Lsyl anr (Lsyl anrl anr)))) (vty (list 'mpbid (list 'Lsyl 'bkS_fvalTyCong (H 5)) (sApp 'bkS_fdataTab (H 1) (H 3))))) (let* ((H2 (lambda (k) (list 'Lsyl (sH 7 k) 'anl)))) (let* ((pi9 (list 'mpbird '(Lsyl word_ltCongL (Lsyl (bi2i mSetEq) anr)) (H2 6)))) (let* ((wbI (list 'iand (sApp 'bkS_fltFin pi9 '(La1i pTheNat)) pi9))) (let* ((W (list 'Lmpd wbI (list 'Lmpd (H2 3) (list 'Lsyl 'eal (list 'Lsyl 'eal (H2 2))))))) (with-dummies (aux1 aux2 aux3) (sExps 7 (list 'Lmpd (list 'La1i '(! bkS_Lcp vi i9)) (sElim '(i9) (list 'Lmpd W (sElim '(x1 h1 y1) (list 'iand (sApp 'bkS_fvalVT vty ival) ival)))))))))))))))))))
		# The table argument of a `get` is a declared handle
		(theorem F bkS_fgetH ((L D class) (c0 set) (J M T class) (g w s m x e vt set) (bound r set))
			#"bk_here L D c0 J M T g w s m -> bk_arg L J M T x (ir_tTable ir_w64 e) -> ir_look g x vt -> E. r (word_below (bk_nt D) r /\ (bk_th D r = vt /\ bk_te D r = e))"
			(mm1-proof
				(let*
					((vv
							(list 'Lsyl '(bi2i mSetEq)
								(list 'Lsyl 'eqcom (list 'Lsyl (list 'sylc 'ir_lookFun (list 'Lsyl (sH 3 3) 'anl) '(Lsyl anl anr)) 'anl)))))
					(refine
						(sExps 3
							(list 'Lmpd (sApp 'bk_hereArg (sH 3 1) (sH 3 2))
								(sElim '(v9) (list 'Lmpd '(Lsyl bkS_fvalTab (Lsyl anrl anr)) (list '!! 'eximd 'r (list 'exp (list 'iand '(Lsyl anl anr) (list 'iand (list 'mEqTrd '(Lsyl anrl anr) vv) '(Lsyl anrr anr)))))))))))))
		# `bk_advGet` with the element type and the cell bound
		(theorem F bkS_fgetB ((L D class) (c0 J M T g w s m x y k vt vi m2 set) (bound e u g2 s2 set))
			#"bk_ok L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> bk_here L D c0 J M T g w s m -> bk_node L J M T = ir_op (ir_fGet e) (ir_l2 x y) k -> ir_look g x vt -> ir_look g y vi -> paLT vi (bk_ncell D) -> table_cell w vt vi u -> a64_wr m (bk_ca L (bk_en L J M T)) (bk_enc L D e u) m2 -> E. g2 E. s2 bk_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(mm1-proof
				(let*
					((H (lambda (k) (list 'Lsyl (sH 11 k) 'anll))) (A '(Lsyl anr anl)) (F% 'anr)
						(up3 (lambda (p) (list 'Lsyl p 'anll))) (up4 (lambda (p) (list 'Lsyl p 'anl))))
					(let*
						((nd
								(list 'mEqTrd (H 6) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (list 'opsSym F%) (list 'sylc 'ir_pairEq (list 'opsSym A) '(La1i mEqId)))))))
						(let* ((OP (sApp 'bkS_fopOk (list 'Lsyl 'anl (H 1)) (H 2) (H 3) (H 4) nd)))
							(let* ((E (sApp 'bkS_fokE OP nd)))
								(let* ((K6 (sApp 'bkS_fokSGet F% (list 'Lsyl 'anr E))) (ee1 (list 'sylc '(bkS_fhdEq ir_catS7 ir_setIsSet ir_setIsSet) (up3 F%) '(Lsyl anr anl))) (xy (list 'Lsyl 'ir_catL2E (list 'mEqTrd '(opsSym (Lsyl anl anr)) (up3 A)))) (here (up3 (H 5)))) (let* ((argX (list 'mpbid (list 'Lsyl 'bkS_fargCong (list 'Lsyl 'anl xy)) '(Lsyl anrl anr))) (argY (list 'mpbid (list 'Lsyl 'bkS_fargCong (list 'Lsyl 'anr xy)) '(Lsyl anrr anr)))) (let* ((wWvi (list 'Lsyl '(bi2i word_W64) (sApp 'bkS_fwordArg here argY (up3 (H 8))))) (HND (sApp 'bkS_fgetH here argX (up3 (H 7)))) (H4 (lambda (k) (up4 (up3 (H k))))) (here4 (up4 here))) (let* ((VAL (sApp 'bkS_fgetVal (list 'Lsyl 'anl (H4 1)) (list 'Lsyl 'anrr here4) '(Lsyl anl anr) '(Lsyl anrl anr) (list 'mEqTrd '(Lsyl anrr anr) (list 'opsSym (up4 ee1))) (H4 9) (H4 10))) (nd4 (up4 (up3 nd)))) (let* ((c (lambda (p) (list 'Lsyl p (sH 5 1))))) (let* ((STEP (list '!! 'iald 'z (list '!! 'iald 'n (list '!! 'iald 't (sExps 5 (sApp 'bkS_srcGet (sH 5 2) (sH 5 3) (c (H4 7)) (c (H4 8)) (c (up4 wWvi)) (c (H4 10)) (c (list 'Lsyl 'anr VAL)) (list 'mEqTrd (sH 5 4) (c (H4 6))) (sH 5 5))))))) (RES (let* ((e8 '(opsSym (Lsyl (bi2i mSetEq) anl)))) (sApp 'bkS_fresI nd4 (sOr 7 7 (list '!! 'put 'e8 (list 'exp (list 'iand (list 'mEqTrd (list 'Lsyl (up4 (up3 F%)) 'anr) (list 'sylc 'ir_pairEq '(La1i mEqId) e8)) e8)))))))) (let* ((Y8 (list 'Lsyl '(!! iex e) (list 'iand RES (list 'iand (list 'Lsyl 'anl VAL) (H4 11)))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (sExps 11 (list 'Lmpd '(La1i ir_catL2S) (sElim '(a9) (list 'Lmpd '(La1i (ir_pairIsSet ir_catS7 ir_setIsSet)) (sElim '(f9) (list 'Lmpd K6 (sElimC '(e1) '(x1 y1) (list 'Lmpd HND (sElim '(r) (sApp 'bkS_fadvV (H4 1) (H4 3) (H4 4) here4 nd4 (list 'Lsyl 'anl (up4 (up3 E))) STEP Y8))))))))))))))))))))))))
		(theorem F pub bk_advGet ((L D class) (c0 J M T g w s m e x y k vt vi u m2 set) (bound g2 s2 set))
			#"bk_ok L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> bk_here L D c0 J M T g w s m -> bk_node L J M T = ir_op (ir_fGet e) (ir_l2 x y) k -> ir_look g x vt -> ir_look g y vi -> paLT vi (bk_ncell D) -> table_cell w vt vi u -> a64_wr m (bk_ca L (bk_en L J M T)) (bk_enc L D e u) m2 -> E. g2 E. s2 bk_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(mm1-proof
				(let*
					((H (lambda (k) (list 'Lsyl (sH 11 k) 'anll))) (EE '(Lsyl (bi2i mSetEq) (Lsyl anr anl)))
						(UU '(Lsyl (bi2i mSetEq) anr)))
					(let*
						((nd
								(list 'mEqTrd (H 6) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'opsSym EE)) '(La1i mEqId)))))
							(cell (list 'mpbird '(Lsyl bkS_bcellX anr) (H 10)))
							(wr
								(list 'mpbird (list 'Lsyl 'bkS_fwrCongX (list 'mEqTrd (list 'Lsyl 'bkS_fencCong EE) (list 'Lsyl 'bkS_fencCongX UU))) (H 11))))
						(refine
							(sExps 11
								(list 'Lmpd '(La1i (! bkS_Lcp e e9)) (sElim '(e9) (list 'Lmpd '(La1i (! bkS_Lcp u u9)) (sElim '(u9) (sApp 'bkS_fgetB (H 1) (H 2) (H 3) (H 4) (H 5) nd (H 7) (H 8) (H 9) cell wr)))))))))))
		# A spine branch on the bit `c`
		(define (sBr which below kEq en tyi)
			(let* ((h (lambda (k) (sH 8 k))) (g5 (lambda (p) (list 'Lsyl p (sH 5 1)))))
				(let*
					((nM (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (h 3))))
						(hereE (list 'mpbid (list 'Lsyl 'bkS_fhereCongT (h 4)) (h 5)))
						(nd0 (list 'mpbid (list 'Lsyl 'Teqeq1 (list 'Lsyl 'bkS_fnodeCongT (h 4))) (h 6))))
					(let*
						((notOp (list 'Lsyl 'bkS_notOpBr nd0))
							(step
								(list '!! 'iald 'z (list '!! 'iald 'n (list '!! 'iald 't (sExps 5 (list 'Lmpd (g5 (h 8)) (list 'Lsyl which (sApp 'bkS_srcBr (sH 5 2) (sH 5 3) (g5 (h 7)) (list 'Lsyl below (g5 (h 8))) (list 'mEqTrd (sH 5 4) (g5 nd0)) (sH 5 5))))))))))
						(let*
							((src2 (sApp 'bkS_fnext (list 'Lsyl 'anl hereE) step (kEq nM nd0)))
								(fr (sApp 'bkS_frameKeep (en nM notOp) (list '!! 'iald 'N7 (list '!! 'iald 'Y7 (tyi nM notOp))) (list 'Lsyl 'anrl hereE))))
							(sExps 8
								(list 'Lmpd src2 (list '!! 'eximd 's2 (list 'exp (list 'iand 'anr (list 'iand (list 'Lsyl fr 'anl) (list 'Lsyl 'anrr (list 'Lsyl hereE 'anl)))))))))))))
		(define (sBr%m which below kEq en tyi)
			(mm1-lazy
				(let* ((h (lambda (k) (sH 8 k))) (g5 (lambda (p) (list 'Lsyl p (sH 5 1)))))
					(let*
						((nM (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (h 3))))
							(hereE (list 'mpbid (list 'Lsyl 'bkS_fhereCongT (h 4)) (h 5)))
							(nd0 (list 'mpbid (list 'Lsyl 'Teqeq1 (list 'Lsyl 'bkS_fnodeCongT (h 4))) (h 6))))
						(let*
							((notOp (list 'Lsyl 'bkS_notOpBr nd0))
								(step (list '!! 'iald 'z (list '!! 'iald 'n (list '!! 'iald 't (sExps 5 (list 'Lmpd (g5 (h 8)) (list 'Lsyl which (sApp 'bkS_srcBr (sH 5 2) (sH 5 3) (g5 (h 7)) (list 'Lsyl below (g5 (h 8))) (list 'mEqTrd (sH 5 4) (g5 nd0)) (sH 5 5))))))))))
							(tac-bind
								(tac-bind (mm1-call kEq nM nd0) (lambda (%v39) (tac-return (sApp 'bkS_fnext (list 'Lsyl 'anl hereE) step %v39))))
								(lambda (src2) (tac-bind (tac-bind (mm1-call en nM notOp) (lambda (%v42) (tac-bind (tac-bind (tac-bind (mm1-call tyi nM notOp) (lambda (%v40) (tac-return (list '!! 'iald 'Y7 %v40)))) (lambda (%v41) (tac-return (list '!! 'iald 'N7 %v41)))) (lambda (%v43) (tac-return (sApp 'bkS_frameKeep %v42 %v43 (list 'Lsyl 'anrl hereE))))))) (lambda (fr) (tac-return (sExps 8 (list 'Lmpd src2 (list '!! 'eximd 's2 (list 'exp (list 'iand 'anr (list 'iand (list 'Lsyl fr 'anl) (list 'Lsyl 'anrr (list 'Lsyl hereE 'anl))))))))))))))))))
		(theorem F pub bk_brThen ((L D class) (c0 J M T g w s m x b d c set) (bound s2 set))
			#"bk_ok L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> T = mz -> bk_here L D c0 J M T g w s m -> bk_node L J M T = ir_br x b d -> ir_look g x c -> c = c1 -> E. s2 bk_here L D c0 J M u1 g w s2 m"
			(with-dummies (aux1 aux2)
				(sBr 'anl 'bkS_sc1Below (lambda (nM nd0) (sApp 'bkS_nodeThen nM nd0))
					(lambda (nM notOp)
						(list 'mEqTrd '(Lsyl bkS_fenCongT (La1i Tb10))
							(sApp 'bkS_enKeepT nM '(La1i pZeroNat) notOp)))
					(lambda (nM notOp)
						(list 'exp
							(list 'syl6 '(bi1i (ax_mp (ax_mp Tb10 Teqcom) bkS_ftyCongT))
								(sApp 'bkS_tyKeepT (list 'Lsyl nM 'anl) '(La1i pZeroNat) (list 'Lsyl notOp 'anl) 'anr)))))))
		(theorem F pub bk_brElse ((L D class) (c0 J M T g w s m x b d c set) (bound s2 set))
			#"bk_ok L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> T = mz -> bk_here L D c0 J M T g w s m -> bk_node L J M T = ir_br x b d -> ir_look g x c -> c = cz -> E. s2 bk_here L D c0 J (ms M) mz g w s2 m"
			(with-dummies (aux1 aux2)
				(sBr 'anr 'bkS_sczBelow (lambda (nM nd0) (sApp 'bkS_nodeElse nM nd0))
					(lambda (nM notOp) (sApp 'bkS_enKeepS nM notOp))
					(lambda (nM notOp)
						(list 'exp (sApp 'bkS_tyKeepS (list 'Lsyl nM 'anl) (list 'Lsyl notOp 'anl) 'anr))))))
		# `exit` of the bit `c`
		(theorem F pub bk_exitSrc ((L D class) (c0 J set) (M T class) (g w s x c set))
			#"bk_ok L D -> word_below (bk_nb L) J -> bk_node L J M T = ir_exit x -> bk_srcAt L c0 J (bk_node L J M T) g w s -> ir_look g x c -> bk_exits L c0 c"
			(mm1-proof
				(let* ((inE (lambda (p) (list 'Lsyl p 'anr))) (g5 (lambda (k) (list 'Lsyl (sH 5 k) 'anl))))
					(let* ((X1 (inE 'anl)) (X2 (inE 'anr)))
						(let* ((Sx (list 'Lsyl 'anll X2)) (Bx (list 'Lsyl 'anlr X2)) (Y (list 'Lsyl 'anr X2)))
							(with-dummies (aux1 aux2 aux3 aux4)
								(sExps 5 (list 'Lmpd (sH 5 4) (sElim '(v e c2 S b s0) (sApp 'bkS_fexit (g5 1) (g5 2) (g5 3) (g5 5) (list 'Lsyl 'anll X1) (list 'Lsyl 'anlr X1) (list 'Lsyl 'anr X1) (list 'Lsyl 'anl Sx) (list 'Lsyl 'anr Sx) (list 'Lsyl 'anl Bx) (list 'Lsyl 'anr Bx) (list 'Lsyl 'anr Y) (list 'Lsyl 'anl Y)))))))))))
		# Phase 0 of a node: the slot bound and the phase of each kind
		(define (sOrL n h) (if (= n 0) h (list 'orld (sOrL (- n 1) h))))
		(def F local bkS_fPH ((L D class) (c0 set) (J M T class) (q r m set)) wff
			#"word_below (bk_size L J M T) q /\ ((bk_phImm L D c0 J M T q r m \/ (bk_phBin L D c0 J M T q r m \/ bk_phLt L D c0 J M T q r m)) \/ (bk_phMem L D c0 J M T q r m \/ (bk_phExit L D c0 J M T q r m \/ (bk_phJmp L D c0 J M T q r m \/ bk_phBr L D c0 J M T q r m))))")
		(theorem F bkS_fwbq ((S N class) (bound q set)) #"q = mz -> S = ms N -> pNat N -> word_below S q"
			(let* ((pos '(mpbird (Lsyl ordLtCongR anlr) (Lsyl bkS_NzLtS anr))))
				(let* ((pq (list 'mpbird '(Lsyl word_ltCongL anll) pos)))
					(list 'exp
						(list 'exp
							(list 'iand
								(list 'sylc 'bkS_fltFin pq '(mpbird (Lsyl bNatCong anlr) (Lsyl pSuccNat anr)))
								pq))))))
		(theorem F bkS_fkImm ((L D class) (c0 set) (J M T class) (r m set) (bound q f a k g w s v set))
			#"bk_node L J M T = ir_op f a k -> bk_here L D c0 J M T g w s m -> bk_immV L D f v -> q = mz -> bkS_fPH L D c0 J M T q r m"
			(mm1-proof
				(let* ((h (lambda (k) (sH 4 k))))
					(refine
						(sExps 4
							(list 'iand
								(sApp 'bkS_fwbq (h 4) (list 'mEqTrd (sApp 'bk_sizeImm (h 1) (h 3)) '(La1i (ax_mp wrW_s1 Teqcom))) '(La1i tu1))
								(list 'orld (list 'orld (sIexs '(f a k g w s v) (list 'iand (list 'iand (h 1) (h 2)) (list 'iand (h 3) (list 'orld (h 4)))))))))))))
		(theorem F bkS_fkBin
			((L D class) (c0 set) (J M T class) (r m set) (bound q f a k x y g w s va vb set))
			#"bk_node L J M T = ir_op f a k -> a = ir_l2 x y -> (f = ir_fAdd64 \/ f = ir_fSub64 \/ f = ir_fEq64) -> bk_here L D c0 J M T g w s m -> ir_look g x va -> ir_look g y vb -> q = mz -> bkS_fPH L D c0 J M T q r m"
			(mm1-proof
				(let* ((h (lambda (k) (sH 7 k))) (up (lambda (k) (list 'Lsyl (sH 7 k) 'anl))))
					(let*
						((n2
								(list 'mEqTrd (h 1) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (h 2) '(La1i mEqId))))))
							(was
								(sApp 'bkS_fwbq (up 7) (list 'mEqTrd (sApp 'bk_sizeAS (up 1) 'anr) '(La1i (ax_mp wrW_s3 Teqcom))) '(La1i (gd1 tu1))))
							(weq
								(sApp 'bkS_fwbq (up 7) (list 'mEqTrd (list 'Lsyl 'bk_sizeEq (list 'mEqTrd (up 1) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq 'anr '(La1i mEqId))))) '(La1i (ax_mp wrW_s6 Teqcom))) '(La1i (gd0 (gd1 tu1))))))
						(refine
							(sExps 7
								(list 'iand (list 'Lmpd (h 3) (list 'eord (list 'exp was) (list 'exp weq))) (list 'orld (list 'orrd (list 'orld (sIexs '(f x y k g w s va vb) (list 'iand (list 'iand (list 'iand n2 (h 3)) (h 4)) (list 'iand (list 'iand (h 5) (h 6)) (sOrL 4 (h 7)))))))))))))))
		(theorem F bkU_fkLt ((L D class) (c0 set) (J M T class) (r m set) (bound q f a k x y g w s va vb set))
			#"bk_node L J M T = ir_op f a k -> a = ir_l2 x y -> f = ir_fLtU64 -> bk_here L D c0 J M T g w s m -> ir_look g x va -> ir_look g y vb -> q = mz -> bkS_fPH L D c0 J M T q r m"
			(mm1-proof
				(let* ((h (lambda (k) (sH 7 k))))
					(let ((n2 (list 'mEqTrd (h 1) (list 'bkS_n3Eq '(La1i mEqId) (h 2) '(La1i mEqId)))))
						(let
							((sz (list 'Lsyl 'bk_sizeLt (list 'mEqTrd (h 1) (list 'bkS_n3Eq (h 3) '(La1i mEqId) '(La1i mEqId))))))
							(refine
								(sExps 7 (list 'iand (sApp 'bkS_fwbq (h 7) (list 'mEqTrd sz (list 'La1i (list 'Teqcom (bkM-suc 13)))) (list 'La1i (bkM-nat 13))) (list 'orld (list 'orrd (list 'orrd (sIexs '(f x y k g w s va vb) (list 'iand (list 'iand (list 'iand n2 (h 3)) (h 4)) (list 'iand (list 'iand (h 5) (h 6)) (sOrL 13 (h 7))))))))))))))))
		(theorem F bkS_fkGet
			((L D class) (c0 set) (J M T class) (r m set) (bound q f a k e x y g w s vt vi set))
			#"bk_node L J M T = ir_op f a k -> f = ir_fGet e -> a = ir_l2 x y -> bk_here L D c0 J M T g w s m -> ir_look g x vt -> ir_look g y vi -> q = mz -> bkS_fPH L D c0 J M T q r m"
			(mm1-proof
				(let* ((h (lambda (k) (sH 7 k))))
					(with-dummies (aux1 aux2 aux3 aux4)
						(sExps 7
							(list 'iand
								(sApp 'bkS_fwbq (h 7) (list 'mEqTrd (list 'Lsyl 'bk_sizeGet (list 'mEqTrd (h 1) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (h 2) '(La1i mEqId))))) '(La1i (ax_mp wrW_s8 Teqcom))) '(La1i tu8))
								(list 'orrd (list 'orld (sIexs '(f a k e x y g w s vt vi) (list 'iand (list 'iand (list 'orld (list 'iand (h 1) (list 'iand (h 2) (h 3)))) (h 4)) (list 'iand (list 'iand (h 5) (h 6)) (sOrL 5 (h 7)))))))))))))
		(theorem F bkS_fkSet
			((L D class) (c0 set) (J M T class) (r m set) (bound q f a k e x y z g w s vt vi set))
			#"bk_node L J M T = ir_eff f a k -> f = ir_eSet e -> a = ir_l3 x y z -> bk_here L D c0 J M T g w s m -> ir_look g x vt -> ir_look g y vi -> q = mz -> bkS_fPH L D c0 J M T q r m"
			(mm1-proof
				(let* ((h (lambda (k) (sH 7 k))))
					(with-dummies (aux1 aux2 aux3)
						(sExps 7
							(list 'iand
								(sApp 'bkS_fwbq (h 7) (list 'mEqTrd (list 'Lsyl 'bk_sizeSet (h 1)) '(La1i (ax_mp wrW_s8 Teqcom))) '(La1i tu8))
								(list 'orrd (list 'orld (sIexs '(f a k e x y g w s vt vi) (list 'iand (list 'iand (list 'orrd (list 'Lsyl '(!! iex z) (list 'iand (h 1) (list 'iand (h 2) (h 3))))) (h 4)) (list 'iand (list 'iand (h 5) (h 6)) (sOrL 5 (h 7)))))))))))))
		(theorem F bkS_fkExit ((L D class) (c0 set) (J M T class) (r m set) (bound q x g w s c set))
			#"bk_node L J M T = ir_exit x -> bk_here L D c0 J M T g w s m -> ir_look g x c -> q = mz -> bkS_fPH L D c0 J M T q r m"
			(mm1-proof
				(let* ((h (lambda (k) (sH 4 k))))
					(refine
						(sExps 4
							(list 'iand
								(sApp 'bkS_fwbq (h 4) (list 'mEqTrd (list 'Lsyl 'bk_sizeExit (h 1)) '(La1i (ax_mp wrW_s2 Teqcom))) '(La1i tu2))
								(list 'orrd (list 'orrd (list 'orld (sIexs '(x g w s c) (list 'iand (list 'iand (h 1) (h 2)) (list 'iand (h 3) (sOrL 2 (h 4))))))))))))))
		(theorem F bkS_fkBr ((L D class) (c0 set) (J M T class) (r m set) (bound q x b d g w s c set))
			#"bk_node L J M T = ir_br x b d -> bk_here L D c0 J M T g w s m -> ir_look g x c -> q = mz -> bkS_fPH L D c0 J M T q r m"
			(mm1-proof
				(let* ((h (lambda (k) (sH 4 k))))
					(refine
						(sExps 4
							(list 'iand
								(sApp 'bkS_fwbq (h 4) (list 'mEqTrd (list 'Lsyl 'bk_sizeBr (h 1)) '(La1i (ax_mp wrW_s5 Teqcom))) '(La1i (gd1 tu2)))
								(list 'orrd (list 'orrd (list 'orrd (list 'orrd (sIexs '(x b d g w s c) (list 'iand (list 'iand (h 1) (h 2)) (list 'iand (h 3) (sOrL 5 (h 4)))))))))))))))
		(theorem F bkS_fkJmp ((L D class) (c0 set) (J M T class) (r m set) (bound q x a S g w s v set))
			#"bk_node L J M T = ir_jmp x a -> bk_arg L J M T x (ir_tCode S) -> bk_here L D c0 J M T g w s m -> ir_look g x v -> q = mz -> bkS_fPH L D c0 J M T q r m"
			(mm1-proof
				(let* ((h (lambda (k) (sH 5 k))) (nX '(sylc pMulNat (La1i tu4) (La1i pTheNat))))
					(let*
						((sz
								(list 'mEqTrd (list 'Lsyl 'bk_sizeJmp (h 1)) (list 'mEqTrd '(La1i (ax_mp (ax_mp wrW_s1 Teqcom) Taddeq2)) (list 'DaddS2 nX '(La1i tu1)))))
							(em0
								(list '!! 'put 'm0 (list 'exp (list 'mpbird '(Lsyl bkSc_frameCm anl) (list 'Lsyl 'anrl (list 'Lsyl (h 3) 'anr)))))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
							(sExps 5
								(list 'iand (sApp 'bkS_fwbq (h 5) sz (list 'sylc 'pAddNat nX '(La1i tu1))) (list 'orrd (list 'orrd (list 'orrd (list 'orld (sIexs '(x a S g w s v) (list 'iand (list 'iand (list 'iand (h 1) (h 2)) (list 'iand (list 'iand (list 'Lsyl 'anl (h 3)) em0) (list 'Lsyl 'anrr (h 3)))) (list 'iand (h 4) (list 'orld (list 'iand (h 5) (list 'Lsyl 'anrl (h 3))))))))))))))))))
		(theorem F bkS_for3 ((a b c wff)) #"a \/ b \/ c -> b \/ c \/ a"
			'(Lmpd Lid (eord (eord (exp (orrd anr)) (exp (orld (orld anr)))) (exp (orld (orrd anr))))))
		(theorem F bkS_fimmC ((L D class) (f l set))
			#"(f = ir_fConst1 l \/ f = ir_fConst64 l) -> bk_immV L D f l"
			(mm1-proof
				(let* ((LL '(opsSym (Lsyl (bi2i mSetEq) anl))))
					(let* ((E1 (list 'sylc 'ir_pairEq '(La1i mEqId) LL)))
						(with-dummies (aux1 aux2 aux3 aux4)
							(list 'orld
								(list 'orld (list '!! 'put 'l8 (list 'exp (list 'iand (list 'mpbid (list 'oreqd (list 'Lsyl 'Teqeq2 E1) (list 'Lsyl 'Teqeq2 E1)) 'anr) LL))))))))))
		# Phase 0 of an operation node
		(theorem F bkS_fopIs ((L D J M T class)) #"bk_opOk L D J M T -> bk_isOp (bk_node L J M T)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (list 'Lmpd 'Lid (sElim '(f a k) '(Lsyl bkS_isOpI (Lsyl anl anr))))))
		(theorem F bkS_fgOp ((L D class) (c0 set) (J M T class) (r m set) (bound q g w s set))
			#"bk_src L D -> bk_here L D c0 J M T g w s m -> q = mz -> bk_opOk L D J M T -> bkS_fPH L D c0 J M T q r m"
			(mm1-proof
				(let* ((ND 'anr) (H (lambda (k) (list 'Lsyl (sH 4 k) 'anl))))
					(let*
						((c12
								(lambda (o) (sElim '(l) (sApp 'bkS_fkImm (sUp 1 ND) (sUp 1 (H 2)) (sApp 'bkS_fimmC (list o '(Lsyl anll anr))) (sUp 1 (H 3))))))
							(c3
								(list 'Lmpd '(Lsyl anr anr) (sElim '(x y) (list 'Lmpd (sApp 'bk_hereArg (sUp 2 (H 2)) '(Lsyl anrl anr)) (sElim '(va) (list 'Lmpd (sApp 'bk_hereArg (sUp 3 (H 2)) '(Lsyl anrr (Lsyl anr anl))) (sElim '(vb) (let* ((arm (lambda (th tag) (sApp th (sUp 5 ND) (sUp 3 '(Lsyl anl anr)) tag (sUp 5 (H 2)) '(Lsyl anl (Lsyl anr anll)) '(Lsyl anl anlr) (sUp 5 (H 3)))))) (list 'Lmpd (sUp 3 '(Lsyl anl anr)) (list 'eord (list 'exp (arm 'bkS_fkBin '(Lsyl bkS_for3 anr))) (list 'exp (arm 'bkU_fkLt 'anr))))))))))))
							(c4
								(sElim '(v1 s1) (list 'Lmpd '(La1i (ax_mp bkS_sumNat bk_addrNat)) (sElim '(n9) (sApp 'bkS_fkImm (sUp 2 ND) (sUp 2 (H 2)) (list 'orld (list 'orrd (list 'Lsyl '(!! iex v1) (list 'Lsyl '(!! iex s1) '(iand (Lsyl anll (Lsyl anr anl)) (Lsyl anr anr)))))) (sUp 2 (H 3)))))))
							(c5
								(sElim '(h1 e1) (list 'Lmpd (sApp 'bk_caNat (sUp 1 (H 1)) '(La1i (ax_mp (ax_mp pTheNat (ax_mp pTheNat pMulNat)) (ax_mp tu40 pAddNat)))) (sElim '(n9) (sApp 'bkS_fkImm (sUp 2 ND) (sUp 2 (H 2)) (list 'orrd (list 'Lsyl '(!! iex h1) (list 'Lsyl '(!! iex e1) '(iand (Lsyl anll (Lsyl anr anl)) (Lsyl anr anr))))) (sUp 2 (H 3)))))))
							(c6
								(sElimC '(e1) '(x y) (list 'Lmpd (sApp 'bk_hereArg (sUp 2 (H 2)) '(Lsyl anrl anr)) (sElim '(va) (list 'Lmpd (sApp 'bk_hereArg (sUp 3 (H 2)) '(Lsyl anrr (Lsyl anr anl))) (sElim '(vb) (sApp 'bkS_fkGet (sUp 4 ND) (sUp 3 'anr) (sUp 2 '(Lsyl anl anr)) (sUp 4 (H 2)) '(Lsyl anl (Lsyl anr anl)) '(Lsyl anl anr) (sUp 4 (H 3))))))))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
							(sExps 4
								(list 'Lmpd (list 'Lsyl 'bkS_fopIs (sH 4 4)) (sElim '(f a k) (list 'Lmpd (list 'Lsyl 'anr (sApp 'bkS_fokE (H 4) ND)) (list 'eord (list 'eord (list 'eord (list 'eord (list 'eord (c12 'orld) (c12 'orrd)) (list 'exp c3)) c4) c5) c6))))))))))
		# Phase 0 of an effect node
		(def F local bkS_fkE ((L J M T class) (f a set) (dummy e x y z set)) wff
			#"E. e (f = ir_eSet e /\ E. x E. y E. z (a = ir_l3 x y z /\ (bk_arg L J M T x (ir_tTable ir_w64 e) /\ (bk_arg L J M T y (ir_tWord ir_w64) /\ bk_arg L J M T z e))))")
		(theorem F bkS_feffF ((L J M T class) (bound f a k set))
			#"bk_effOk L J M T -> E. f E. a E. k (bk_node L J M T = ir_eff f a k /\ bkS_fkE L J M T f a)"
			'Lid)
		(theorem F bkS_fgEff ((L D class) (c0 set) (J M T class) (r m set) (bound q g w s set))
			#"bk_here L D c0 J M T g w s m -> q = mz -> bk_effOk L J M T -> bkS_fPH L D c0 J M T q r m"
			(mm1-proof
				(let* ((ND '(Lsyl anl anr)) (H (lambda (k) (list 'Lsyl (sH 3 k) 'anl))))
					(refine
						(sExps 3
							(list 'Lmpd (list 'Lsyl 'bkS_feffF (sH 3 3))
								(sElim '(f a k) (list 'Lmpd '(Lsyl anr anr) (sElimC '(e1) '(x y z) (list 'Lmpd (sApp 'bk_hereArg (sUp 2 (H 1)) '(Lsyl anrl anr)) (sElim '(va) (list 'Lmpd (sApp 'bk_hereArg (sUp 3 (H 1)) '(Lsyl anl (Lsyl anrr (Lsyl anr anl)))) (sElim '(vb) (sApp 'bkS_fkSet (sUp 4 ND) (sUp 3 'anr) (sUp 2 '(Lsyl anl anr)) (sUp 4 (H 1)) '(Lsyl anl (Lsyl anr anl)) '(Lsyl anl anr) (sUp 4 (H 2))))))))))))))))
		# Phase 0 of a spine branch and of a terminator
		(theorem F bkS_fgBr ((L D class) (c0 set) (J M T class) (r m set) (bound q g w s x b d set))
			#"bk_here L D c0 J M T g w s m -> q = mz -> bk_node L J M T = ir_br x b d -> bk_arg L J M T x (ir_tWord ir_w1) -> bkS_fPH L D c0 J M T q r m"
			(sExps 4
				(list 'Lmpd (sApp 'bk_hereArg (sH 4 1) (sH 4 4))
					(sElim '(c9)
						(sApp 'bkS_fkBr (list 'Lsyl (sH 4 3) 'anl) (list 'Lsyl (sH 4 1) 'anl)
							'(Lsyl anl anr) (list 'Lsyl (sH 4 2) 'anl))))))
		(theorem F bkS_fgEnd ((L D class) (c0 set) (J M T class) (r m set) (bound q g w s set))
			#"bk_here L D c0 J M T g w s m -> q = mz -> bk_endOk L J M T -> bkS_fPH L D c0 J M T q r m"
			(mm1-proof
				(let* ((H (lambda (k) (list 'Lsyl (sH 2 k) 'anl))))
					(with-dummies (aux1 aux2 aux3 aux4)
						(sExps 2
							(list 'eord
								(sElim '(x) (list 'Lmpd (sApp 'bk_hereArg (H 1) '(Lsyl anl (Lsyl anr anr))) (sElim '(c9) (sApp 'bkS_fkExit '(Lsyl anl (Lsyl anr anl)) (sUp 1 (H 1)) '(Lsyl anl anr) (sUp 1 (H 2))))))
								(sElimC '(x a) '(S9) (list 'Lmpd (sApp 'bk_hereArg (sUp 1 (H 1)) '(Lsyl anl anr)) (sElim '(v9) (sApp 'bkS_fkJmp '(Lsyl anr (Lsyl anl anl)) '(Lsyl anl (Lsyl anr anl)) (sUp 2 (H 1)) '(Lsyl anl anr) (sUp 2 (H 2))))))))))))
		# Phase 0 at a node given by set variables
		(theorem F bkS_fenterB ((L D class) (c0 r m set) (K class) (bound j M T q g w s set))
			#"bk_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> q = mz -> bk_here L D c0 j M T g w s m -> K = bk_idx L j M T q -> bk_ph L D c0 K r m"
			(mm1-proof
				(let* ((h (lambda (k) (sH 7 k))) (u (lambda (k) (list 'Lsyl (sH 7 k) 'anl))))
					(let*
						((PH
								(list 'Lmpd (sApp 'bk_kind (list 'Lsyl 'anl (h 1)) (h 2) (h 3) (h 4)) (list 'eord (list 'eord (list 'exp (list 'Lmpd '(Lsyl anl anr) (list 'eord (list 'exp (sApp 'bkS_fgOp (list 'Lsyl 'anl (sUp 1 (u 1))) (sUp 1 (u 6)) (sUp 1 (u 5)) 'anr)) (list 'exp (sApp 'bkS_fgEff (sUp 1 (u 6)) (sUp 1 (u 5)) 'anr))))) (list 'syl5 'anr (sElim '(x b d) (sApp 'bkS_fgBr (u 6) (u 5) '(Lsyl anl anr) '(Lsyl anr anr))))) (list 'syl5 'anl (sApp 'bkS_fgEnd (h 6) (h 5)))))))
						(with-dummies (aux1)
							(sExps 7
								(sIexs '(j M T q) (list 'iand (list 'iand (h 7) (list 'iand (list 'iand (h 2) (h 3)) (list 'iand (h 4) (list 'Lsyl 'anl PH)))) (list 'Lsyl 'anr PH)))))))))
		(theorem F bkS_fenterC
			((L D class) (c0 set) (J M T class) (g w s m r set) (bound j9 M9 T9 q9 g9 w9 s9 set))
			#"bk_ok L D -> paLT J (bk_nb L) -> paLT M (ms (bk_n L J)) -> paLT T (bk_gl L J M) -> bk_here L D c0 J M T g w s m -> j9 = J -> M9 = M -> T9 = T -> q9 = mz -> g9 =s g -> w9 =s w -> s9 =s s -> bk_ph L D c0 (bk_idx L J M T mz) r m"
			(mm1-proof
				(let* ((h (lambda (k) (sH 12 k))))
					(let*
						((wb (lambda (p n) (list 'iand (sApp 'bkS_fltFin p n) p)))
							(pj (list 'mpbird (list 'Lsyl 'word_ltCongL (h 6)) (h 2)))
							(pM
								(list 'mpbird (list 'Lsyl 'word_ltCongL (h 7)) (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'Tsuceq (list 'Lsyl 'bkSc_k_bk_n_1 (h 6)))) (h 3))))
							(pT
								(list 'mpbird (list 'Lsyl 'word_ltCongL (h 8)) (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'mEqTrd (list 'Lsyl 'bkSc_k_bk_gl_1 (h 6)) (list 'Lsyl 'bkSc_k_bk_gl_2 (h 7)))) (h 4))))
							(here
								(list 'mpbird (list 'Lsyl 'bkSc_k_bk_here_3 (h 6)) (list 'mpbird (list 'Lsyl 'bkS_fhereCongM (h 7)) (list 'mpbird (list 'Lsyl 'bkS_fhereCongT (h 8)) (list 'mpbird (list 'Lsyl 'bkSc_hereCg (h 10)) (list 'mpbird (list 'Lsyl 'bkSc_hereCw (h 11)) (list 'mpbird (list 'Lsyl 'bkSc_hereCs (h 12)) (h 5))))))))
							(keq
								(list 'opsSym (list 'mEqTrd (list 'Lsyl 'bkSc_k_bk_idx_1 (h 6)) (list 'mEqTrd (list 'Lsyl 'bkSc_k_bk_idx_2 (h 7)) (list 'mEqTrd (list 'Lsyl 'bkSc_k_bk_idx_3 (h 8)) (list 'Lsyl 'bkSc_k_bk_idx_4 (h 9))))))))
						(with-dummies (aux1 aux2 aux3 aux4)
							(sExps 12
								(sApp 'bkS_fenterB (h 1) (wb pj '(La1i pTheNat)) (wb pM '(La1i (ax_mp pTheNat pSuccNat))) (wb pT '(La1i pTheNat)) (h 9) here keq)))))))
		# At a node, every bank is in its phase 0
		(theorem F pub bk_enterPh ((L D class) (c0 set) (J M T class) (g w s m r set))
			#"bk_ok L D -> pNat J -> paLT J (bk_nb L) -> pNat M -> paLT M (ms (bk_n L J)) -> pNat T -> paLT T (bk_gl L J M) -> bk_here L D c0 J M T g w s m -> bk_ph L D c0 (bk_idx L J M T mz) r m"
			(mm1-proof
				(let* ((G (lambda (k) (sUp 7 (sH 8 k)))))
					(refine
						(sExps 8
							(list 'Lmpd (sH 8 2)
								(sElim '(j9) (list 'Lmpd (sUp 1 (sH 8 4)) (sElim '(M9) (list 'Lmpd (sUp 2 (sH 8 6)) (sElim '(T9) (list 'Lmpd '(La1i pZeroNat) (sElim '(q9) (list 'Lmpd '(La1i (! bkS_Lcp g g9)) (sElim '(g9) (list 'Lmpd '(La1i (! bkS_Lcp w w9)) (sElim '(w9) (list 'Lmpd '(La1i (! bkS_Lcp s s9)) (sElim '(s9) (sApp 'bkS_fenterC (G 1) (G 3) (G 5) (G 7) (G 8) (sUp 6 '(Lsyl anr anr)) (sUp 5 '(Lsyl anr anr)) (sUp 4 '(Lsyl anr anr)) (sUp 3 '(Lsyl anr anr)) (sUp 2 'anr) (sUp 1 'anr) 'anr))))))))))))))))))))
		# After an operation the environment fits the frame: operations have `en < bk_fs`, other nodes keep `en`
		(theorem F bkS_fopLt ((L D J M T class)) #"bk_opOk L D J M T -> paLT (bk_en L J M T) bk_fs"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (list 'Lmpd 'Lid (sElim '(f a k) '(Lsyl anl (Lsyl anr anr))))))
		(theorem F bkS_fmidOp ((L D J M T class))
			#"bk_midOk L D J M T -> bk_isOp (bk_node L J M T) -> paLT (bk_en L J M T) bk_fs"
			(list 'exp
				(list 'Lmpd 'anl
					(list 'eord '(exp (Lsyl bkS_fopLt anr))
						(list 'exp
							(list 'Lmpd '(Lsyl bkS_feffF anr) (sElim '(f a k) '(sylc absurd (Lsyl bkS_notOpEff (Lsyl anl anr)) (Lsyl anr (Lsyl anl anl))))))))))
		(theorem F bkS_fsucLe ((A B class)) #"pNat A -> pNat B -> paLT A B -> ~ paLT B (ms A)"
			(let* ((nA 'anll) (nB 'anlr) (lt 'anr))
				(sExps 3
					(list 'mtd '(Lsyl ordIrrefl anll)
						(list 'exp
							(list 'Lmpd (list 'mpbid (list 'sylc 'bkS_TltSucc (sUp 1 nB) (sUp 1 nA)) 'anr)
								(list 'eord (list 'exp (list 'bkS_Tsyl3 'ordTrans (sUp 2 nA) (sUp 2 lt) 'anr)) (list 'exp (list 'mpbid '(Lsyl ordLtCongR anr) (sUp 2 lt))))))))))
		(theorem F bkS_fopEn ((L D class) (j M y set))
			#"bk_src L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) y -> bk_isOp (bk_node L j M y) -> paLT (bk_en L j M y) bk_fs"
			(mm1-proof
				(let* ((h (lambda (k) (sH 5 k))))
					(refine
						(sExps 5
							(list 'Lmpd (sApp 'bk_kind (h 1) (h 2) (h 3) (h 4))
								(list 'eord (list 'eord (list 'exp (sApp 'bkS_fmidOp '(Lsyl anl anr) (sUp 1 (h 5)))) (list 'syl5 'anr (sElim '(x b c) (list 'sylc 'absurd '(Lsyl bkS_notOpBr (Lsyl anl anr)) (sUp 1 (h 5)))))) (list 'exp (sApp 'bkL_endNot '(Lsyl anr anr) (list 'orld (list 'orld (sUp 1 (h 5)))))))))))))
		(theorem F bkS_fopEn0 ((L D class) (j M set))
			#"bk_src L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> bk_isOp (bk_node L j M mz) -> paLT (bk_en L j M mz) bk_fs"
			(mm1-proof
				(let* ((h (lambda (k) (list 'Lsyl (sH 4 k) 'anl))) (Q '(Lsyl anr anr)))
					(let* ((glpos (list 'Lsyl 'anl (sApp 'bkL_glEx (sApp 'bkL_srcBlk (h 1) (h 2)) (h 3)))))
						(let*
							((wbq (list 'iand '(Lsyl anl anr) (list 'mpbird (list 'Lsyl 'word_ltCongL Q) glpos)))
								(opq (list 'mpbird (list 'Lsyl 'bkS_nisOpCong (list 'Lsyl 'bkS_nCongT Q)) (h 4))))
							(refine
								(sExps 4 (list 'Lmpd '(La1i pZeroNat) (sElim '(q) (list 'mpbid (list 'Lsyl 'word_ltCongL (list 'bkS_nenCongT Q)) (sApp 'bkS_fopEn (h 1) (h 2) (h 3) wbq opq)))))))))))
		(def F local bkS_fsP ((L J X class) (dummy m set)) wff
			#"paLT X (ms (ms (bk_n L J))) -> E. m (word_below X m /\ bk_isOp (bk_node L J m mz)) -> ~ paLT bk_fs (bk_en L J X mz)")
		(theorem F bkS_fsPCong ((L J X Y class)) #"X = Y -> (bkS_fsP L J X <-> bkS_fsP L J Y)"
			'(imeqd (Lsyl word_ltCongL Lid) @ imeqd (!! exeqd aux1 @ aneq1d @ Lsyl xBelowBound Lid) @ noteqd @
				Lsyl ordLtCongR @ bkS_nenCongM Lid))
		(theorem F bkS_fsP0 ((L J class)) #"bkS_fsP L J mz"
			'(a1i @ !! eex m @ sylc absurd (Lsyl ordZeroLeast (Lsyl indNatCv anll)) anlr))
		(theorem F bkS_fsPS ((L D class) (j set) (bound y set))
			#"(bk_src L D /\ word_below (bk_nb L) j) /\ pNat y -> bkS_fsP L j y -> bkS_fsP L j (ms y)"
			(mm1-proof
				(let*
					((src (sUp 3 'anll)) (wbj (sUp 3 'anlr)) (ny (sUp 3 'anr)) (Py (sUp 2 'anr))
						(lt1 (sUp 1 'anr)) (wbm '(Lsyl anl anr)) (opm '(Lsyl anr anr))
						(u (lambda (p) (sUp 1 p))) (u2 (lambda (p) (sUp 2 p))))
					(let*
						((yM
								(list 'iand (list 'Lsyl 'bkS_Tfin ny) (list 'ordSuccDown ny '(La1i (ax_mp pTheNat pSuccNat)) lt1))))
						(let*
							((OP (list 'mpbird (list 'noteqd (list 'Lsyl 'ordLtCongR (sApp 'bkS_enOpS (u ny) 'anr))) (sApp 'bkS_fsucLe '(La1i bkS_enNat) '(La1i tu40) (sApp 'bkS_fopEn0 (u src) (u wbj) (u yM) 'anr))))
								(nm (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (u wbm)))))
							(let*
								((EQc (list 'sylc 'absurd '(Lsyl anr anl) (list 'mpbid '(Lsyl bkS_nisOpCong (Lsyl bkS_nCongM anr)) (u2 opm)))) (LTc (list 'mpbird (list 'noteqd (list 'Lsyl 'ordLtCongR (sApp 'bkS_enKeepS (u2 ny) '(Lsyl anr anl)))) (list 'Lmpd (list 'Lsyl '(!! iex m) (list 'iand (list 'iand (list 'Lsyl 'anl (u2 wbm)) 'anr) (u2 opm))) (list 'Lmpd (list 'bkS_Tsyl3 'ordTrans (u2 ny) (list 'Lsyl 'ordLtSuccSelf (u2 ny)) (u2 lt1)) (u2 Py))))))
								(let* ((NOP (list 'Lmpd (list 'mpbid (list 'sylc 'bkS_TltSucc nm (u ny)) (list 'Lsyl 'anr (u wbm))) (list 'eord (list 'exp LTc) (list 'exp EQc))))) (with-dummies (aux1) (list 'exp (list 'exp (sElim '(m) (list 'casesd (list 'exp OP) (list 'exp NOP)))))))))))))
		(theorem F bkS_fenS ((L D class) (j set) (X class))
			#"bk_src L D -> word_below (bk_nb L) j -> pNat X -> bkS_fsP L j X"
			'(exp @ !! interpIndD x y bkS_fsPCong bkS_fsPCong bkS_fsPCong bkS_fsPCong (La1i bkS_fsP0)
				bkS_fsPS))
		(def F local bkS_fgE ((L J M X class) (dummy t set)) wff
			#"E. t (word_below X t /\ bk_isOp (bk_node L J M t))")
		(def F local bkS_fgP ((L J M X class)) wff
			#"paLT X (ms (bk_gl L J M)) -> (~ paLT bk_fs (bk_en L J M mz) \/ bkS_fgE L J M X) -> ~ paLT bk_fs (bk_en L J M X)")
		(theorem F bkS_fgEI ((L J M X class) (bound t set))
			#"word_below X t -> bk_isOp (bk_node L J M t) -> bkS_fgE L J M X"
			'(exp @ Lsyl (!! iex t) Lid))
		(theorem F bkS_fgECong ((L J M X Y class)) #"X = Y -> (bkS_fgE L J M X <-> bkS_fgE L J M Y)"
			'(!! exeqd aux1 @ aneq1d @ Lsyl xBelowBound Lid))
		(theorem F bkS_fgPCong ((L J M X Y class)) #"X = Y -> (bkS_fgP L J M X <-> bkS_fgP L J M Y)"
			'(imeqd (Lsyl word_ltCongL Lid) @ imeqd (oreqd biidd (Lsyl bkS_fgECong Lid)) @ noteqd @ Lsyl
				ordLtCongR @ bkS_nenCongT Lid))
		(theorem F bkS_fgP0 ((L J M class)) #"bkS_fgP L J M mz"
			(list 'a1i
				(list 'Lmpd 'Lid
					(list 'eord '(exp anr)
						(sElim '(t)
							'(sylc absurd (Lsyl ordZeroLeast (Lsyl indNatCv (Lsyl anll anr))) (Lsyl anlr anr)))))))
		(theorem F bkS_fgPS ((L D class) (j M set) (bound y set))
			#"((bk_src L D /\ word_below (bk_nb L) j) /\ word_below (ms (bk_n L j)) M) /\ pNat y -> bkS_fgP L j M y -> bkS_fgP L j M (ms y)"
			(mm1-proof
				(let*
					((src (sUp 3 '(Lsyl anll anl))) (wbj (sUp 3 '(Lsyl anlr anl)))
						(wbM (sUp 3 '(Lsyl anr anl))) (ny (sUp 3 'anr)) (Py (sUp 2 'anr)) (lt1 (sUp 1 'anr))
						(u (lambda (p) (sUp 1 p))))
					(let*
						((yG (list 'iand (list 'Lsyl 'bkS_Tfin ny) (list 'ordSuccDown ny '(La1i pTheNat) lt1)))
							(nM (list 'Lsyl 'indNatCv (list 'Lsyl 'anl wbM))))
						(let*
							((OP (list 'mpbird (list 'noteqd (list 'Lsyl 'ordLtCongR (sApp 'bkS_enOpT (u nM) (u ny) 'anr))) (sApp 'bkS_fsucLe '(La1i bkS_enNat) '(La1i tu40) (sApp 'bkS_fopEn (u src) (u wbj) (u wbM) (u yG) 'anr))))
								(TB (list 'Lmpd (list 'mpbid (list 'sylc 'bkS_TltSucc '(Lsyl indNatCv (Lsyl anll anr)) (sUp 2 ny)) '(Lsyl anlr anr)) (list 'eord '(exp (orrd (sylc bkS_fgEI (iand (Lsyl anll (Lsyl anr anl)) anr) (Lsyl anr (Lsyl anr anl))))) (list 'exp (list 'sylc 'absurd (sUp 2 'anr) '(mpbid (Lsyl bkS_nisOpCong (Lsyl bkS_nCongT anr)) (Lsyl anr (Lsyl anr anl)))))))))
							(let*
								((NOP (list 'mpbird (list 'noteqd (list 'Lsyl 'ordLtCongR (sApp 'bkS_enKeepT (u nM) (u ny) 'anr))) (list 'Lmpd (list 'Lmpd (u 'anr) (list 'eord '(exp (orld anr)) (sElim '(t8) TB))) (list 'Lmpd (list 'bkS_Tsyl3 'ordTrans (u ny) (list 'Lsyl 'ordLtSuccSelf (u ny)) (u lt1)) (u Py))))))
								(with-dummies (aux1) (list 'exp (list 'exp (list 'exp (list 'casesd (list 'exp OP) (list 'exp NOP))))))))))))
		(theorem F bkS_fenG ((L D class) (j M set) (X class))
			#"bk_src L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> pNat X -> bkS_fgP L j M X"
			'(exp @ exp @ !! interpIndD x y bkS_fgPCong bkS_fgPCong bkS_fgPCong bkS_fgPCong
				(La1i bkS_fgP0) bkS_fgPS))
		(theorem F bkS_fvtTab ((e t set) (P wff)) #"bk_valTy t -> t = ir_tTable ir_w64 e -> P"
			(mm1-proof
				(let*
					((no (lambda (fhd) (list 'exp (list 'sylc 'absurd (list 'Lsyl fhd 'anr) '(Lsyl anr anl)))))
						(tb '(ir_pairIsSet ir_catS2 ir_setIsSet)))
					(refine
						(list 'exp
							(list 'Lmpd 'anl
								(list 'eord (list 'eord (no (list 'bkS_fhd 'ir_czIsSet 'ir_catS3 'ir_czIsSet tb (sNumNe 0 3))) (no (list 'bkS_fhd 'ir_czIsSet 'ir_catS3 'ir_catS2 tb (sNumNe 0 3)))) (sElim '(s9) (list 'sylc 'absurd (list 'Lsyl (list 'bkS_fhd 'ir_catS1 'ir_catS3 'ir_setIsSet tb (sNumNe 1 3)) 'anr) '(Lsyl anr anl))))))))))
		# At a node with an argument of table type the environment fits the frame
		(theorem F bkS_fenTab ((L D class) (j M T x e set))
			#"bk_src L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> bk_arg L j M T x (ir_tTable ir_w64 e) -> ~ paLT bk_fs (bk_en L j M T)"
			(mm1-proof
				(let*
					((h (lambda (k) (list 'Lsyl (sH 5 k) 'anl))) (g (lambda (k) (list 'Lsyl (sH 5 k) 'anll))))
					(let* ((nM (lambda (k) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (g k))))))
						(let*
							((gP (lambda (k d) (list 'Lmpd d (list 'Lmpd (list 'bkS_Tsyl3 'ordTrans (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (g 4))) (list 'Lsyl 'anr (g 4)) (list 'Lsyl 'ordLtSuccSelf '(La1i pTheNat))) (sApp 'bkS_fenG (g 1) (g 2) (g 3) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (g 4)))))))))
							(let*
								((S (sElim '(m) (gP 4 (list 'orld (list 'Lmpd (list 'Lsyl '(!! iex m) '(Lsyl anl anr)) (list 'Lmpd (list 'bkS_Tsyl3 'ordTrans (nM 3) (list 'Lsyl 'anr (g 3)) (list 'Lsyl 'ordLtSuccSelf '(La1i (ax_mp pTheNat pSuccNat)))) (sApp 'bkS_fenS (g 1) (g 2) (nM 3)))))))) (G (sElim '(t) (gP 4 (list 'orrd (list 'Lsyl '(!! iex t) '(Lsyl anl anr)))))) (P (sElim '(i) (list 'Lmpd (list 'Lmpd '(Lsyl anll anr) (list 'Lsyl 'eal (list 'Lsyl 'anrr (list 'Lsyl 'anl (sApp 'bkL_srcBlk (g 1) (g 2)))))) (sElim '(t9) (sApp 'bkS_fvtTab '(Lsyl anr anr) (list 'opsSym (sApp 'bkS_nthFun '(Lsyl anr (Lsyl anr anl)) '(Lsyl anl anr)))))))))
								(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (sExps 5 (list 'Lmpd (sH 5 5) (sElim '(n) (list 'Lmpd '(Lsyl anrr anr) (list 'eord (list 'eord S G) P))))))))))))
		# The arguments of a table `set` node
		(theorem F bkS_fsetA ((L D class) (J M T x y z e k set))
			#"bk_src L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> bk_node L J M T = ir_eff (ir_eSet e) (ir_l3 x y z) k -> bk_arg L J M T x (ir_tTable ir_w64 e) /\ (bk_arg L J M T y (ir_tWord ir_w64) /\ bk_arg L J M T z e)"
			(mm1-proof
				(let* ((h (lambda (k) (sUp 2 (sH 5 k)))) (F% '(Lsyl anr anl)) (A 'anr))
					(let*
						((nd9
								(list 'mEqTrd (h 5) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (list 'opsSym F%) (list 'sylc 'ir_pairEq (list 'opsSym A) '(La1i mEqId)))))))
						(let*
							((inj (list 'Lsyl 'sem_injE (list 'mEqTrd '(opsSym (Lsyl anl anr)) (sUp 3 nd9)))))
							(let*
								((F1 (sUp 2 (list 'mEqTrd (list 'opsSym (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'anll inj))) (sUp 3 F%)))) (A1 (sUp 2 (list 'mEqTrd (list 'opsSym (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'anlr inj))) (sUp 3 A)))))
								(let* ((ee (list 'sylc '(bkS_fhdEq ir_catS1 ir_setIsSet ir_setIsSet) F1 '(Lsyl anr anl))) (xyz (list 'Lsyl 'ir_catL3E (list 'mEqTrd '(opsSym (Lsyl anl anr)) A1)))) (let* ((FIN (list 'iand (list 'mpbid (list 'bitrd (list 'Lsyl 'bkS_fargCong (list 'Lsyl 'anll xyz)) (list 'Lsyl 'bkSc_k_bk_arg_5 (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'opsSym ee))))) '(Lsyl anrl anr)) (list 'iand (list 'mpbid (list 'Lsyl 'bkS_fargCong (list 'Lsyl 'anlr xyz)) '(Lsyl anl (Lsyl anrr anr))) (list 'mpbid (list 'bitrd (list 'Lsyl 'bkS_fargCong (list 'Lsyl 'anr xyz)) (list 'Lsyl 'bkSc_k_bk_arg_5 (list 'opsSym ee))) '(Lsyl anr (Lsyl anrr anr))))))) (let* ((K1 (list 'exp (list 'Lmpd '(Lsyl anl anr) (list 'eord (list 'exp (list 'sylc 'absurd (list 'Lsyl 'bkS_notOpEff (sUp 2 nd9)) '(Lsyl bkS_fopIs anr))) (list 'exp (list 'Lmpd '(Lsyl bkS_feffF anr) (sElim '(f1 a1 k1) (list 'Lmpd '(Lsyl anr anr) (sElimC '(e1) '(x1 y1 z1) FIN))))))))) (K2 (list 'syl5 'anr (sElim '(xb bb cb) (list 'sylc 'absurd '(La1i sem_neEB) (list 'mEqTrd (list 'opsSym (sUp 1 nd9)) '(Lsyl anl anr)))))) (K3 (list 'exp (sApp 'bkL_endNot '(Lsyl anr anr) (list 'orld (list 'orrd (list 'Lsyl 'bkL_isEffI (sUp 1 nd9)))))))) (refine (sExps 5 (list 'Lmpd '(La1i (ir_pairIsSet ir_catS1 ir_setIsSet)) (sElim '(f9) (list 'Lmpd '(La1i (ir_pairIsSet ir_setIsSet (ir_pairIsSet ir_setIsSet (ir_pairIsSet ir_setIsSet ir_czIsSet)))) (sElim '(a9) (list 'Lmpd (sApp 'bk_kind (h 1) (h 2) (h 3) (h 4)) (list 'eord (list 'eord K1 K2) K3)))))))))))))))))
		# The cell overwritten by a `set` holds a value of the element type
		(theorem F bkS_fsetCell ((L D class) (w m e vt vi set) (bound r u set))
			#"bk_src L D -> bk_world L D w m -> word_below (bk_nt D) r -> bk_th D r = vt -> bk_te D r = e -> paLT vi (bk_ncell D) -> E. u (table_cell w vt vi u /\ ir_val word_V (bk_prog L) e u)"
			(mm1-proof
				(let* ((G '(Lsyl anl anl)) (I '(Lsyl anr anl)))
					(let* ((H (lambda (k) (list 'Lsyl (sH 6 k) G))))
						(let*
							((h1vt (list 'mEqTrd '(Lsyl anll anr) (H 4)))
								(y1e (list 'mEqTrd '(Lsyl anl (Lsyl anrl anr)) (H 5))))
							(let*
								((cellvt (list 'mpbid (list 'sylc 'bkS_wCellCong (list 'Lsyl '(bi1i mSetEq) h1vt) I) '(Lsyl anlr anr))) (ival0 '(Lsyl anr (Lsyl anrl anr))))
								(let* ((PUT (list '!! 'put 'u (list 'exp (list 'iand (list 'mpbird '(Lsyl bkS_bcellX anl) (list 'Lsyl cellvt 'anr)) (list 'mpbid (list 'sylc 'ir_valCong (list 'Lsyl '(bi1i mSetEq) (list 'Lsyl y1e 'anr)) '(Lsyl eqcom anl)) (list 'Lsyl ival0 'anr))))))) (let* ((H2 (lambda (k) (list 'Lsyl (sH 6 k) 'anl)))) (let* ((pi9 (list 'mpbird '(Lsyl word_ltCongL (Lsyl (bi2i mSetEq) anr)) (H2 6)))) (let* ((wbI (list 'iand (sApp 'bkS_fltFin pi9 '(La1i pTheNat)) pi9))) (let* ((W (list 'Lmpd wbI (list 'Lmpd (H2 3) (list 'Lsyl 'eal (list 'Lsyl 'eal (H2 2))))))) (with-dummies (aux1 aux2 aux3) (sExps 6 (list 'Lmpd (list 'La1i '(! bkS_Lcp vi i9)) (sElim '(i9) (list 'Lmpd W (sElim '(x1 h1 y1) PUT)))))))))))))))))
		# A `set` of a declared table cell keeps the world in the written memory
		(define (sTB src)
			(list 'Lsyl 'anr
				(list 'Lsyl 'anr (list 'Lsyl 'anr (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anrr src)))))))
		(theorem F bkS_fworldSet ((L D class) (w m d m2 e vt vi vz set) (bound r set))
			#"bk_src L D -> bk_world L D w m -> word_below (bk_nt D) r -> bk_th D r = vt -> bk_te D r = e -> paLT vi (bk_ncell D) -> pNat vi -> ir_val word_V (bk_prog L) e vz -> table_update w vt vi vz d -> a64_wr m (bk_ca L (pAdd bk_fs (pAdd (pMul r (bk_ncell D)) vi))) (bk_enc L D e vz) m2 -> bk_world L D d m2"
			(mm1-proof
				(let*
					((hs (lambda (k) (sUp 3 (sH 10 k))))
						(up3 (lambda (p) (list 'Lsyl p '(Lsyl anr (Lsyl anr anr))))) (R1R '(Lsyl anl anr))
						(I1VI '(Lsyl anr anr)))
					(let*
						((thr1 (list 'mEqTrd '(Lsyl bkS_ffstCong (Lsyl bkS_fatCong (Lsyl anl anr))) (hs 4)))
							(ter1
								(list 'mEqTrd '(Lsyl bkS_ffstCong (Lsyl bkS_fsndCong (Lsyl bkS_fatCong (Lsyl anl anr)))) (hs 5)))
							(YE '(Lsyl (bi2i mSetEq) anl)) (HE '(Lsyl (bi2i mSetEq) (Lsyl anl anr)))
							(XE '(Lsyl (bi2i mSetEq) (Lsyl anl (Lsyl anr anr)))))
						(let*
							((INNER (list 'iand (list 'iand (list 'mEqTrd HE (list 'opsSym (up3 thr1))) (list 'mpbird (list 'sylc 'bkS_wCellCong '(Lsyl anl anr) (up3 (list 'Lsyl '(bi1i mSetEq) I1VI))) (list 'mpbird (list 'Lsyl 'bkS_updSame (up3 (hs 9))) '(Lsyl anl (Lsyl anr anr))))) (list 'iand (list 'iand (list 'mEqTrd YE (list 'opsSym (up3 ter1))) (list 'mpbird '(sylc ir_valCong anl (Lsyl anl (Lsyl anr anr))) (up3 (hs 8)))) (list 'mpbird (list 'bkS_frdD (list 'Lsyl 'bkL_caCong (list 'Taddeq2d (list 'Taddeqd (list 'Lsyl 'Tmuleq1 (up3 R1R)) (up3 I1VI)))) (list 'mEqTrd '(Lsyl bkS_fencCong (Lsyl (bi2i mSetEq) anl)) (list 'Lsyl 'bkS_fencCongX XE))) (list 'Lsyl 'bk_wrRd (up3 (hs 10))))))))
							(let*
								((SAME (list '!! 'put 'x8 (list 'exp (list '!! 'put 'h8 (list 'exp (list '!! 'put 'y8 (list 'exp INNER))))))) (ho (lambda (k) (sUp 3 (sH 10 k)))) (ht (lambda (k) (sUp 4 (sH 10 k)))) (hu (lambda (k) (sUp 5 (sH 10 k)))) (wbr1t '(Lsyl anr (Lsyl anl (Lsyl anl anl)))) (wbi1t '(Lsyl anr (Lsyl anl anl))))
								(let* ((NOTP (list 'mtd '(Lsyl anr anl) (list 'exp (list 'iand (list 'Lmpd (list 'mEqTrd '(opsSym (Lsyl anll (Lsyl anr anl))) (list 'mEqTrd '(Lsyl (bi2i mSetEq) (Lsyl anl anr)) (list 'opsSym (hu 4)))) (list 'Lmpd (hu 3) (list 'Lsyl 'eal (list 'Lsyl 'anrl (list 'Lmpd (list 'Lsyl wbr1t 'anl) (list 'Lsyl 'eal (sTB (hu 1)))))))) '(Lsyl (bi2i mSetEq) (Lsyl anr anr)))))) (nr1 (list 'Lsyl 'indNatCv (list 'Lsyl 'anl wbr1t))) (ni1 (list 'Lsyl 'indNatCv (list 'Lsyl 'anl wbi1t))) (nr (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (ht 3))))) (let* ((nX1 (list 'sylc 'pAddNat (list 'sylc 'pMulNat nr1 '(La1i pTheNat)) ni1)) (nXw (list 'sylc 'pAddNat (list 'sylc 'pMulNat nr '(La1i pTheNat)) (ht 7)))) (let* ((nC1 (list 'sylc 'pAddNat '(La1i tu40) nX1)) (nCw (list 'sylc 'pAddNat '(La1i tu40) nXw)) (u1 (lambda (p) (sUp 1 p)))) (let* ((EQc (list 'exp (list 'sylc 'absurd (u1 '(Lsyl anr anl)) (sApp 'bkS_fcellInj '(La1i pTheNat) (u1 (list 'Lsyl 'anl wbr1t)) (u1 (list 'Lsyl 'anl (ht 3))) (u1 ni1) (u1 (ht 7)) (u1 (list 'Lsyl 'anr wbi1t)) (u1 (ht 6)) (list 'wrLe_cancelD (u1 nX1) (u1 nXw) '(La1i tu40) 'anr))))) (LTc (list 'exp (sApp 'bkS_fkeepLo (u1 (ht 1)) (u1 (ht 10)) (u1 nCw) (u1 nC1) 'anr '(Lsyl anrr (Lsyl anr anl))))) (GTc (list 'exp (sApp 'bkS_fkeepHi (u1 (ht 1)) (u1 (ht 10)) (u1 nCw) (u1 nC1) 'anr '(Lsyl anrr (Lsyl anr anl)))))) (let* ((TR (list 'iand (list 'iand '(Lsyl anll anr) (list 'mpbird (sApp 'bkS_cellOff (ht 9) NOTP) '(Lsyl anlr anr))) (list 'iand '(Lsyl anrl anr) (list 'Lmpd (list 'sylc 'bkS_Ttri nCw nC1) (list 'eord (list 'eord EQc LTc) GTc)))))) (let* ((OTHER (list 'Lmpd (list 'Lmpd '(Lsyl anr anl) (list 'Lmpd '(Lsyl anr (Lsyl anl anl)) (list 'Lsyl 'eal (list 'Lsyl 'eal (ho 2))))) (list '!! 'eximd 'x8 (list '!! 'eximd 'h8 (list '!! 'eximd 'y8 (list 'exp TR))))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20) (sExps 10 (list '!! 'iald 'r1 (list '!! 'iald 'i1 (list 'exp (list 'exp (list 'casesd (list 'exp SAME) (list 'exp OTHER))))))))))))))))))))
		# The source step of a `set` to the updated world `d`
		(theorem F bkS_foutCs ((L class) (s s2 s3 set))
			#"s2 =s s3 -> bkS_foutIff L s s3 -> bkS_foutIff L s s2"
			'(exp @ mpbird (!! aleqd aux1 @ bieq2d @ Lsyl bkS_soutCong anl) anr))
		(theorem F bkS_fsetStep ((L T class) (g w s e x y z k vt vi vz d set) (bound u set))
			#"ir_look g x vt -> ir_look g y vi -> ir_look g z vz -> wW word_V c64 vi -> ir_val word_V (bk_prog L) e vz -> E. u (table_cell w vt vi u /\ ir_val word_V (bk_prog L) e u) -> table_update w vt vi vz d -> T = ir_eff (ir_eSet e) (ir_l3 x y z) k -> bkS_fstep L T g w s k g d"
			(mm1-proof
				(let* ((g (lambda (k) (list 'Lsyl (sH 8 k) (sH 5 1)))))
					(let*
						((SS
								(sApp 'bkS_srcSet (sH 5 2) (sH 5 3) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (list 'mEqTrd (sH 5 4) (g 8)) (sH 5 5))))
						(with-dummies (aux1)
							(sExps 8
								(list '!! 'iald 'z9 (list '!! 'iald 'n9 (list '!! 'iald 't9 (sExps 5 (list 'Lmpd SS (sElim '(d1 s3) (list '!! 'put 's2 (list 'exp (list 'iand (list 'mpbird '(Lsyl sem_stCs anl) (list 'mpbid (list 'Lsyl 'sem_stCw (list 'sylc 'bkS_bupdFun '(Lsyl anll (Lsyl anr anr)) (list 'Lsyl (g 7) '(Lsyl anl anr)))) '(Lsyl anlr (Lsyl anr anr)))) '(sylc bkS_foutCs anl (Lsyl anr (Lsyl anr anr))))))))))))))))))
		(theorem F bkS_fwrCongA ((m A B X m2 class)) #"A = B -> (a64_wr m A X m2 <-> a64_wr m B X m2)"
			'(aneqd (aneq2d (bkS_frdD Lid (La1i mEqId)))
				(!! aleqd aux1 @ imeq2d @ imeq1d @ oreqd (Lsyl ordLtCongR (Lsyl x_offsetCong Lid))
					(noteqd @ Lsyl ordLtCongR @ Lsyl Taddeq1 @ Lsyl x_offsetCong Lid))))
		(theorem F bkS_fvalIr ((L D class) (y0 v set)) #"bk_val L D y0 v -> ir_val word_V (bk_prog L) y0 v"
			(with-dummies (aux1 aux2 aux3)
				(list 'Lmpd 'anl
					(sElim '(y8 x8)
						'(mpbid
							(sylc ir_valCong (Lsyl (bi1i mSetEq) (Lsyl anll anr))
								(Lsyl (bi1i mSetEq) (Lsyl anlr anr))) (Lsyl anr anr))))))
		# The node after an effect, and the frame there
		(theorem F bkS_fnextEff ((L J class) (M T e x y z k set))
			#"word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> bk_node L J M T = ir_eff (ir_eSet e) (ir_l3 x y z) k -> bk_node L J (bk_fwM M T) (bk_fwT T) = k"
			(mm1-proof
				(let* ((h (lambda (k) (sUp 2 (sH 3 k)))))
					(let*
						((nM (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (h 1))))
							(nT (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (h 2))))
							(nd9
								(list 'mEqTrd (h 3) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq '(opsSym (Lsyl anr anl)) (list 'sylc 'ir_pairEq '(opsSym anr) '(La1i mEqId)))))))
						(let* ((u (lambda (p) (sUp 1 p))))
							(let*
								((Z (list 'mEqTrd '(Lsyl bkS_nCongM (Lsyl wr_iteT anr)) (list 'mEqTrd '(Lsyl bkS_nCongT (Lsyl wr_iteT anr)) (sApp 'bkS_nodeNextS (u nM) (list 'orrd (list 'mEqTrd '(Lsyl bkS_nCongT (Lsyl Teqcom anr)) (u nd9))))))) (NZ (list 'mEqTrd '(Lsyl bkS_nCongM (Lsyl wr_iteF anr)) (list 'mEqTrd '(Lsyl bkS_nCongT (Lsyl wr_iteF anr)) (sApp 'bkS_nodeNextT (u nM) (u nT) (list 'orrd (u nd9)))))))
								(refine (sExps 3 (list 'Lmpd '(La1i (ir_pairIsSet ir_catS1 ir_setIsSet)) (sElim '(f9) (list 'Lmpd '(La1i (ir_pairIsSet ir_setIsSet (ir_pairIsSet ir_setIsSet (ir_pairIsSet ir_setIsSet ir_czIsSet)))) (sElim '(a9) (list 'casesd (list 'exp Z) (list 'exp NZ))))))))))))))
		(theorem F bkS_fframeEff ((L D J class) (M T g m m2 set) (C X class))
			#"bk_src L D -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> ~ bk_isOp (bk_node L J M T) -> bk_frame L D J M T g m -> a64_wr m (bk_ca L C) X m2 -> pNat C -> ~ paLT C (bk_en L J M T) -> bk_frame L D J (bk_fwM M T) (bk_fwT T) g m2"
			(mm1-proof
				(let* ((h (lambda (k) (sUp 1 (sH 8 k)))))
					(let*
						((nM (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (h 2))))
							(nT (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (h 3))))
							(F2 (sApp 'bkS_frameWr (h 1) (h 6) (h 7) (h 8) (h 5))))
						(let*
							((no0 (list 'mpbid (list 'noteqd (list 'Lsyl 'bkS_nisOpCong '(Lsyl bkS_nCongT anr))) (h 4)))
								(up2 (lambda (p) (sUp 2 p))))
							(let*
								((Z (sApp 'bkS_frameKeep (list 'mEqTrd (list 'bkS_nenCongM '(Lsyl wr_iteT anr)) (list 'mEqTrd (list 'bkS_nenCongT '(Lsyl wr_iteT anr)) (list 'mEqTrd (sApp 'bkS_enKeepS nM no0) (list 'bkS_nenCongT '(Lsyl Teqcom anr))))) (list '!! 'iald 'N7 (list '!! 'iald 'Y7 (list 'exp (list 'exp (list 'mpbird (list 'bitrd (list 'Lsyl 'bkS_ftyCongM '(Lsyl wr_iteT (Lsyl anr anll))) (list 'Lsyl 'bkS_ftyCongT '(Lsyl wr_iteT (Lsyl anr anll)))) (sApp 'bkS_tyKeepS (up2 nM) (up2 no0) '(Lsyl anr anl) (list 'mpbid '(Lsyl bkS_ftyCongT (Lsyl anr anll)) 'anr))))))) F2)) (NZ (sApp 'bkS_frameKeep (list 'mEqTrd (list 'bkS_nenCongM '(Lsyl wr_iteF anr)) (list 'mEqTrd (list 'bkS_nenCongT '(Lsyl wr_iteF anr)) (sApp 'bkS_enKeepT nM nT (h 4)))) (list '!! 'iald 'N7 (list '!! 'iald 'Y7 (list 'exp (list 'exp (list 'mpbird (list 'bitrd (list 'Lsyl 'bkS_ftyCongM '(Lsyl wr_iteF (Lsyl anr anll))) (list 'Lsyl 'bkS_ftyCongT '(Lsyl wr_iteF (Lsyl anr anll)))) (sApp 'bkS_tyKeepT (up2 nM) (up2 nT) (up2 (h 4)) '(Lsyl anr anl) 'anr)))))) F2)))
								(refine (sExps 8 (list 'casesd (list 'exp Z) (list 'exp NZ))))))))))
		(theorem F bkS_fnotOpE ((X class) (e x y z k set))
			#"X = ir_eff (ir_eSet e) (ir_l3 x y z) k -> ~ bk_isOp X"
			(list 'Lmpd '(La1i (ir_pairIsSet ir_catS1 ir_setIsSet))
				(sElim '(f9)
					(list 'Lmpd
						'(La1i
							(ir_pairIsSet ir_setIsSet (ir_pairIsSet ir_setIsSet (ir_pairIsSet ir_setIsSet ir_czIsSet))))
						(sElim '(a9)
							(list 'Lsyl 'bkS_notOpEff (list 'mEqTrd '(Lsyl anl anl) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq '(opsSym (Lsyl anr anl)) (list 'sylc 'ir_pairEq '(opsSym anr) '(La1i mEqId)))))))))))
		# `bk_advSet` with the table, the stored value and the updated world given
		(theorem F bkS_fsetB
			((bound u set) (L D class) (c0 J M T g w s m e x y z k vt vi vz m2 d set) (bound r s2 set))
			#"bk_ok L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> bk_here L D c0 J M T g w s m -> bk_node L J M T = ir_eff (ir_eSet e) (ir_l3 x y z) k -> ir_look g x vt -> ir_look g y vi -> ir_look g z vz -> paLT vi (bk_ncell D) -> a64_wr m (bk_ca L (pAdd bk_fs (pAdd (pMul r (bk_ncell D)) vi))) (bk_enc L D e vz) m2 -> word_below (bk_nt D) r -> bk_th D r = vt -> bk_te D r = e -> ir_val word_V (bk_prog L) e vz -> wW word_V c64 vi -> pNat vi -> table_update w vt vi vz d -> E. u (table_cell w vt vi u /\ ir_val word_V (bk_prog L) e u) -> ~ paLT bk_fs (bk_en L J M T) -> E. s2 bk_here L D c0 J (bk_fwM M T) (bk_fwT T) g d s2 m2"
			(mm1-proof
				(let* ((h (lambda (k) (sH 20 k))))
					(let*
						((nX
								(list 'sylc 'pAddNat (list 'sylc 'pMulNat (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (h 12))) '(La1i pTheNat)) (h 17))))
						(let*
							((SRC (sApp 'bkS_fnext (list 'Lsyl 'anl (h 5)) (sApp 'bkS_fsetStep (h 7) (h 8) (h 9) (h 16) (h 15) (h 19) (h 18) (h 6)) (sApp 'bkS_fnextEff (h 3) (h 4) (h 6))))
								(FR (sApp 'bkS_fframeEff (list 'Lsyl 'anl (h 1)) (h 3) (h 4) (list 'Lsyl 'bkS_fnotOpE (h 6)) (list 'Lsyl 'anrl (h 5)) (h 11) (list 'sylc 'pAddNat '(La1i tu40) nX) (sApp 'bkS_fgeFs '(La1i tu40) nX (h 20))))
								(WD (sApp 'bkS_fworldSet (list 'Lsyl 'anl (h 1)) (list 'Lsyl 'anrr (h 5)) (h 12) (h 13) (h 14) (h 10) (h 17) (h 15) (h 18) (h 11))))
							(with-dummies (aux1 aux2 aux3)
								(sExps 20 (list 'Lmpd SRC (list '!! 'eximd 's2 (list 'exp (list 'iand 'anr (list 'iand (list 'Lsyl FR 'anl) (list 'Lsyl WD 'anl)))))))))))))
		# Straight-line `set`: the stored cell gives the position at the next node with the updated world
		(theorem F pub bk_advSet ((L D class) (c0 J M T g w s m e x y z k vt vi vz m2 set) (bound w2 s2 set))
			#"bk_ok L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> bk_here L D c0 J M T g w s m -> bk_node L J M T = ir_eff (ir_eSet e) (ir_l3 x y z) k -> ir_look g x vt -> ir_look g y vi -> ir_look g z vz -> paLT vi (bk_ncell D) -> a64_wr m (bk_ca L (pAdd bk_fs (pAdd (pMul (bk_tix D vt) (bk_ncell D)) vi))) (bk_enc L D e vz) m2 -> E. w2 E. s2 bk_here L D c0 J (bk_fwM M T) (bk_fwT T) g w2 s2 m2"
			(mm1-proof
				(let* ((h (lambda (k) (sH 11 k))) (g (lambda (k) (sUp 5 (sH 11 k)))))
					(let* ((ARGS (sApp 'bkS_fsetA (list 'Lsyl 'anl (h 1)) (h 2) (h 3) (h 4) (h 6))))
						(let*
							((aX (list 'Lsyl 'anl ARGS)) (aY (list 'Lsyl 'anrl ARGS))
								(aZ (list 'Lsyl 'anrr ARGS)) (wbr '(Lsyl anl anr)) (thr '(Lsyl anrl anr))
								(ter '(Lsyl anrr anr)))
							(let*
								((CELL (sApp 'bkS_fsetCell (sUp 2 (list 'Lsyl 'anl (h 1))) (sUp 2 (list 'Lsyl 'anrr (h 5))) (sUp 1 wbr) (sUp 1 thr) (sUp 1 ter) (sUp 2 (h 10)))) (WVI (sApp 'bkS_fwordArg (g 5) (sUp 5 aY) (g 8))) (TIX (sApp 'bkS_ftix (list 'Lsyl 'anl (g 1)) (sUp 4 wbr) (sUp 4 thr))))
								(let* ((IVZ (list 'mpbid (list 'sylc 'ir_valCong '(La1i eqid) (list 'sylc 'ir_lookFun (list 'Lsyl 'anl (sUp 3 'anr)) (g 9))) (list 'Lsyl 'bkS_fvalIr (list 'Lsyl 'anrl (sUp 3 'anr))))) (WR (list 'mpbid (list 'Lsyl 'bkS_fwrCongA (list 'Lsyl 'bkL_caCong (list 'Taddeq2d (list 'Taddeqd (list 'Lsyl 'Tmuleq1 TIX) '(La1i mEqId))))) (g 11)))) (let* ((FSETB (sApp 'bkS_fsetB (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7) (g 8) (g 9) (g 10) WR (sUp 4 wbr) (sUp 4 thr) (sUp 4 ter) IVZ (list 'Lsyl '(bi2i word_W64) WVI) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl WVI)) 'anr (sUp 3 CELL) (sApp 'bkS_fenTab (list 'Lsyl 'anl (g 1)) (g 2) (g 3) (g 4) (sUp 5 aX))))) (with-dummies (aux1) (sExps 11 (list 'Lmpd (sApp 'bkS_fgetH (h 5) aX (h 7)) (sElim '(r) (list 'Lmpd (sApp 'bk_hereArg (sUp 1 (h 5)) (sUp 1 aZ)) (sElim '(v9) (list 'Lmpd CELL (sElim '(u9) (list 'Lmpd '(Lsyl anl anr) (sElim '(t9) (list 'Lmpd (list 'Lsyl '(! table_updateExists t9 d9 w vt vi vz) '(Lsyl anl anr)) (sElim '(d9) (list '!! 'put 'w2 (list 'exp (list 'Lmpd (list 'Lsyl FSETB 'anr) (list '!! 'eximd 's2 (list 'exp '(mpbird (Lsyl bkSc_hereCw (Lsyl anl anl)) anr))))))))))))))))))))))))))
		# An entry whose first `K` cells are values of the types in `S`, followed by the world cell, is typed by `S`
		(def F local bkS_fTyH1 ((P class) (e S set) (K class) (dummy i t x set)) wff
			#"A. i (word_below K i -> E. x E. t ((bk_nth e i x /\ bk_nth S i t) /\ ir_val word_V P t x))")
		(def F local bkS_fTyH2 ((e w set) (K class) (dummy l n set)) wff
			#"E. l E. n (bk_drop e K l /\ (zOp w n l /\ zEmpty n))")
		(def F local bkS_fTyP ((P class) (e S set) (K N class) (dummy j l m set)) wff
			#"A. j (finiteNat j -> pAdd j N = K -> A. l A. m (bk_drop e j l -> bk_drop S j m -> ir_typed word_V P l m))")
		(theorem F bkS_fTyPCong ((P class) (e S set) (K N N2 class))
			#"N = N2 -> (bkS_fTyP P e S K N <-> bkS_fTyP P e S K N2)"
			(with-dummies (aux1 aux2 aux3) '(aleqd @ imeq2d @ imeq1d @ Lsyl Teqeq1 @ Lsyl Taddeq2 Lid)))
		(theorem F bkS_fTyP0 ((P class) (e S w set) (K class))
			#"(bkS_fTyH1 P e S K /\ bkS_fTyH2 e w K) /\ bk_list S K -> bkS_fTyP P e S K mz"
			(mm1-proof
				(let* ((fj (sUp 3 'anr)) (jeq (sUp 2 'anr)) (dl (sUp 1 'anr)) (dm 'anr))
					(let* ((JK (list 'mEqTrd (list 'opsSym (list 'Dadd02 (list 'Lsyl 'indNatCv fj))) jeq)))
						(let*
							((dlK (list 'mpbid (list 'Lsyl 'bkS_LdropCongJ (sUp 2 JK)) (sUp 2 dl)))
								(dmK (list 'mpbid (list 'Lsyl 'bkS_LdropCongJ (sUp 2 JK)) (sUp 2 dm)))
								(q2 (lambda (p) (list 'Lsyl p '(Lsyl anr anr)))))
							(let*
								((ll0 (list 'sylc 'bkS_dropFun dlK '(Lsyl anl (Lsyl anr anl)))) (mm1 (list 'sylc 'bkS_dropFun dmK '(Lsyl anl anr))))
								(let* ((FIN (list 'mpbird (list 'Lsyl 'ir_typedEnd (list 'mpbird (list 'Lsyl 'emptyCong (list 'Lsyl '(bi1i mSetEq) mm1)) '(Lsyl anr anr))) (list '!! 'put 's8 (list 'exp (list '!! 'put 'n8 (list 'exp (list 'iand (list 'mpbird '(Lsyl emptyCong anl) (q2 '(Lsyl anrr (Lsyl anr anl)))) (list 'mpbird (list 'bitrd '(Lsyl opCongA (Lsyl anl anr)) (list 'bitrd '(Lsyl opCongB anl) (list 'Lsyl 'opCongP (q2 (list 'Lsyl '(bi1i mSetEq) ll0))))) (q2 '(Lsyl anrl (Lsyl anr anl)))))))))))) (refine (list '!! 'iald 'j (list 'exp (list 'exp (list '!! 'iald 'l (list '!! 'iald 'm (list 'exp (list 'exp (list 'Lmpd (sUp 4 'anlr) (sElim '(l0 n0) (list 'Lmpd (list 'Lsyl 'anr (sUp 5 'anr)) (sElim '(l1) FIN)))))))))))))))))))
		(theorem F bkS_fTyPS ((P class) (e S w set) (K class) (bound y set))
			#"((bkS_fTyH1 P e S K /\ bkS_fTyH2 e w K) /\ bk_list S K) /\ pNat y -> bkS_fTyP P e S K y -> bkS_fTyP P e S K (ms y)"
			(mm1-proof
				(let*
					((dm 'anr) (dl (sUp 1 'anr)) (jeq (sUp 2 'anr)) (fj (sUp 3 'anr)) (Py (sUp 4 'anr))
						(ny (sUp 5 'anr)) (H1 (sUp 6 'anll)) (u (lambda (p) (sUp 1 p))))
					(let* ((nj (list 'Lsyl 'indNatCv fj)))
						(let*
							((A (list 'Lmpd (list 'sylc 'bkL_addLe nj ny) (list 'eord (list 'exp (list 'bkS_Tsyl3 'ordTrans (u nj) 'anr (list 'Lsyl 'ordLtSuccSelf (list 'sylc 'pAddNat (u nj) (u ny))))) (list 'exp (list 'mpbird '(Lsyl ordLtCongR (Lsyl Tsuceq (opsSym anr))) (list 'Lsyl 'ordLtSuccSelf (u nj))))))))
							(let*
								((WBj (list 'iand fj (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'mEqTrd (list 'opsSym jeq) (list 'DaddS2 nj ny))) A))) (B1 (sUp 3 'anr)) (B2 (sUp 2 'anr)) (B3 (sUp 1 'anr)) (zs 'anr) (v4 (lambda (p) (sUp 4 p))))
								(let* ((ll2 (list 'sylc 'bkS_dropFun (v4 dl) (list 'Lsyl 'anll B2))) (mm2 (list 'sylc 'bkS_dropFun (v4 dm) (list 'Lsyl 'anll B3))) (dr2 (list 'mpbird (list 'Lsyl 'bkS_LdropSuccS zs) (list 'Lsyl '(!! iex l2) (list 'iand (list 'Lsyl 'anll B2) (list 'Lsyl '(!! iex x2) (list 'Lsyl 'anr B2)))))) (dq2 (list 'mpbird (list 'Lsyl 'bkS_LdropSuccS zs) (list 'Lsyl '(!! iex m2) (list 'iand (list 'Lsyl 'anll B3) (list 'Lsyl '(!! iex t2) (list 'Lsyl 'anr B3)))))) (seq (list 'mEqTrd (list 'Lsyl 'Taddeq1 (list 'Lsyl 'mSuccBridge zs)) (list 'mEqTrd (list 'DaddS1 (v4 nj) (v4 ny)) (list 'mEqTrd (list 'opsSym (list 'DaddS2 (v4 nj) (v4 ny))) (v4 jeq)))))) (let* ((IH (list 'Lmpd dq2 (list 'Lmpd dr2 (list 'Lsyl 'eal (list 'Lsyl 'eal (list 'Lmpd seq (list 'Lmpd (list 'sylc 'finiteStep (v4 fj) zs) (list 'Lsyl 'eal (v4 Py))))))))) (ZX (list 'mpbird (list 'Lsyl 'opCongP (list 'Lsyl '(bi1i mSetEq) ll2)) (list 'Lsyl 'anr B2))) (ZT (list 'mpbird (list 'Lsyl 'opCongP (list 'Lsyl '(bi1i mSetEq) mm2)) (list 'Lsyl 'anr B3))) (VAL (list 'mpbird (list 'sylc 'ir_valCong (list 'Lsyl '(bi1i mSetEq) (list 'Lsyl 'anlr B3)) (list 'Lsyl '(bi1i mSetEq) (list 'Lsyl 'anlr B2))) (list 'Lsyl 'anr B1)))) (let* ((S4 (list 'mpbird (list 'sylc 'ir_typedCons ZX ZT) (list 'iand VAL IH)))) (refine (list 'exp (list '!! 'iald 'j (list 'exp (list 'exp (list '!! 'iald 'l (list '!! 'iald 'm (list 'exp (list 'exp (list 'Lmpd (list 'Lmpd WBj (list 'Lsyl 'eal H1)) (sElim '(x1 t1) (list 'Lmpd '(Lsyl anll anr) (sElim '(l2 r2 x2) (list 'Lmpd (list 'Lsyl 'anlr (sUp 1 'anr)) (sElim '(m2 q2 t2) (list 'Lmpd '(La1i (! successorExists j s9)) (sElim '(s9) S4))))))))))))))))))))))))))
		(theorem F bkS_ftyped ((P class) (e S w set) (K class))
			#"bkS_fTyH1 P e S K -> bkS_fTyH2 e w K -> bk_list S K -> ir_typed word_V P e S"
			(mm1-proof
				(let* ((zb (sUp 2 'anr)) (G '(Lsyl anl (Lsyl anl anl))) (nK (sUp 3 '(Lsyl anl anr))))
					(let* ((z0eq (list 'Lsyl 'anr zb)))
						(let*
							((IND (list 'Lmpd nK (list 'Lsyl '(!! interpIndD x y bkS_fTyPCong bkS_fTyPCong bkS_fTyPCong bkS_fTyPCong bkS_fTyP0 bkS_fTyPS) G)))
								(D (lambda (c) (list 'mpbird (list 'Lsyl 'bkS_LdropCong c) (list 'mpbird (list 'Lsyl 'bkS_LdropCongJ z0eq) '(mpbird (La1i bkS_dropZero) (La1i mEqId)))))))
							(with-dummies (aux1 aux2)
								(sExps 3 (list 'Lmpd '(La1i pZeroNat) (sElim '(z0) (list 'Lmpd '(La1i (! bkS_Lcp e e8)) (sElim '(e8) (list 'Lmpd '(La1i (! bkS_Lcp S s8)) (sElim '(s8) (list 'mpbid '(sylc ir_typedCong (Lsyl anr anl) anr) (list 'Lmpd (D 'anr) (list 'Lmpd (D '(Lsyl anr anl)) (list 'Lsyl 'eal (list 'Lsyl 'eal (list 'Lmpd (list 'mEqTrd (list 'Lsyl 'Taddeq1 z0eq) (list 'Dadd01 nK)) (list 'Lmpd (list 'Lsyl 'anl zb) (list 'Lsyl 'eal IND)))))))))))))))))))))
		# `bk_fst X` is a set (sNode `bkS_TsndSet`)
		(theorem F bkS_ffstIs ((X class) (bound x a b set)) #"x = X /\ zOp a b x -> bk_fst X = a"
			'(!! iald z @ syl6bbr mMember @ ibid
				(syl5 (bi1i @ !! mBeta w @ !! exeqd x2 @ !! exeqd a2 @ !! exeqd b2 @ aneq2d elemEq) @
					Lcom12 @ !! eex x2 @ !! eex a2 @ !! eex b2 @ Lcom12 @ exp @ mpbid
					(Lsyl memREq @ anld @ sylc opInject
						(mpbid
							(Lsyl opOut @ Lsyl (bi1i mSetEq) @ mEqTrd (Lsyl anll anr) (opsSym @ Lsyl anl anl))
							(Lsyl anlr anr)) (Lsyl anr anl)) (Lsyl anr anr))
				(syl6 (bi2i @ !! mBeta w @ !! exeqd x @ !! exeqd a @ !! exeqd b @ aneq2d elemEq) @ exp @
					Lsyl (!! iex x) @ Lsyl (!! iex a) @ Lsyl (!! iex b) @ iand anl anr)))
		(theorem F bkS_ffstNone ((X class) (bound x a b set))
			#"~ E. x E. a E. b (x = X /\ zOp a b x) -> bk_fst X = mz"
			'(!! iald z @ binthd
				(ax_mp
					(Lsyl (!! eximi x @ !! eximi a @ !! eximi b anl)
						(bi1i @ !! mBeta w @ !! exeqd x @ !! exeqd a @ !! exeqd b @ aneq2d elemEq)) con3)
				(La1i bkS_TnoMz)))
		(theorem F bkS_ffstSet ((X class) (bound y set)) #"E. y y = bk_fst X"
			'(cases
				(!! eex x @ !! eex a @ !! eex b @ !! put y @ exp @ mEqTrd (Lsyl (bi2i mSetEq) anl)
					(opsSym @ Lsyl bkS_ffstIs anr))
				(!! opsUseZero e @ !! put y @ exp @ mEqTrd (Lsyl (bi2i mSetEq) anl) @ mEqTrd
					(Lsyl mZeroBridge anrr) (opsSym @ Lsyl bkS_ffstNone anrl))))
		# The world of `bk_init` is in the tables of the loaded image
		(def F local bkS_fiTab ((D class) (w set) (dummy h i r x set)) wff
			#"A. r A. i A. h A. x (word_below (bk_nt D) r -> word_below (bk_ncell D) i -> h = bk_th D r -> bk_nth (bk_tc D r) i x -> table_cell w h i x)")
		(theorem F bkS_fiWorld ((L D class) (w m set))
			#"bk_ok L D -> bkS_fiTab D w -> m = bk_image L D -> bk_world L D w m"
			(mm1-proof
				(let* ((fP (lambda (p) (list 'Lsyl p '(Lsyl anr (Lsyl anr anr))))))
					(let*
						((cF (lambda (p) (fP (sUp 2 p)))) (ok (sUp 2 'anll)) (tab (sUp 2 'anlr))
							(meq (sUp 2 'anr)) (wbr '(Lsyl anr anl)) (wbi 'anr))
						(let*
							((src (list 'Lsyl 'anl ok)) (nr (list 'Lsyl 'indNatCv (list 'Lsyl 'anl wbr)))
								(ni (list 'Lsyl 'indNatCv (list 'Lsyl 'anl wbi))))
							(let*
								((CELLS (list 'Lmpd wbi (list 'Lsyl 'eal (list 'Lsyl 'anrr (list 'Lmpd wbr (list 'Lsyl 'eal (sTB src))))))) (nX (list 'sylc 'pAddNat (list 'sylc 'pMulNat nr '(La1i pTheNat)) ni)) (NTHx1 '(Lsyl anll (Lsyl anr anl))) (IVAL '(Lsyl anr (Lsyl anr anl))) (X8 '(Lsyl (bi2i mSetEq) (Lsyl anl (Lsyl anr anr)))))
								(let* ((H8 (list 'mEqTrd '(Lsyl (bi2i mSetEq) (Lsyl anl anr)) (fP 'anr))) (Y8 (list 'mEqTrd '(Lsyl (bi2i mSetEq) anl) (fP '(Lsyl anlr (Lsyl anr anl))))) (LTC (sApp 'wrW_ltAddL nX '(La1i tu40) (sApp 'bkS_fcellLt '(La1i pTheNat) (list 'Lsyl 'anl wbr) (list 'Lsyl 'anr wbr) ni (list 'Lsyl 'anr wbi))))) (let* ((CELL (list 'Lmpd (list 'mpbird (list 'Lsyl 'bkS_LnthCongX X8) (fP NTHx1)) (list 'Lmpd H8 (list 'Lmpd (cF wbi) (list 'Lmpd (cF wbr) (list 'Lsyl 'eal (list 'Lsyl 'eal (list 'Lsyl 'eal (list 'Lsyl 'eal (cF tab)))))))))) (ENC (list 'mEqTrd (sApp 'bkS_fdvTb (cF src) (cF wbr) (cF wbi) (fP NTHx1)) (list 'opsSym (list 'mEqTrd (list 'Lsyl 'bkS_fencCong Y8) (list 'Lsyl 'bkS_fencCongX X8)))))) (let* ((RD (list 'mpbird (list 'bitrd (list 'Lsyl 'bkSc_k_a64_rd_0 (cF meq)) (list 'bkS_frdD '(La1i mEqId) (list 'opsSym ENC))) (sApp 'bk_imageCell (cF ok) (cF (list 'sylc 'pAddNat '(La1i tu40) nX)) (cF LTC))))) (let* ((INNER (list 'iand (list 'iand H8 CELL) (list 'iand (list 'iand Y8 (list 'mpbird '(sylc ir_valCong anl (Lsyl anl (Lsyl anr anr))) (fP IVAL))) RD)))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (sExps 3 (list '!! 'iald 'r (list '!! 'iald 'i (list 'exp (list 'exp (list 'Lmpd CELLS (sElim '(x1 t1) (list 'Lmpd '(La1i bkS_ffstSet) (sElim '(h1) (list '!! 'put 'x8 (list 'exp (list '!! 'put 'h8 (list 'exp (list '!! 'put 'y8 (list 'exp INNER))))))))))))))))))))))))))
		# The frame of block 0 in the loaded image
		(def F local bkS_fiEnt ((L D class) (e set) (dummy i x set)) wff
			#"A. i (word_below (bk_k L mz) i -> E. x (bk_nth (bk_dp D) i x /\ bk_nth e i x))")
		(theorem F bkS_fiFrame ((L D class) (e m set))
			#"bk_ok L D -> bkS_fiEnt L D e -> m = bk_image L D -> bk_frame L D mz mz mz e m"
			(mm1-proof
				(let*
					((ok '(Lsyl anll anl)) (ent '(Lsyl anlr anl)) (meq '(Lsyl anr anl))
						(F% (lambda (p) (sUp 3 p))) (wbk '(mpbid (La1i (ax_mp bkS_enStart xBelowBound)) anr)))
					(let* ((src (list 'Lsyl 'anl ok)) (ni (list 'Lsyl 'indNatCv (list 'Lsyl 'anl wbk))))
						(let* ((DO (lambda (s) (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anrr s))))))
							(let*
								((TY (list 'Lmpd wbk (list 'Lsyl 'eal (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anr (DO src))))))) (P (lambda (p) (list 'Lsyl p '(Lsyl anr anr)))) (Bx '(Lsyl anr (Lsyl anl anl))) (Bt '(Lsyl anr anl)) (X8 '(Lsyl (bi2i mSetEq) (Lsyl anl anr))) (Y8 '(Lsyl (bi2i mSetEq) anl)))
								(let* ((X21 (list 'sylc 'bkS_nthFun (list 'Lsyl 'anlr Bt) (list 'Lsyl 'anl Bx))) (NSIG (list 'Lsyl 'anll Bt)) (nS '(Lsyl indNatCv (Lsyl anl anr))) (SEQ '(Lsyl anl (Lsyl anr anr))) (LTS '(Lsyl anr (Lsyl anr anr)))) (let* ((ltSf (sApp 'bkS_fltLe nS '(La1i pTheNat) '(La1i tu40) LTS (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anr (DO (F% src)))))))) (X82 (list 'mEqTrd X8 (list 'opsSym (P X21))))) (let* ((CELLRD (sApp 'bk_imageCell (F% ok) nS (sApp 'wrW_ltAddR nS '(La1i (ax_mp pTheNat (ax_mp pTheNat pMulNat))) ltSf))) (DV (sApp 'bkS_fdvFr (F% src) nS SEQ NSIG (list 'Lsyl 'anlr Bt))) (ADDR (list 'mEqTrd '(Lsyl bkS_fxaCongN (La1i bkS_enStart)) (sApp 'bk_xaCell (F% ni) nS SEQ)))) (let* ((RD (list 'mpbird (list 'bitrd (list 'Lsyl 'bkSc_k_a64_rd_0 (P (F% meq))) (list 'bkS_frdD (P ADDR) (list 'opsSym (list 'mEqTrd (P DV) (list 'opsSym (list 'mEqTrd (list 'Lsyl 'bkS_fencCong Y8) (list 'Lsyl 'bkS_fencCongX X82))))))) (P CELLRD))) (NSIG8 (list 'mpbird (list 'Lsyl 'bkS_LnthCongX Y8) (P NSIG)))) (let* ((INNER (list 'iand (list 'iand (list 'mpbird (list 'Lsyl 'bkS_LnthCongX X8) (P (list 'Lsyl 'anr Bx))) (sApp 'bkS_tyParam (P (F% ni)) (P (F% (list 'Lsyl 'anr wbk))) NSIG8)) (list 'iand (sApp 'bkS_fvalVT (sApp 'bkS_fsig0VT (P (F% src)) (P (F% wbk)) NSIG8) (list 'mpbird (list 'sylc 'ir_valCong 'anl (list 'Lsyl '(bi1i mSetEq) X82)) (P (list 'Lsyl 'anr Bt)))) RD)))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20) (sExps 3 (list '!! 'iald 'i (list 'exp (list 'Lmpd (list 'Lmpd wbk (list 'Lsyl 'eal ent)) (sElim '(x1) (list 'Lmpd (sUp 1 TY) (sElim '(t1 x2) (list 'Lmpd (sApp 'bkS_fslot '(La1i pTheNat) (sUp 2 ni) (sUp 2 (list 'Lsyl 'anr wbk))) (sElim '(s9) (list '!! 'put 'x8 (list 'exp (list '!! 'put 'y8 (list 'exp INNER)))))))))))))))))))))))))
		# Block 0's signature and body as sets
		(theorem F bkS_flistCong ((A B N M class)) #"A = B -> N = M -> (bk_list A N <-> bk_list B M)"
			'(exp @ aneqd (Lsyl bNatCong anr)
				(!! exeqd aux1 @ aneq1d @ bitrd (Lsyl bkS_LdropCongL anl) (Lsyl bkS_LdropCongJ anr))))
		(theorem F bkS_fblk0 ((L D class) (bound s1 b1 set))
			#"bk_src L D -> E. s1 E. b1 ((bk_sig L mz = s1 /\ bk_body L mz = b1) /\ bk_list s1 (bk_k L mz))"
			(mm1-proof
				(let*
					((blk
							(sApp 'bkL_srcBlk 'anl
								(list 'iand '(Lsyl anl anr) '(mpbird (Lsyl word_ltCongL (Lsyl anr anr)) (Lsyl anr (Lsyl anl anl))))))
						(z0eq '(Lsyl anr (Lsyl anr anl))) (parts '(Lsyl bkS_fblockParts anr))
						(q (lambda (p) (list 'Lsyl p '(Lsyl anr anr)))))
					(let*
						((SIG
								(list 'mEqTrd (list 'Lsyl 'bkSc_k_bk_sig_1 (list 'opsSym z0eq)) (list 'Lsyl 'anrl parts)))
							(BOD
								(list 'mEqTrd (list 'Lsyl 'bkSc_k_bk_body_1 (list 'opsSym z0eq)) (list 'Lsyl 'anrr parts)))
							(LST
								(list 'mpbid (list 'sylc 'bkS_flistCong (list 'Lsyl 'anrl parts) (list 'Lsyl 'bkSc_k_bk_k_1 z0eq)) (list 'Lsyl 'anl (list 'Lsyl 'anr (list 'Lsyl 'anl (sUp 1 blk)))))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
							(list 'Lmpd '(La1i pZeroNat)
								(sElim '(z0) (list 'Lmpd (list 'Lsyl 'anll blk) (sElim '(v2 s2 b2) (list '!! 'put 's1 (list 'exp (list '!! 'put 'b1 (list 'exp (list 'iand (list 'iand (list 'mEqTrd (q SIG) '(opsSym (Lsyl (bi2i mSetEq) (Lsyl anl anr)))) (list 'mEqTrd (q BOD) '(opsSym (Lsyl (bi2i mSetEq) anl)))) (list 'mpbid (list 'sylc 'bkS_flistCong '(opsSym (Lsyl (bi2i mSetEq) (Lsyl anl anr))) '(La1i mEqId)) (q LST))))))))))))))))
		(theorem F bkS_fiH1 ((L D class) (e S set))
			#"bk_src L D -> bkS_fiEnt L D e -> bk_sig L mz = S -> bkS_fTyH1 (bk_prog L) e S (bk_k L mz)"
			(mm1-proof
				(let*
					((src '(Lsyl anll anl)) (ent '(Lsyl anlr anl)) (sigeq '(Lsyl anr anl))
						(p (lambda (q) (list 'Lsyl q '(Lsyl anr anr)))))
					(let*
						((TY
								(list 'Lmpd (sUp 1 'anr) (list 'Lsyl 'eal (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anr (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anrr (sUp 1 src))))))))))
							(X21 '(sylc bkS_nthFun (Lsyl anlr anr) (Lsyl anl (Lsyl anr anl)))))
						(let*
							((INNER (list 'iand (list 'iand (list 'mpbird (list 'Lsyl 'bkS_LnthCongX (list 'mEqTrd '(Lsyl (bi2i mSetEq) (Lsyl anl anr)) (p X21))) (p '(Lsyl anr (Lsyl anr anl)))) (list 'mpbird '(Lsyl bkS_LnthCongX (Lsyl (bi2i mSetEq) anl)) (list 'mpbid (list 'Lsyl 'bkS_LnthCongL (p (sUp 2 sigeq))) (p '(Lsyl anll anr))))) (list 'mpbird '(sylc ir_valCong anl (Lsyl anl anr)) (p '(Lsyl anr anr))))))
							(with-dummies (aux1 aux2 aux3 aux4)
								(sExps 3 (list '!! 'iald 'i (list 'exp (list 'Lmpd (list 'Lmpd 'anr (list 'Lsyl 'eal ent)) (sElim '(x1) (list 'Lmpd TY (sElim '(t1 x2) (list '!! 'put 'x8 (list 'exp (list '!! 'put 't8 (list 'exp INNER)))))))))))))))))
		# The world cell is the last cell of the entry
		(theorem F bkS_fiLast ((e w set) (K class)) #"pNat K -> bkS_fTyH2 e w K -> ir_last e w"
			(sExps 2
				(list 'Lmpd (sH 2 2)
					(sElim '(l9 n9)
						(sApp 'bkS_sdlGet (list 'Lsyl 'bkS_sdlInd (sUp 1 (sH 2 1))) '(Lsyl anl anr)
							'(Lsyl opNonEmpty (Lsyl anrl anr))
							(sApp 'bkS_slastI '(Lsyl anrl anr) '(Lsyl anrr anr) '(La1i bkS_reachRefl)))))))
		# The source position at the start
		(theorem F bkS_fiSrcAt ((L class) (c0 w set) (bound v e S b s set))
			#"v = bk_bv L mz -> zOp v e c0 -> bk_sig L mz = S -> ir_typed word_V (bk_prog L) e S -> bk_body L mz = b -> ir_start b e s -> ir_last e w -> bk_srcAt L c0 mz (bk_node L mz mz mz) e w s"
			(mm1-proof
				(let*
					((g7 (lambda (p) (list 'Lsyl p '(Lsyl anr (Lsyl anr anr))))) (h (lambda (k) (sH 7 k)))
						(E8 '(Lsyl anl (Lsyl anr anr))) (C8 '(Lsyl anl anr)) (S8 'anl))
					(let*
						((INN
								(list '!! 'put 't8 (list 'exp (list 'iand '(iand (Lsyl anl (Lsyl anr anr)) (Lsyl anrl (Lsyl anr anr))) (list 'iand (list 'mEqTrd '(Lsyl (bi2i mSetEq) anl) (list 'mEqTrd (list 'opsSym (list 'Lsyl (g7 (h 5)) '(Lsyl anl anr))) '(opsSym (La1i bkS_nodeStart)))) '(mpbird (Lsyl sem_stCb anl) (Lsyl anrr (Lsyl anr anr)))))))))
						(let*
							((BODY (list 'iand (list 'iand (list 'iand (g7 (h 1)) (list 'mpbird (list 'bitrd (list 'Lsyl 'opCongB E8) (list 'Lsyl 'opCongP C8)) (g7 (h 2)))) (list 'mpbird (list 'Lsyl 'reachCongR C8) '(La1i bkS_reachRefl))) (list 'iand (list 'iand (list 'iand (list 'opsSym (g7 (h 3))) (list 'mpbird (list 'sylc 'ir_typedCong E8 '(La1i eqid)) (g7 (h 4)))) (list 'iand (list 'opsSym (g7 (h 5))) (list 'mpbird (list 'bitrd (list 'sylc 'bkS_sstartCong '(La1i eqid) E8) (list 'Lsyl 'bkS_sstartCongS S8)) (g7 (h 6))))) (list 'iand (list 'Lmpd (g7 (sApp 'bkS_startState (h 6) (h 7))) (list '!! 'eximd 'z (list '!! 'eximd 'n (list 'exp INN)))) (list '!! 'iald 'o (list 'exp (list 'mpbird '(Lsyl bkS_soutCong (Lsyl anl anl)) 'anr))))))))
							(refine
								(sExps 7 (list 'Lsyl '(!! iex v) (list '!! 'put 'e8 (list 'exp (list '!! 'put 'c8 (list 'exp (list 'Lsyl '(!! iex S) (list 'Lsyl '(!! iex b) (list '!! 'put 's8 (list 'exp BODY))))))))))))))))
		# The start: block 0, node 0 with the loaded image
		(theorem F pub bk_hereInit ((L D class) (c0 w m set) (bound g s set))
			#"bk_ok L D -> bk_init L D c0 w -> m = bk_image L D -> E. g E. s bk_here L D c0 mz mz mz g w s m"
			(mm1-proof
				(let*
					((h3 (lambda (k) (sUp 3 (sH 3 k)))) (B1 '(Lsyl anr (Lsyl anl anl))) (B2 '(Lsyl anr anl))
						(q (lambda (p) (list 'Lsyl p '(Lsyl anr anr)))))
					(let*
						((src (list 'Lsyl 'anl (h3 1))) (ENT (list 'Lsyl 'anl (list 'Lsyl 'anr B1)))
							(H2 (list 'Lsyl 'anr (list 'Lsyl 'anr B1))) (nK '(La1i pTheNat)))
						(let*
							((LAST (sApp 'bkS_fiLast nK H2))
								(TYPED (sApp 'bkS_ftyped (sApp 'bkS_fiH1 src ENT (list 'Lsyl 'anll B2)) H2 (list 'Lsyl 'anr B2))))
							(let*
								((HERE (list 'iand (sApp 'bkS_fiSrcAt (list 'Lsyl 'anlr B1) (list 'Lsyl 'anll B1) (list 'Lsyl 'anll B2) TYPED (list 'Lsyl 'anlr B2) 'anr LAST) (list 'iand (sApp 'bkS_fiFrame (h3 1) ENT (h3 3)) (sApp 'bkS_fiWorld (h3 1) (list 'Lsyl 'anr (h3 2)) (h3 3))))))
								(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16) (sExps 3 (list 'Lmpd (list 'Lsyl 'anl (sH 3 2)) (sElim '(v1 e1) (list 'Lmpd (sApp 'bkS_fblk0 (list 'Lsyl 'anl (sUp 1 (sH 3 1)))) (sElim '(s1 b1) (list 'Lmpd (list 'Lsyl 'bkS_startExists (sApp 'bkS_fiLast nK '(Lsyl anr (Lsyl anr (Lsyl anr anl))))) (sElim '(s9) (list '!! 'put 'g (list 'exp (list '!! 'put 's (list 'exp (list 'mpbird (list 'bitrd '(Lsyl bkSc_hereCg (Lsyl anl anr)) '(Lsyl bkSc_hereCs anl)) (q HERE))))))))))))))))))))
		# Jump entry: the argument data of a supported jump, its target block and the source jump step
		(def F local bkS_jQ ((L J M T a s class) (dummy i t u y set)) wff
			#"(bk_list a (bk_len s) /\ ~ paLT bk_fs (pAdd (bk_en L J M T) (bk_len s))) /\ A. t A. i (word_below (bk_len s) t -> pAdd (pAdd i t) u1 = bk_len s -> E. y E. u ((bk_nth a t y /\ bk_nth s i u) /\ bk_arg L J M T y u))")
		(def F local bkS_jP ((L J M T x a class) (dummy s set)) wff
			#"E. s (bk_arg L J M T x (ir_tCode s) /\ bkS_jQ L J M T a s)")
		(def F local bkS_jRd ((L D S a class) (g m set) (dummy X t set)) wff
			#"A. t A. X (word_below (bk_len a) t -> bk_jarg L D S a g t X -> a64_rd m (bk_ca L t) X)")
		(theorem F bkS_jPCx ((L J M T a Xc Yc class))
			#"Xc = Yc -> (bkS_jP L J M T Xc a <-> bkS_jP L J M T Yc a)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (bkSc-cong bkSc-tab 'bkS_jP 4))))
		(theorem F bkS_jPCa ((L J M T x Xc Yc class))
			#"Xc = Yc -> (bkS_jP L J M T x Xc <-> bkS_jP L J M T x Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (bkSc-cong bkSc-tab 'bkS_jP 5))))
		(theorem F bkS_jQCs ((L J M T a Xc Yc class))
			#"Xc = Yc -> (bkS_jQ L J M T a Xc <-> bkS_jQ L J M T a Yc)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(bkSc-cong bkSc-tab 'bkS_jQ 5))))
		(theorem F bkS_jValC ((L D Y Xc Yc class)) #"Xc = Yc -> (bk_val L D Y Xc <-> bk_val L D Y Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (bkSc-cong bkSc-tab 'bk_val 3))))
		# `bk_hereArg` from the frame alone
		(theorem F bkS_jArgF ((L D J M T class) (g m x set) (Y class) (bound v set))
			#"bk_frame L D J M T g m -> bk_arg L J M T x Y -> E. v (ir_look g x v /\ (bk_val L D Y v /\ a64_rd m (bk_xa L (bk_en L J M T) x) (bk_enc L D Y v)))"
			(mm1-proof
				(let*
					((xe '(Lsyl anrl anl)) (tyY '(Lsyl anr (Lsyl anrr anl))) (nth '(Lsyl anll anr))
						(ty2 '(Lsyl anlr anr)) (val '(Lsyl anrl anr)) (rd '(Lsyl anrr anr)))
					(let* ((fin (sApp 'bkS_fltFin '(Lsyl anl (Lsyl anrr anl)) '(La1i bkS_enNat))))
						(let* ((nn (list 'Lsyl 'indNatCv fin)))
							(let* ((ye (sApp 'bkS_tyFun nn ty2 tyY)))
								(let* ((body (list 'iand (list 'mpbird (sApp 'bkS_lookNth nn xe) nth) (list 'iand (list 'mpbid (list 'Lsyl 'bkS_fvalCong ye) val) (list 'mpbid (list 'bkS_frdD (list 'Lsyl 'bkS_fxaCong (list 'opsSym xe)) (list 'Lsyl 'bkS_fencCong ye)) rd))))) (let* ((cfin (sApp 'bkS_fltFin '(Lsyl anl anrr) '(La1i bkS_enNat)))) (refine (sExps 2 (list 'Lmpd (sH 2 2) (sElim '(n) (list 'Lmpd (list 'Lmpd (list 'iand cfin '(Lsyl anl anrr)) (list 'Lsyl '(!! eal n) 'anll)) (list '!! 'eximd 'v (sElim '(y2) body)))))))))))))))
		(theorem F bkS_jArgFun ((L J M T X Y Y2 class)) #"bk_arg L J M T X Y -> bk_arg L J M T X Y2 -> Y = Y2"
			(mm1-proof
				(let*
					((nn '(Lsyl indNatCv (sylc bkS_fltFin (Lsyl anrl anlr) (La1i bkS_enNat))))
						(nn2 '(Lsyl indNatCv (sylc bkS_fltFin (Lsyl anrl anr) (La1i bkS_enNat)))))
					(let*
						((NEQ
								(list 'bkS_Tsyl3 'bkS_numInj nn nn2 '(mEqTrd (opsSym (Lsyl anl anlr)) (Lsyl anl anr)))))
						(refine
							(list 'exp
								(list 'Lmpd 'anl (sElim '(n) (list 'Lmpd '(Lsyl anr anl) (sElim '(n2) (list 'bkS_Tsyl3 'bkS_tyFun nn '(Lsyl anrr anlr) (list 'mpbird (list 'Lsyl 'bkS_ftyCongN NEQ) '(Lsyl anrr anr)))))))))))))
		# A jump node is supported: its arguments and signature
		(theorem F bkS_jEnd ((L D class) (J M T x0 a0 set))
			#"bk_src L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> bk_node L J M T = ir_jmp x0 a0 -> bkS_jP L J M T x0 a0"
			(mm1-proof
				(let* ((h (lambda (k) (sH 5 k))))
					(let*
						((isEnd
								(lambda (d) (list 'orld (list '!! 'put 'x9 (list 'exp (list '!! 'put 'a9 (list 'exp (list 'mEqTrd (list 'Lsyl (sUp d (h 5)) '(Lsyl anr anr)) '(sylc bkS_djmpEq (opsSym (Lsyl (bi2i mSetEq) (Lsyl anl anr))) (opsSym (Lsyl (bi2i mSetEq) anl)))))))))))
							(N2 (list 'sylc 'ir_eqtr3 (sUp 1 (h 5)) '(Lsyl anl anr))))
						(let*
							((MID (list 'exp (list 'sylc 'bkL_endNot (isEnd 1) '(Lsyl orl (Lsyl anr anr)))))
								(BR (list 'syl5 'anr (sElim '(x7 b7 c7) (list 'sylc 'bkL_endNot (isEnd 1) '(Lsyl orr (Lsyl bkL_isBrI (Lsyl anl anr)))))))
								(EX (sElim '(x7) (list 'sylc 'absurd (list 'La1i (sNumNe 3 4)) (list 'Lsyl 'anl (list 'Lsyl '(ax_mp ir_setIsSet (ax_mp ir_catS4 (ax_mp ir_catPS (ax_mp ir_catS3 ir_pairInjC)))) N2)))))
								(EQ (list 'Lsyl 'ir_pairInj (list 'Lsyl 'anr (list 'Lsyl '(ax_mp ir_catPS (ax_mp ir_catS3 (ax_mp ir_catPS (ax_mp ir_catS3 ir_pairInjC)))) N2)))))
							(let*
								((JM (sElim '(x7 a7) (list 'mpbird (list 'bitrd (list 'Lsyl 'bkS_jPCx (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'anl EQ))) (list 'Lsyl 'bkS_jPCa (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'anr EQ)))) '(Lsyl anr anr)))))
								(with-dummies (aux1 aux2 aux3 aux4 aux5) (sExps 5 (list 'Lmpd (sApp 'bk_kind (h 1) (h 2) (h 3) (h 4)) (list 'eord (list 'eord MID BR) (list 'syl5 'anl (list 'eord EX JM))))))))))))
		(theorem F bkS_jQS ((L D class) (J M T x a S set))
			#"bk_src L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> bk_node L J M T = ir_jmp x a -> bk_arg L J M T x (ir_tCode S) -> bkS_jQ L J M T a S"
			(mm1-proof
				(let* ((h (lambda (k) (sH 6 k))))
					(refine
						(sExps 6
							(list 'Lmpd (sApp 'bkS_jEnd (h 1) (h 2) (h 3) (h 4) (h 5))
								(sElim '(s9) (list 'mpbid (list 'Lsyl 'bkS_jQCs (list 'Lsyl 'irt_codeInj (sApp 'bkS_jArgFun '(Lsyl anl anr) (sUp 1 (h 6))))) '(Lsyl anr anr)))))))))
		(theorem F bkS_jValV ((L D J M T class) (g m x v set) (Y class))
			#"bk_frame L D J M T g m -> bk_arg L J M T x Y -> ir_look g x v -> bk_val L D Y v"
			(sExps 3
				(list 'Lmpd (sApp 'bkS_jArgF (sH 3 1) (sH 3 2))
					(sElim '(v9)
						(list 'mpbid
							(list 'Lsyl 'bkS_jValC (list 'Lsyl '(bi2i mSetEq) (list 'sylc 'ir_lookFun '(Lsyl anl anr) (list 'Lsyl (sH 3 3) 'anl))))
							'(Lsyl anrl anr))))))
		# A jump outcome to `<v, q>` exists
		(def F local bkS_jOutG ((v q set) (dummy c o set)) wff #"E. c E. o (zOp v q c /\ yJmp o v q)")
		(theorem F bkS_jOut ((v q set)) #"bkS_jOutG v q"
			(mm1-proof
				(let*
					((JMP
							(list 'Lsyl '(!! iex c)
								(list 'iand '(Lsyl anr anll) (list 'Lsyl '(!! iex z) '(iand (Lsyl anr anl) anr))))))
					(refine
						(list 'ax_mp 'tru
							(list 'Lmpd '(La1i (! orderedPairExists v q c))
								(sElim '(c) (list 'Lmpd '(La1i (! emptySet z)) (sElim '(z) (list 'Lmpd '(La1i (! orderedPairExists z c o)) (sElim '(o) (list 'Lsyl '(!! iex c) (list 'Lsyl '(!! iex o) (list 'iand '(Lsyl anr anll) JMP))))))))))))))
		# The source run of block `J` from a configuration entering it
		(theorem F bkS_jRun ((L D class) (J c o set) (bound v e S b s0 set))
			#"bk_src L D -> word_below (bk_nb L) J -> v = bk_bv L J -> zOp v e c -> S = bk_sig L J -> ir_typed word_V (bk_prog L) e S -> b = bk_body L J -> ir_start b e s0 -> ir_out word_V (bk_prog L) s0 o -> yRun (bk_mach L) c o"
			(mm1-proof
				(let* ((h (lambda (k) (sH 9 k))))
					(let*
						((blk
								(list 'mpbird (list 'Lsyl 'irt_elCong (list 'sylc 'ir_pairEq (h 3) (list 'sylc 'ir_pairEq (h 5) (h 7)))) (sApp 'bkS_fblockIn (h 1) (h 2)))))
						(let*
							((den (list 'Lsyl '(!! iex v) (list 'Lsyl '(!! iex e) (list 'iand (h 4) (list 'Lsyl '(!! iex S) (list 'Lsyl '(!! iex b) (list 'iand (list 'iand blk (h 6)) (list 'Lsyl '(!! iex s0) (list 'iand (h 8) (h 9)))))))))))
							(with-dummies (aux1 aux2)
								(sExps 9 (list 'mpbird '(La1i ir_machineRun) (list 'iand (list 'Lsyl 'anr (list 'Lsyl 'anrr (h 1))) (list 'mpbird '(La1i ir_denRun) den))))))))))
		# Every argument of the jump has a value
		(def F local bkS_jLk1 ((g a i set) (dummy u y set)) wff #"E. y E. u (bk_nth a i y /\ ir_look g y u)")
		(def F local bkS_jLkG ((g a set) (dummy i set)) wff
			#"A. i (word_below (bk_len a) i -> bkS_jLk1 g a i)")
		(theorem F bkS_jLooks ((L D J M T class) (g m0 a S set))
			#"bk_frame L D J M T g m0 -> bkS_jQ L J M T a S -> bkS_jLkG g a"
			(mm1-proof
				(let* ((LEN (list 'Lsyl 'bkS_listLen (list 'Lsyl 'anll (list 'Lsyl (sH 2 2) 'anl)))))
					(let* ((WBS (list 'mpbid (list 'Lsyl 'xBelowBound LEN) 'anr)))
						(let*
							((QI (list 'Lmpd '(Lsyl anrl anr) (list 'Lmpd (list 'Lsyl WBS 'anl) (list 'Lsyl 'eal (list 'Lsyl 'eal (list 'Lsyl 'anr (sUp 2 (sH 2 2)))))))))
							(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
								(sExps 2 (list '!! 'iald 'i (list 'exp (list 'Lmpd (sApp 'bkS_fslot '(La1i bkL_lenNat) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl WBS)) (list 'Lsyl 'anr WBS)) (sElim '(k8) (list 'Lmpd QI (sElim '(y p8) (list 'Lmpd (sApp 'bkS_jArgF (sUp 3 (sH 2 1)) '(Lsyl anr anr)) (sElim '(u) '(Lsyl (!! iex y) (Lsyl (!! iex u) (iand (Lsyl anll (Lsyl anr anl)) (Lsyl anl anr)))))))))))))))))))
		(theorem F bkS_jListA ((L J M T a S class)) #"bkS_jQ L J M T a S -> bk_list a (bk_len a)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) '(mpbird (sylc bkS_flistCong (La1i mEqId) (Lsyl bkS_listLen anll)) anll)))
		# Entry cell `i` of the jump: argument `t` with `t + i + 1 = k`, its type and value, read from data cell `t`
		(def F local bkS_jCellG ((L D S q class) (m i set) (dummy p t u set)) wff
			#"E. t E. p E. u (((finiteNat t /\ pAdd (pAdd t i) u1 = bk_len S) /\ (bk_nth S i p /\ bk_nth q i u)) /\ (bk_val L D p u /\ a64_rd m (bk_ca L t) (bk_enc L D p u)))")
		(theorem F bkS_jCell ((L D J M T class) (g m0 q w m a S set) (bound i set))
			#"bk_frame L D J M T g m0 -> bkS_jQ L J M T a S -> bk_argv g a w q -> bkS_jRd L D S a g m -> finiteNat i -> paLT i (bk_len S) -> bkS_jCellG L D S q m i"
			(mm1-proof
				(let* ((g (lambda (k d) (sUp d (sH 6 k)))) (TT (lambda (k c) (sUp (- c k) 'anr))))
					(let*
						((nt (lambda (c) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (TT 1 c)))))
							(ni (lambda (c) (list 'Lsyl 'indNatCv (g 5 c))))
							(WBtS
								(lambda (c) (list 'iand (list 'Lsyl 'anl (TT 1 c)) (list 'Lsyl 'anrr (TT 1 c)))))
							(LEN (lambda (c) (list 'Lsyl 'bkS_listLen (list 'Lsyl 'anll (g 2 c))))))
						(let*
							((EQ2 (lambda (c) (list 'mEqTrd (list 'Lsyl 'Taddeq1 (list 'Daddcom (ni c) (nt c))) (list 'Lsyl 'anrl (TT 1 c)))))
								(WBta (lambda (c) (list 'mpbird (list 'Lsyl 'xBelowBound (LEN c)) (WBtS c)))))
							(let*
								((QI (list 'Lmpd (EQ2 1) (list 'Lmpd (WBtS 1) (list 'Lsyl 'eal (list 'Lsyl 'eal (list 'Lsyl 'anr (g 2 1))))))) (NTH6 (list 'Lsyl 'anl (TT 4 6))) (LOOK6 (list 'Lsyl 'anr (TT 4 6))) (NTH7 (list 'Lsyl 'anll (TT 2 6))) (LOOK7 (list 'Lsyl 'anl (TT 3 6))) (VAL (list 'Lsyl 'anrl (TT 3 6))) (NTHS (list 'Lsyl 'anlr (TT 2 6))) (I6EQ (list 'Lsyl 'anl (TT 5 6))) (NTHQ6 (list 'Lsyl 'anr (TT 5 6))) (X9 (TT 6 6)))
								(let* ((LOOK6b (list 'mpbid (list 'bkS_Tsyl3 'ir_lookCong 'eqidd (list 'Lsyl '(bi1i mSetEq) (list 'sylc 'bkS_nthFun NTH6 NTH7)) 'eqidd) LOOK6))) (let* ((U6 (list 'sylc 'ir_lookFun LOOK6b LOOK7)) (I6I (sApp 'bkS_jCan (list 'Lsyl 'bkS_snthNat NTHQ6) (ni 6) (nt 6) (list 'mEqTrd I6EQ (list 'mEqTrd (LEN 6) (list 'opsSym (EQ2 6))))))) (let* ((NTHQ (list 'mpbid (list 'bitrd (list 'Lsyl 'bkS_LnthCongJ I6I) (list 'Lsyl 'bkS_LnthCongX (list 'Lsyl '(bi2i mSetEq) U6))) NTHQ6)) (JARG (list 'Lsyl '(!! iex y7) (list 'Lsyl '(!! iex u) (list 'Lsyl '(!! iex i) (list 'Lsyl '(!! iex p) (list 'iand (list 'iand NTH7 LOOK7) (list 'iand (list 'iand (EQ2 6) NTHS) X9)))))))) (let* ((RD (list 'mpbid (list 'bkS_frdD '(La1i mEqId) X9) (list 'Lmpd JARG (list 'Lmpd (WBta 6) (list 'Lsyl 'eal (list 'Lsyl 'eal (g 4 6)))))))) (let* ((FINAL (list 'Lsyl '(!! iex t) (list 'Lsyl '(!! iex p) (list 'Lsyl '(!! iex u) (list 'iand (list 'iand (list 'iand (list 'Lsyl 'anl (TT 1 6)) (list 'Lsyl 'anrl (TT 1 6))) (list 'iand NTHS NTHQ)) (list 'iand VAL RD))))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14) (sExps 6 (list 'Lmpd (sApp 'bkS_fslot '(La1i bkL_lenNat) (ni 0) (g 6 0)) (sElim '(t) (list 'Lmpd QI (sElim '(y7 p) (list 'Lmpd (sApp 'bkS_jArgF (g 1 2) (list 'Lsyl 'anr (TT 2 2))) (sElim '(u) (list 'Lmpd (list 'Lmpd (WBta 3) (list 'Lsyl 'eal (list 'Lsyl 'anl (g 3 3)))) (sElimC '(y6 u6) '(i6) (list 'Lmpd '(La1i bkS_fencSet) (sElim '(x9) FINAL)))))))))))))))))))))))
		# The entry of the jump is typed at `S` and gives the frame of the target block
		(def F local bkS_jH1P ((P class) (e S i set) (dummy t x set)) wff
			#"E. x E. t ((bk_nth e i x /\ bk_nth S i t) /\ ir_val word_V P t x)")
		(define (sJ k)
			(if (mm1-equal? k 'FIN) '(Lsyl anl (Lsyl anll anr))
				(if (mm1-equal? k 'EQ) '(Lsyl anr (Lsyl anll anr))
					(if (mm1-equal? k 'NTHS) '(Lsyl anl (Lsyl anlr anr))
						(if (mm1-equal? k 'NTHQ) '(Lsyl anr (Lsyl anlr anr))
							(if (mm1-equal? k 'VAL) '(Lsyl anrl anr) '(Lsyl anrr anr)))))))
		(theorem F bkS_jH1c ((L D J M T class) (g m0 q w m a S set) (bound i set))
			#"bk_frame L D J M T g m0 -> bkS_jQ L J M T a S -> bk_argv g a w q -> bkS_jRd L D S a g m -> word_below (bk_len S) i -> bkS_jH1P (bk_prog L) q S i"
			(mm1-proof
				(let* ((h (lambda (k) (sH 5 k))))
					(refine
						(sExps 5
							(list 'Lmpd
								(sApp 'bkS_jCell (h 1) (h 2) (h 3) (h 4) (list 'Lsyl 'anl (h 5)) (list 'Lsyl 'anr (h 5)))
								(sElim '(t5 p5 u5) (list 'Lsyl '(!! iex u5) (list 'Lsyl '(!! iex p5) (list 'iand (list 'iand (sJ 'NTHQ) (sJ 'NTHS)) (list 'Lsyl 'bkS_fvalIr (sJ 'VAL))))))))))))
		(theorem F bkS_jH1 ((L D J M T class) (g m0 q w m a S set))
			#"bk_frame L D J M T g m0 -> bkS_jQ L J M T a S -> bk_argv g a w q -> bkS_jRd L D S a g m -> bkS_fTyH1 (bk_prog L) q S (bk_len S)"
			(with-dummies (aux1 aux2)
				(sExps 4
					(list '!! 'iald 'i
						(list 'exp
							(sApp 'bkS_jH1c (sUp 1 (sH 4 1)) (sUp 1 (sH 4 2)) (sUp 1 (sH 4 3))
								(sUp 1 (sH 4 4)) 'anr))))))
		(theorem F bkS_jH2 ((L J M T class) (g q w a S set))
			#"bkS_jQ L J M T a S -> bk_argv g a w q -> bkS_fTyH2 q w (bk_len S)"
			(mm1-proof
				(let* ((LEN (list 'Lsyl 'bkS_listLen (list 'Lsyl 'anll (sUp 1 (sH 2 1))))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
						(sExps 2
							(list 'Lmpd (list 'Lsyl 'anr (sH 2 2))
								(sElim '(l5 n5) (list 'Lsyl '(!! iex l5) (list 'Lsyl '(!! iex n5) (list 'iand (list 'mpbid (list 'Lsyl 'bkS_LdropCongJ LEN) '(Lsyl anl anr)) '(Lsyl anr anr)))))))))))
		(theorem F bkS_jTyped ((L D J M T class) (j2 g m0 q w m a S set))
			#"bk_src L D -> word_below (bk_nb L) j2 -> bk_sig L j2 = S -> bk_frame L D J M T g m0 -> bkS_jQ L J M T a S -> bk_argv g a w q -> bkS_jRd L D S a g m -> ir_typed word_V (bk_prog L) q S"
			(mm1-proof
				(let* ((h (lambda (k) (sH 7 k))))
					(let*
						((BL
								(list 'Lsyl 'anl (list 'Lsyl 'anr (list 'Lsyl 'anl (sApp 'bkL_srcBlk (h 1) (h 2)))))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
							(sExps 7
								(sApp 'bkS_ftyped (sApp 'bkS_jH1 (h 4) (h 5) (h 6) (h 7)) (sApp 'bkS_jH2 (h 5) (h 6)) (list 'mpbid (list 'sylc 'bkS_flistCong (h 3) (list 'Lsyl 'bkSc_k_bk_len_0 (h 3))) BL))))))))
		(theorem F bkS_jSlot ((L D J M T K class) (g m0 q w m a S set) (bound i set))
			#"bk_sig L K = S -> bk_frame L D J M T g m0 -> bkS_jQ L J M T a S -> bk_argv g a w q -> bkS_jRd L D S a g m -> word_below (bk_en L K mz mz) i -> bkS_fslotP L D K mz mz q m i"
			(mm1-proof
				(let* ((h (lambda (k) (sH 6 k))))
					(let*
						((ENS
								(lambda (d) (list 'mEqTrd '(La1i bkS_enStart) (list 'Lsyl 'bkSc_k_bk_len_0 (sUp d (h 1)))))))
						(let*
							((WBi (list 'mpbid (list 'Lsyl 'xBelowBound (ENS 0)) (h 6)))
								(ni (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (sUp 1 (h 6))))))
							(let*
								((TY (sApp 'bkS_tyParam ni (list 'mpbid '(Lsyl ordLtCongR (La1i bkS_enStart)) (list 'Lsyl 'anr (sUp 1 (h 6)))) (list 'mpbird (list 'Lsyl 'bkS_LnthCongL (sUp 1 (h 1))) (sJ 'NTHS)))) (XA (sApp 'bk_xaCell ni (list 'Lsyl 'indNatCv (sJ 'FIN)) (list 'mEqTrd (sJ 'EQ) (list 'opsSym (ENS 1))))))
								(refine (sExps 6 (list 'Lmpd (sApp 'bkS_jCell (h 2) (h 3) (h 4) (h 5) (list 'Lsyl 'anl WBi) (list 'Lsyl 'anr WBi)) (sElim '(t5 p5 u5) (list 'Lsyl '(!! iex u5) (list 'Lsyl '(!! iex p5) (list 'iand (list 'iand (sJ 'NTHQ) TY) (list 'iand (sJ 'VAL) (list 'mpbird (list 'Lsyl 'bkSc_k_a64_rd_1 XA) (sJ 'RD))))))))))))))))
		(theorem F bkS_jFrame ((L D J M T K class) (g m0 q w m a S set))
			#"bk_sig L K = S -> bk_frame L D J M T g m0 -> bkS_jQ L J M T a S -> bk_argv g a w q -> bkS_jRd L D S a g m -> bk_frame L D K mz mz q m"
			(with-dummies (aux1 aux2)
				(sExps 5
					(list '!! 'iald 'i
						(list 'exp
							(sApp 'bkS_jSlot (sUp 1 (sH 5 1)) (sUp 1 (sH 5 2)) (sUp 1 (sH 5 3))
								(sUp 1 (sH 5 4)) (sUp 1 (sH 5 5)) 'anr))))))
		# The source position at the start of block `J`, entered at `c`
		(define (sR k p) (if (= k 0) p (list 'Lsyl (sR (- k 1) p) 'anr)))
		(theorem F bkS_jSrcAt ((L class) (c0 c w set) (J class) (v e S b s set))
			#"v = bk_bv L J -> zOp v e c -> yReach (bk_mach L) c0 c -> bk_sig L J = S -> ir_typed word_V (bk_prog L) e S -> bk_body L J = b -> ir_start b e s -> ir_last e w -> bk_srcAt L c0 J (bk_node L J mz mz) e w s"
			(mm1-proof
				(let* ((P (lambda (k) (sR k 'anl))) (H (lambda (k) (sR 6 (sH 8 k)))))
					(let* ((eq (lambda (k) (list 'Lsyl '(bi2i mSetEq) (P k)))))
						(let*
							((INN (list '!! 'put 't8 (list 'exp (list 'iand '(iand (Lsyl anl (Lsyl anr anr)) (Lsyl anrl (Lsyl anr anr))) (list 'iand (list 'mEqTrd '(Lsyl (bi2i mSetEq) anl) (list 'mEqTrd (list 'opsSym (list 'Lsyl (H 6) '(Lsyl anl anr))) '(opsSym (La1i bkS_nodeStart)))) '(mpbird (Lsyl sem_stCb anl) (Lsyl anrr (Lsyl anr anr)))))))))
							(let*
								((BODY (list 'iand (list 'iand (list 'iand (list 'mEqTrd (eq 5) (H 1)) (list 'mpbird (list 'bitrd (list 'Lsyl 'opCongA (P 5)) (list 'bitrd (list 'Lsyl 'opCongB (P 4)) (list 'Lsyl 'opCongP (P 3)))) (H 2))) (list 'mpbird (list 'Lsyl 'reachCongR (P 3)) (H 3))) (list 'iand (list 'iand (list 'iand (list 'mEqTrd (eq 2) (list 'opsSym (H 4))) (list 'mpbird (list 'sylc 'ir_typedCong (P 4) (P 2)) (H 5))) (list 'iand (list 'mEqTrd (eq 1) (list 'opsSym (H 6))) (list 'mpbird (list 'bitrd (list 'sylc 'bkS_sstartCong (P 1) (P 4)) (list 'Lsyl 'bkS_sstartCongS (P 0))) (H 7)))) (list 'iand (list 'Lmpd (sR 6 (sApp 'bkS_startState (sH 8 7) (sH 8 8))) (list '!! 'eximd 'z (list '!! 'eximd 'n (list 'exp INN)))) (list '!! 'iald 'o (list 'exp (list 'mpbird '(Lsyl bkS_soutCong (Lsyl anl anl)) 'anr))))))))
								(refine (sExps 8 (list '!! 'put 'v8 (list 'exp (list '!! 'put 'e8 (list 'exp (list '!! 'put 'c8 (list 'exp (list '!! 'put 'S8 (list 'exp (list '!! 'put 'b8 (list 'exp (list '!! 'put 's8 (list 'exp BODY))))))))))))))))))))
		# The source jump step from the jump node
		(def F local bkS_jSJG ((P class) (g a w s v set) (dummy o q set)) wff
			#"E. q (bk_argv g a w q /\ A. o (ir_out word_V P s o <-> yJmp o v q))")
		(theorem F bkS_jSrcJ ((P class) (x v a g w s set) (T class) (bound z n t set))
			#"T = ir_jmp x a -> ir_look g x v -> bk_list a (bk_len a) -> bkS_jLkG g a -> E. z E. n E. t ((zEmpty z /\ zEmpty n) /\ (t = T /\ ir_state z t g w n s)) -> bkS_jSJG P g a w s v"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				(sExps 4
					(sElim '(z n t)
						(sApp 'bkS_srcJmp '(Lsyl anll anr) '(Lsyl anlr anr) (sUp 1 (sH 4 2)) (sUp 1 (sH 4 3))
							(sUp 1 (sH 4 4)) (list 'mEqTrd '(Lsyl anrl anr) (sUp 1 (sH 4 1))) '(Lsyl anrr anr))))))
		# The jump outcome is a run of block `J`, so its target configuration is reached
		(def F local bkS_jRG ((L class) (c0 v q set) (dummy c set)) wff
			#"E. c (zOp v q c /\ yReach (bk_mach L) c0 c)")
		(def F local bkS_jIff ((P class) (s v q set) (dummy o set)) wff
			#"A. o (ir_out word_V P s o <-> yJmp o v q)")
		(theorem F bkS_jReach ((L D class) (J c0 c1 s v q set) (bound v1 e1 S1 b1 s1 set))
			#"bk_src L D -> word_below (bk_nb L) J -> v1 = bk_bv L J -> zOp v1 e1 c1 -> S1 = bk_sig L J -> ir_typed word_V (bk_prog L) e1 S1 -> b1 = bk_body L J -> ir_start b1 e1 s1 -> yReach (bk_mach L) c0 c1 -> bkS_foutSub L s s1 -> bkS_jIff (bk_prog L) s v q -> bkS_jOutG v q -> bkS_jRG L c0 v q"
			(mm1-proof
				(let* ((h (lambda (k) (sUp 1 (sH 11 k)))))
					(let*
						((OUT0
								(list 'Lmpd (list 'mpbird (list 'Lsyl 'eal (h 11)) '(Lsyl anr anr)) (list 'Lsyl 'eal (h 10)))))
						(let* ((RUN (sApp 'bkS_jRun (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) OUT0)))
							(refine
								(sExps 11 (sElim '(c5 o5) (list 'Lsyl '(!! iex c5) (list 'iand '(Lsyl anl anr) (sApp 'bkS_reachJump (h 9) RUN '(Lsyl anr anr) '(Lsyl anl anr))))))))))))
		(def F local bkS_jGoal ((L D class) (c0 w m v set) (dummy g2 j2 s2 set)) wff
			#"E. j2 E. g2 E. s2 ((word_below (bk_nb L) j2 /\ bk_cv L v = bk_addr (bk_idx L j2 mz mz mz)) /\ bk_here L D c0 j2 mz mz g2 w s2 m)")
		(theorem F bkS_jFin ((L D class) (c0 w m v set) (bound j2 g2 s2 set))
			#"word_below (bk_nb L) j2 -> bk_cv L v = bk_addr (bk_idx L j2 mz mz mz) -> bk_here L D c0 j2 mz mz g2 w s2 m -> bkS_jGoal L D c0 w m v"
			(sExps 3 '(Lsyl (!! iex j2) (Lsyl (!! iex g2) (Lsyl (!! iex s2) (iand (iand anll anlr) anr))))))
		# A jump whose encoded arguments are in frame cells `0 .. k - 1` enters its target block
		(theorem F pub bk_enterJmp ((L D class) (c0 J M T g w s m m0 x a S v set) (bound t X j2 g2 s2 set))
			#"bk_ok L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> bk_node L J M T = ir_jmp x a -> bk_arg L J M T x (ir_tCode S) -> bk_srcAt L c0 J (bk_node L J M T) g w s -> bk_frame L D J M T g m0 -> bk_world L D w m -> ir_look g x v -> A. t A. X (word_below (bk_len a) t -> bk_jarg L D S a g t X -> a64_rd m (bk_ca L t) X) -> E. j2 E. g2 E. s2 ((word_below (bk_nb L) j2 /\ bk_cv L v = bk_addr (bk_idx L j2 mz mz mz)) /\ bk_here L D c0 j2 mz mz g2 w s2 m)"
			(mm1-proof
				(let* ((G (lambda (k d) (sUp d (sH 11 k)))) (TT (lambda (k d) (sUp (- d k) 'anr))))
					(let* ((SRC (lambda (d) (list 'Lsyl 'anl (G 1 d)))))
						(let*
							((JQ (lambda (d) (sApp 'bkS_jQS (SRC d) (G 2 d) (G 3 d) (G 4 d) (G 5 d) (G 6 d))))
								(ARGV (lambda (d) (list 'Lsyl 'anl (TT 3 d)))))
							(let*
								((LAST (lambda (d) (sApp 'bkS_fiLast '(La1i bkL_lenNat) (sApp 'bkS_jH2 (JQ d) (ARGV d))))) (SJ (sApp 'bkS_jSrcJ (G 5 2) (G 10 2) (list 'Lsyl 'bkS_jListA (JQ 2)) (sApp 'bkS_jLooks (G 8 2) (JQ 2)) '(Lsyl anl (Lsyl anrr anr)))))
								(let* ((T1 (TT 1 5)) (X1 (list 'Lsyl 'anl (TT 2 3))) (X2 (list 'Lsyl 'anr (TT 2 3))) (IFF (list 'Lsyl 'anr (TT 3 3))) (ZC (list 'Lsyl 'anl (TT 4 5))) (REACH (list 'Lsyl 'anr (TT 4 5)))) (let* ((WB (list 'Lsyl 'anl T1)) (BV (list 'Lsyl 'anrl T1)) (SIG (list 'Lsyl 'anl (list 'Lsyl 'anrr T1))) (BOD (list 'Lsyl 'anr (list 'Lsyl 'anrr T1))) (Sx (list 'Lsyl 'anll X2)) (Bx (list 'Lsyl 'anlr X2)) (OUTSUB (list 'Lsyl 'anr (list 'Lsyl 'anr X2)))) (let* ((CVEQ (list 'mEqTrd (list 'Lsyl 'bkSc_k_bk_addr_0 (list 'Lsyl 'bkSc_k_bk_bs_1 (sApp 'bkS_jBlkEq (SRC 5) WB BV))) (list 'Lsyl 'bkSc_k_bk_addr_0 (list 'opsSym (list 'Lsyl 'anl (sApp 'bk_idxBlock (SRC 5) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl WB)) (list 'Lsyl 'anr WB)))))))) (let* ((RG (sApp 'bkS_jReach (SRC 3) (G 2 3) (list 'Lsyl 'anll X1) (list 'Lsyl 'anlr X1) (list 'Lsyl 'anl Sx) (list 'Lsyl 'anr Sx) (list 'Lsyl 'anl Bx) (list 'Lsyl 'anr Bx) (list 'Lsyl 'anr X1) OUTSUB IFF '(La1i (! bkS_jOut v g3))))) (let* ((TYPED (sApp 'bkS_jTyped (SRC 5) WB SIG (G 8 5) (JQ 5) (ARGV 5) (G 11 5)))) (let* ((HERE (list 'iand (sApp 'bkS_jSrcAt (list 'opsSym BV) ZC REACH SIG TYPED BOD (TT 5 5) (LAST 5)) (list 'iand (sApp 'bkS_jFrame SIG (G 8 5) (JQ 5) (ARGV 5) (G 11 5)) (G 9 5))))) (with-dummies (aux1 aux2 aux3 aux4 aux5) (sExps 11 (list 'Lmpd (sApp 'bkS_jBlk (SRC 0) (sApp 'bkS_jValV (G 8 0) (G 6 0) (G 10 0))) (sElim '(j3 b3) (list 'Lmpd (G 7 1) (sElim '(v1 e1 c1 S1 b1 s1) (list 'Lmpd SJ (sElim '(g3) (list 'Lmpd RG (sElim '(c2) (list 'Lmpd (list 'Lsyl '(! bkS_startExists s3 b3 g3 w) (LAST 4)) (sElim '(s3) (sApp 'bkS_jFin WB CVEQ HERE)))))))))))))))))))))))))))
