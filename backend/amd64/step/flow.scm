(define-library (backend amd64 step flow)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 step inv) F) backend/amd64/step/inv:)
		(prefix (only (backend amd64 step table) F) backend/amd64/step/table:)
		(prefix (only (backend amd64 step image) F) backend/amd64/step/image:)
		(prefix (only (backend amd64 step exec) F) backend/amd64/step/exec:)
		(prefix (only (backend amd64 step mems) F) backend/amd64/step/mems:)
		(prefix (only (backend amd64 step auto) F) backend/amd64/step/auto:)
		(prefix (only (backend amd64 step src) F) backend/amd64/step/src:)
		(only (backend amd64 step auto) tags-ne apart)
		(prefix (only (backend amd64 block sAx) F) backend/amd64/block/sAx:)
		(prefix (only (backend amd64 step bkScong) F) backend/amd64/step/bkScong:)
		(prefix (only (backend amd64 block flow) F) backend/amd64/block/flow:)
		(only (model amd64 mem sem) bkM-nat bkM-suc)
		(only (backend amd64 block bkScong) bkSc-cong)
		(only (backend amd64 step bkScong) bkSc-tab)
		(only (backend amd64 block dcell) sApp sElim sExps sH sIexs sQ sUp)
		(only (backend amd64 block flow) sNumNe sOkSel sOr sElimC sOrL sJ))
	(export F old-data old-tag sTB sPushPart sImmWord sImmPtr sBin sBr sBr%m)
	(begin
		(define F (unit "backend/amd64/step/flow"))
		(import-unit F backend/amd64/step/inv:F)
		(import-unit F backend/amd64/step/table:F)
		(import-unit F backend/amd64/step/image:F)
		(import-unit F backend/amd64/step/exec:F)
		(import-unit F backend/amd64/step/mems:F)
		(import-unit F backend/amd64/step/auto:F)
		(import-unit F backend/amd64/step/src:F)
		(import-unit F backend/amd64/block/sAx:F)
		(import-unit F backend/amd64/step/bkScong:F)
		(import-unit F backend/amd64/block/flow:F)
		(theorem F p4cS_fcaSep ((L D C E class))
			#"p4c_src L D -> pNat C -> pNat E -> paLT C E -> ~ paLT (p4c_ca L E) (pAdd (p4c_ca L C) u8)"
			(mm1-proof
				(let*
					((src '(Lsyl anll anl)) (nC '(Lsyl anlr anl)) (nd '(Lsyl indNatCv anrl))
						(nX '(sylc p4c_caNat (Lsyl anll anl) (Lsyl anlr anl))) (n8 '(La1i tu8)))
					(let* ((n8d (list 'sylc 'pMulNat n8 nd)))
						(let* ((ea (list 'mEqTrd '(opsSym anrr) (list 'DaddSass nC nd))))
							(let*
								((eq (list 'mEqTrd (list 'Taddeq2d (list 'Tmuleq2d ea)) (list 'mEqTrd (list 'opsSym (list 'Lmpd (list 'Lsyl 'pSuccNat nd) (list 'sylc 'p4c_caPlus src nC))) (list 'mEqTrd (list 'Taddeq2d (list 'DmulS2 n8 nd)) (list 'mEqTrd (list 'opsSym (list 'Daddass nX n8d n8)) (list 'Daddrass nX n8d n8)))))))
								(refine (list 'exp (list 'exp (list 'Lcom12 (list '!! 'eex 'd (list 'Lcom12 (list 'exp (list 'mpbird (list 'noteqd (list 'Lsyl 'word_ltCongL eq)) (list 'sylc 'bkS_fnlt (list 'sylc 'pAddNat nX n8) n8d)))))))))))))))
		(theorem F p4cS_fkeepHi ((L D C X E V class) (m m2 set))
			#"p4c_src L D -> a64_wr m (p4c_ca L C) X m2 -> pNat C -> pNat E -> paLT C E -> a64_rd m (p4c_ca L E) V -> a64_rd m2 (p4c_ca L E) V"
			(sExps 6
				(sApp 'bk_wrOther (sH 6 2) (sH 6 6) (list 'sylc 'p4c_caNat (sH 6 1) (sH 6 3))
					(list 'sylc 'p4c_caNat (sH 6 1) (sH 6 4))
					(list 'orrd (sApp 'p4cS_fcaSep (sH 6 1) (sH 6 3) (sH 6 4) (sH 6 5))))))
		(theorem F p4cS_fkeepLo ((L D C X E V class) (m m2 set))
			#"p4c_src L D -> a64_wr m (p4c_ca L C) X m2 -> pNat C -> pNat E -> paLT E C -> a64_rd m (p4c_ca L E) V -> a64_rd m2 (p4c_ca L E) V"
			(sExps 6
				(sApp 'bk_wrOther (sH 6 2) (sH 6 6) (list 'sylc 'p4c_caNat (sH 6 1) (sH 6 3))
					(list 'sylc 'p4c_caNat (sH 6 1) (sH 6 4))
					(list 'orld (sApp 'p4cS_fcaSep (sH 6 1) (sH 6 4) (sH 6 3) (sH 6 5))))))
		# A write above the environment keeps every frame cell
		(theorem F p4cS_fxaKeep ((L D N I C X V class) (m m2 set))
			#"p4c_src L D -> a64_wr m (p4c_ca L C) X m2 -> pNat C -> pNat N -> ~ paLT C N -> pNat I -> paLT I N -> a64_rd m (p4c_xa L N (bk_num I)) V -> a64_rd m2 (p4c_xa L N (bk_num I)) V"
			(mm1-proof
				(let* ((h (lambda (k) (list 'Lsyl (sH 8 k) 'anl))) (ns '(Lsyl indNatCv anrl)))
					(let* ((xe (sApp 'p4c_xaCell (h 6) ns '(Lsyl anl anrr))))
						(refine
							(sExps 8
								(list 'Lmpd (sApp 'bkS_fslot (sH 8 4) (sH 8 6) (sH 8 7)) (sElim '(s) (list 'mpbird (list 'bkS_frdD xe '(La1i mEqId)) (sApp 'p4cS_fkeepLo (h 1) (h 2) (h 3) ns (sApp 'bkS_fltLe ns (h 4) (h 3) '(Lsyl anr anrr) (h 5)) (list 'mpbid (list 'bkS_frdD xe '(La1i mEqId)) (h 8))))))))))))
		(theorem F p4cS_frameWr ((L D J M T class) (g m m2 set) (C X class))
			#"p4c_src L D -> a64_wr m (p4c_ca L C) X m2 -> pNat C -> ~ paLT C (bk_en L J M T) -> p4c_frame L D J M T g m -> p4c_frame L D J M T g m2"
			(mm1-proof
				(let* ((h (lambda (k) (list 'Lsyl (sH 5 k) 'anl))))
					(refine
						(sExps 5
							(list 'Lmpd (sH 5 5)
								(list '!! 'alimd 'i (list 'bkS_fim1 (list '!! 'eximd 'x (list '!! 'eximd 'y (list 'anim2d (list 'anim2d (sApp 'p4cS_fxaKeep (h 1) (h 2) (h 3) '(La1i bkS_enNat) (h 4) '(Lsyl indNatCv (Lsyl anl anr)) '(Lsyl anr anr))))))))))))))
		# Congruences of the frame address, the encoding and `p4c_val`
		(theorem F p4cS_fxaCong ((L N X Y class)) #"X = Y -> p4c_xa L N X = p4c_xa L N Y"
			'(Taddeq2d @ Tmuleq2d @ Lsyl wrCode_theCong @ !! mAbsCond aux1 @ aneq2d @ !! exeqd aux2 @ aneq2d @ aneq1d @
				Lsyl Teqeq1 Lid))
		(theorem F p4cS_fvalCong ((L D Y Y2 X class)) #"Y = Y2 -> (p4c_val L D Y X <-> p4c_val L D Y2 X)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				'(aneqd (aneqd (exeqd @ exeqd @ aneq1d @ aneq1d @ Lsyl Teqeq2 Lid)
						(aleqd @ aleqd @ imeq1d @ Lsyl Teqeq1 Lid)) (aleqd @ imeq1d @ Lsyl Teqeq1 Lid))))
		# Block `j` is in the program
		(theorem F p4cS_fblkAt ((L D J class) (bound v s b set))
			#"p4c_blockOk L D J -> E. v E. s E. b bk_at L J = ir_block v s b"
			(with-dummies (aux1 aux2 aux3 aux4) 'anll))
		(theorem F p4cS_fblockIn ((L D class) (j set))
			#"p4c_src L D -> word_below (bk_nb L) j -> ir_block (bk_bv L j) (bk_sig L j) (bk_body L j) e. bk_prog L"
			(mm1-proof
				(let* ((pa '(Lsyl bkS_fblockParts anlr)))
					(let*
						((aeq
								(list 'mEqTrd (list 'sylc 'ir_pairEq (list 'Lsyl 'anl pa) (list 'sylc 'ir_pairEq `(Lsyl anrl ,pa) `(Lsyl anrr ,pa))) (list 'mEqTrd '(Lsyl ir_eqcom anlr) '(Lsyl bkS_nthAt anr)))))
						(let*
							((fin (list 'Lsyl (list '!! 'iex 'y) (list 'iand (list 'opsSym aeq) (list 'mpbird '(La1i bkS_fprogEl) (list '!! 'put 'i (list 'exp (list 'iand '(mpbird (Lsyl xBelowIdx anl) (Lsyl anr (Lsyl anll anr))) '(mpbird (Lsyl bkS_LnthCongJ (Lsyl (bi2i mSetEq) anl)) (Lsyl anr anr))))))))))
							(let*
								((hget '(exp (exp (Lmpd (Lsyl p4cS_fblkAt (Lmpd (mpbird (Lsyl xBelowIdx anll) anr) anlr)) (!! eximd v1 (!! eximd s1 (!! eximd b1 (bi1d (Lsyl Teqeq1 (Lsyl bkS_fatCong (Lsyl (bi2i mSetEq) anll))))))))))))
								(with-dummies (aux1 aux2 aux3) (sExps 2 (list 'Lmpd (list 'Lmpd 'anr (list 'Lsyl (list '!! 'get 'j2 hget) '(Lsyl anrl anl))) (sElim '(v1 s1 b1) (list 'Lmpd (sApp 'bkS_listNth '(Lsyl anll anll) '(Lsyl indNatCv (Lsyl anl anlr)) '(Lsyl anr anlr)) (sElim '(y) fin))))))))))))
		# `p4c_exitSrc` with the source position spelled out
		(theorem F p4cS_fexit
			((L D class) (c0 J set) (T class) (g w s x c set) (bound v e c2 S b s0 z n t set))
			#"p4c_ok L D -> word_below (bk_nb L) J -> T = ir_exit x -> ir_look g x c -> v = bk_bv L J -> zOp v e c2 -> yReach (bk_mach L) c0 c2 -> S = bk_sig L J -> ir_typed word_V (bk_prog L) e S -> b = bk_body L J -> ir_start b e s0 -> bkS_foutSub L s s0 -> E. z E. n E. t ((zEmpty z /\ zEmpty n) /\ (t = T /\ ir_state z t g w n s)) -> bk_exits L c0 c"
			(mm1-proof
				(let*
					((h (lambda (k) (list 'Lsyl (sH 12 k) 'anll)))
						(zb (lambda (p) (list 'Lsyl p '(Lsyl anr anl)))))
					(let*
						((src (list 'Lsyl 'anl (h 1)))
							(out0
								(list 'Lmpd (list 'mpbird (sApp 'bkS_srcExit (zb 'anll) (zb 'anlr) (h 4) (list 'mEqTrd (zb 'anrl) (h 3)) (zb 'anrr)) 'anr) (list 'Lsyl 'eal (h 12)))))
						(let*
							((blk (list 'mpbird (list 'Lsyl 'irt_elCong (list 'sylc 'ir_pairEq (h 5) (list 'sylc 'ir_pairEq (h 8) (h 10)))) (sApp 'p4cS_fblockIn src (h 2)))))
							(let*
								((den (list 'Lsyl '(!! iex v) (list 'Lsyl '(!! iex e) (list 'iand (h 6) (list 'Lsyl '(!! iex S) (list 'Lsyl '(!! iex b) (list 'iand (list 'iand blk (h 9)) (list 'Lsyl '(!! iex s0) (list 'iand (h 11) out0))))))))))
								(let* ((run (list 'mpbird '(La1i ir_machineRun) (list 'iand (list 'Lsyl 'anr (list 'Lsyl 'anrr src)) (list 'mpbird '(La1i ir_denRun) den))))) (with-dummies (aux1 aux2) (sExps 12 (sElim '(z n t) (list 'Lmpd '(La1i bkS_fexitEx) (sElim '(o1) (list 'Lsyl '(!! iex c2) (list 'Lsyl '(!! iex o1) (list 'iand (list 'iand (h 7) run) 'anr)))))))))))))))
		# Congruences in the node position
		(theorem F p4cS_fxaCongN ((L N N2 X class)) #"N = N2 -> p4c_xa L N X = p4c_xa L N2 X"
			'(Taddeq2d @ Tmuleq2d @ Lsyl wrCode_theCong @ !! mAbsCond aux1 @ aneq2d @ !! exeqd aux2 @ aneq2d @ aneq2d @
				Lsyl Teqeq2 Lid))
		(theorem F p4cS_ftyCongT ((L J M T T2 N Y class))
			#"T = T2 -> (p4c_ty L J M T N Y <-> p4c_ty L J M T2 N Y)"
			'(oreqd
				(oreqd (!! exeqd aux1 @ aneq2d @ aneq1d @ Lsyl Teqeq2 @ Lsyl bkS_fenCongT Lid)
					(!! exeqd aux2 @ aneqd (aneq1d @ Lsyl lit_belowLen Lid)
						(aneq1d @ Lsyl Teqeq2 @ Lsyl bkS_fenCongT Lid)))
				(!! exeqd aux3 @ aneq1d @ aneq2d @ Lsyl Teqeq1 @ Lsyl Taddeq1 @ Lsyl bkS_fenCongT Lid)))
		(theorem F p4cS_fframeCongT ((L D J M T T2 class) (g m set))
			#"T = T2 -> (p4c_frame L D J M T g m <-> p4c_frame L D J M T2 g m)"
			'(!! aleqd aux1 @ imeqd (Lsyl lit_belowLen @ Lsyl bkS_fenCongT Lid) @ !! exeqd aux2 @ !! exeqd aux3 @ aneqd
				(aneq2d @ Lsyl p4cS_ftyCongT Lid)
				(aneq2d @ bkS_frdD (Lsyl p4cS_fxaCongN @ Lsyl bkS_fenCongT Lid) (La1i mEqId))))
		(theorem F p4cS_fhereCongT ((L D class) (c0 set) (J M T T2 class) (g w s m set))
			#"T = T2 -> (p4c_here L D c0 J M T g w s m <-> p4c_here L D c0 J M T2 g w s m)"
			'(aneqd (Lsyl bkS_fsrcCong @ Lsyl bkS_fnodeCongT Lid) (aneq1d @ Lsyl p4cS_fframeCongT Lid)))
		# The frame at a node with the same environment size and the static types kept
		(def F local p4cS_ftyImp ((L J M T M2 T2 class) (dummy N Y set)) wff
			#"A. N A. Y (pNat N -> p4c_ty L J M T N Y -> p4c_ty L J M2 T2 N Y)")
		(theorem F p4cS_frameKeep ((L D J M T M2 T2 class) (g m set))
			#"bk_en L J M2 T2 = bk_en L J M T -> p4cS_ftyImp L J M T M2 T2 -> p4c_frame L D J M T g m -> p4c_frame L D J M2 T2 g m"
			(mm1-proof
				(let* ((h (lambda (k) (list 'Lsyl (sH 3 k) 'anl))) (ni '(Lsyl indNatCv (Lsyl anl anr))))
					(refine
						(sExps 3
							(list 'Lmpd (sH 3 3)
								(list '!! 'alimd 'i (list 'bkS_fimim2 (list 'mpbid (list 'Lsyl 'lit_belowLen (h 1)) 'anr) (list '!! 'eximd 'x (list '!! 'eximd 'y (list 'animd (list 'anim2d (list 'Lmpd ni (list 'Lsyl 'eal (list 'Lsyl 'eal (h 2))))) (list 'anim2d (list 'bi1d (list 'bkS_frdD (list 'Lsyl 'p4cS_fxaCongN (list 'opsSym (h 1))) '(La1i mEqId)))))))))))))))
		# Frozen interface: source transitions at the node level
		# The start: block 0, node 0 with the loaded image
		# An argument of static type `Y`: its value and the encoded value in its frame cell
		(theorem F p4cS_fcbv ((bound i j set) (P (wff i)) (Q (wff j)) (h #"j =s i -> (Q <-> P)")) #"E. i P -> E. j Q"
			'(!! eex i (!! put j (exp (mpbird (Lsyl h anl) anr)))))
		(theorem F p4cS_argTy ((L J M T X Y class) (bound n set))
			#"p4c_arg L J M T X Y -> E. n (X = bk_num n /\ (paLT n (bk_en L J M T) /\ p4c_ty L J M T n Y))"
			(let*
				((ty '(mpbid (!! exeqd f (!! exeqd a (!! exeqd k (aneq1d (Lsyl Teqeq1 anr))))) (Lsyl anr anl)))
					(new `(!! eximd i (anim2d (anim2d (exp (orrd ,ty)))))) (old (lambda (i) `(!! eximi ,i (anim2 (anim2 orl)))))
					(e '(bi2i mSetEq)) (node `(Lsyl bkS_nCongT ,e))
					(cbv
						`(!! p4cS_fcbv i j
							(aneqd (aneqd (Lsyl bkS_sbelowCong Lid) (Lsyl bkS_nisOpCong ,node))
								(aneqd (Lsyl Teqeq1 (Lsyl Taddeq1 (Lsyl Taddeq1 (bkS_nenCongT ,e)))) (Lsyl p4cS_nresCong ,node))))))
				(with-dummies (aux1 aux2 aux3 aux4)
					`(eori (!! eximi n (anim2 (anim2 (orim (orim ,(old 'i) ,(old 'j)) Lid))))
						(!! eex o (Lmpd anl (!! eximd n (anim2d (anim2d (syl6 orl (orimd ,new (syl6 ,cbv ,new))))))))))))
		(theorem F p4c_hereArg ((L D class) (c0 set) (J M T class) (g w s m x set) (Y class) (bound v set))
			#"p4c_here L D c0 J M T g w s m -> p4c_arg L J M T x Y -> E. v (ir_look g x v /\ (p4c_val L D Y v /\ a64_rd m (p4c_xa L (bk_en L J M T) x) (p4c_enc L D Y v)))"
			(mm1-proof
				(let*
					((here '(Lsyl anll anl)) (xe '(Lsyl anrl anl)) (lt '(Lsyl anl (Lsyl anrr anl)))
						(tyY '(Lsyl anr (Lsyl anrr anl))) (nth '(Lsyl anll anr)) (ty2 '(Lsyl anlr anr))
						(val '(Lsyl anrl anr)) (rd '(Lsyl anrr anr)))
					(let* ((fin (sApp 'bkS_fltFin lt '(La1i bkS_enNat))))
						(let* ((nn (list 'Lsyl 'indNatCv fin)))
							(let* ((ye (sApp 'p4cS_tyFun nn ty2 tyY)))
								(let* ((body (list 'iand (list 'mpbird (sApp 'bkS_lookNth nn xe) nth) (list 'iand (list 'mpbid (list 'Lsyl 'p4cS_fvalCong ye) val) (list 'mpbid (list 'bkS_frdD (list 'Lsyl 'p4cS_fxaCong (list 'opsSym xe)) (list 'Lsyl 'p4cS_fencCong ye)) rd))))) (let* ((cfin (sApp 'bkS_fltFin '(Lsyl anl anrr) '(La1i bkS_enNat)))) (refine (sExps 2 (list 'Lmpd (list 'Lsyl 'p4cS_argTy (sH 2 2)) (sElim '(n) (list 'Lmpd (list 'Lmpd (list 'iand cfin '(Lsyl anl anrr)) (list 'Lsyl '(!! eal n) '(Lsyl anrl anll))) (list '!! 'eximd 'v (sElim '(y2) body)))))))))))))))
		# Writes outside the environment's frame cells and the tables keep the position
		(theorem F p4cS_ftabsWr ((L D class) (w m m2 set) (C X class))
			#"p4c_ok L D -> p4c_tabs L D w m -> a64_wr m (p4c_ca L C) X m2 -> pNat C -> paLT C bk_fs -> p4c_tabs L D w m2"
			(mm1-proof
				(let* ((q (lambda (k) (sQ '(l l) 5 k))))
					(let* ((nr '(Lsyl indNatCv (Lsyl anl anlr))) (ni '(Lsyl indNatCv (Lsyl anl anr))))
						(let* ((nIn (list 'sylc 'pAddNat (list 'sylc 'pMulNat nr '(La1i pTheNat)) ni)))
							(let*
								((keep (sApp 'p4cS_fkeepHi (list 'Lsyl 'anl (q 1)) (q 3) (q 4) (list 'sylc 'pAddNat '(La1i tu40) nIn) (sApp 'wrW_ltAddR (q 4) nIn (q 5)))))
								(with-dummies (aux1 aux2 aux3) (sExps 5 (list 'Lmpd (sH 5 2) (list '!! 'alimd 'r (list '!! 'alimd 'i (list 'bkS_fim2 (list '!! 'eximd 'x (list '!! 'eximd 'h (list '!! 'eximd 'y (list 'anim2d (list 'anim2d keep)))))))))))))))))
		(theorem F p4cS_fcellLt ((D C class)) #"pNat C -> paLT C bk_fs -> paLT C (bk_ncells (p4_old D))"
			(with-dummies (aux1 aux2 aux3) '(exp (Lmpd anr (Lmpd (La1i (pMulNat bkL_lenNat pTheNat)) (Lsyl wrW_ltAddR anl))))))
		(theorem F p4c_worldWr ((L D class) (w m m2 set) (C X class))
			#"p4c_ok L D -> p4c_world L D w m -> a64_wr m (p4c_ca L C) X m2 -> pNat C -> paLT C bk_fs -> p4c_world L D w m2"
			(sExps 5
				`(iand ,(sApp 'p4cS_ftabsWr (sH 5 1) `(Lsyl anl ,(sH 5 2)) (sH 5 3) (sH 5 4) (sH 5 5))
					,(sApp 'p4cM_memsWr `(Lsyl anr ,(sH 5 2)) (sH 5 3) (sH 5 4) (sApp 'p4cS_fcellLt (sH 5 4) (sH 5 5))))))
		(theorem F p4c_hereWr ((L D class) (c0 set) (J M T class) (g w s m m2 set) (C X class))
			#"p4c_ok L D -> p4c_here L D c0 J M T g w s m -> a64_wr m (p4c_ca L C) X m2 -> pNat C -> ~ paLT C (bk_en L J M T) -> paLT C bk_fs -> p4c_here L D c0 J M T g w s m2"
			(sExps 6
				(list 'iand (list 'Lsyl 'anl (sH 6 2))
					(list 'iand
						(sApp 'p4cS_frameWr (list 'Lsyl 'anl (sH 6 1)) (sH 6 3) (sH 6 4) (sH 6 5)
							(list 'Lsyl 'anrl (sH 6 2)))
						(sApp 'p4c_worldWr (sH 6 1) (list 'Lsyl 'anrr (sH 6 2)) (sH 6 3) (sH 6 4) (sH 6 6))))))
		(theorem F p4cS_ftyCongN ((L J M T N N2 Y class))
			#"N = N2 -> (p4c_ty L J M T N Y <-> p4c_ty L J M T N2 Y)"
			'(oreqd
				(oreqd (!! exeqd aux1 @ aneq2d @ aneq1d @ Lsyl Teqeq1 @ Lsyl Taddeq1 @ Lsyl Taddeq2 Lid)
					(!! exeqd aux2 @ aneq2d @ aneq1d @ Lsyl Teqeq1 @ Lsyl Taddeq1 @ Lsyl Taddeq2 Lid))
				(!! exeqd aux3 @ aneq1d @ aneq2d @ Lsyl Teqeq2 @ Lsyl Taddeq1 Lid)))
		(def F local p4cS_ftyShift ((L J M T M2 T2 class) (dummy N Y set)) wff
			#"A. N A. Y (pNat N -> p4c_ty L J M T N Y -> p4c_ty L J M2 T2 (ms N) Y)")
		(def F local p4cS_fslotP ((L D J M T class) (g m i set) (dummy x y set)) wff
			#"E. x E. y ((bk_nth g i x /\ p4c_ty L J M T i y) /\ (p4c_val L D y x /\ a64_rd m (p4c_xa L (bk_en L J M T) (bk_num i)) (p4c_enc L D y x)))")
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
								((case0 (sIexs '(x y0) (list 'iand (list 'iand (list 'mpbid '(Lsyl bkS_LnthCongJ anr) (list 'Lsyl 'bkS_nthZero (hD 7))) (list 'mpbid '(Lsyl p4cS_ftyCongN anr) (hD 4))) (list 'iand (hD 5) (list 'mpbird (list 'bkS_frdD (list 'mEqTrd '(Lsyl p4cS_fxaCong (Lsyl bkS_fnumCong (Lsyl Teqcom anr))) (sApp 'p4c_xaCell '(La1i pZeroNat) nEn eq0)) '(La1i mEqId)) (list 'Lsyl 'bk_wrRd (hD 6))))))))
								(let* ((ltj (list 'ordSuccDown njE nEn (list 'mpbid (list 'Lsyl 'word_ltCongL ieqE) (list 'mpbid (list 'Lsyl 'ordLtCongR (hE 2)) '(Lsyl anr anlr)))))) (let* ((xa1 (sApp 'p4c_xaCell njF '(Lsyl indNatCv anrl) '(Lsyl anl anrr))) (xa2 (sApp 'p4c_xaCell niF '(Lsyl indNatCv anrl) (list 'mEqTrd (list 'Lsyl 'Taddeq1 (list 'Taddeq2d ieqF)) (list 'mEqTrd (list 'Lsyl 'Taddeq1 (list 'DaddS2 '(Lsyl indNatCv anrl) njF)) (list 'mEqTrd (list 'DaddS1 (list 'sylc 'pAddNat '(Lsyl indNatCv anrl) njF) '(La1i tu1)) (list 'mEqTrd '(Tsuceqd (Lsyl anl anrr)) (list 'opsSym (hF 2))))))))) (let* ((rd (list 'exp (list 'mpbird (list 'bkS_frdD (list 'Lsyl xa2 'anl) '(La1i mEqId)) (list 'Lmpd (list 'mpbid (list 'bkS_frdD (list 'Lsyl xa1 'anl) '(La1i mEqId)) 'anr) (sApp 'p4cS_fkeepLo (list 'Lsyl (hF 1) 'anl) (list 'Lsyl (hF 6) 'anl) (list 'La1i 'bkS_enNat) '(Lsyl indNatCv (Lsyl anrl anl)) '(Lsyl anr (Lsyl anrr anl)))))))) (let* ((caseP (sElim '(j) (list 'Lmpd (sApp 'bkS_fslot nEn njE ltj) (sElim '(s1) (list 'Lmpd (list 'Lmpd (list 'iand '(Lsyl anrl anl) (list 'Lsyl ltj 'anl)) (list 'Lsyl '(!! eal j) (hF 8))) (list '!! 'eximd 'x1 (list '!! 'eximd 'y1 (list 'animd (list 'animd (list 'bi2d (list 'bitrd (list 'Lsyl 'bkS_LnthCongJ ieqF) (sApp 'bkS_nthSucc njF (hF 7)))) (list 'syld (list 'Lmpd njF (list 'Lsyl 'eal (list 'Lsyl 'eal (hF 3)))) (list 'bi1d (list 'Lsyl 'p4cS_ftyCongN (list 'Lsyl 'Teqcom ieqF))))) (list 'anim2d rd)))))))))) (if (= which 0) case0 caseP)))))))))))
		(theorem F p4cS_fpush0 ((L D J M T M2 T2 class) (g g2 m m2 i set) (bound x y0 set))
			#"p4c_src L D -> bk_en L J M2 T2 = ms (bk_en L J M T) -> p4cS_ftyShift L J M T M2 T2 -> p4c_ty L J M2 T2 mz y0 -> p4c_val L D y0 x -> a64_wr m (p4c_ca L (bk_en L J M T)) (p4c_enc L D y0 x) m2 -> zOp x g g2 -> p4c_frame L D J M T g m -> word_below (bk_en L J M2 T2) i -> mz = i -> p4cS_fslotP L D J M2 T2 g2 m2 i"
			(sExps 10 (sPushPart 0)))
		(theorem F p4cS_fpushS ((L D J M T M2 T2 class) (g g2 m m2 i set) (bound x y0 set))
			#"p4c_src L D -> bk_en L J M2 T2 = ms (bk_en L J M T) -> p4cS_ftyShift L J M T M2 T2 -> p4c_ty L J M2 T2 mz y0 -> p4c_val L D y0 x -> a64_wr m (p4c_ca L (bk_en L J M T)) (p4c_enc L D y0 x) m2 -> zOp x g g2 -> p4c_frame L D J M T g m -> word_below (bk_en L J M2 T2) i -> paLT mz i -> p4cS_fslotP L D J M2 T2 g2 m2 i"
			(sExps 9 (sPushPart 1)))
		(theorem F p4cS_framePush ((L D J M T M2 T2 class) (g g2 m m2 set) (bound x y0 set))
			#"p4c_src L D -> bk_en L J M2 T2 = ms (bk_en L J M T) -> p4cS_ftyShift L J M T M2 T2 -> p4c_ty L J M2 T2 mz y0 -> p4c_val L D y0 x -> a64_wr m (p4c_ca L (bk_en L J M T)) (p4c_enc L D y0 x) m2 -> zOp x g g2 -> p4c_frame L D J M T g m -> p4c_frame L D J M2 T2 g2 m2"
			(mm1-proof
				(let*
					((hs
							(lambda (f)
								(list 'exp (sApp f (sQ '(l l) 8 1) (sQ '(l l) 8 2) (sQ '(l l) 8 3) (sQ '(l l) 8 4) (sQ '(l l) 8 5) (sQ '(l l) 8 6) (sQ '(l l) 8 7) (sQ '(l l) 8 8) 'anlr 'anr)))))
					(with-dummies (aux1 aux2)
						(sExps 8
							(list '!! 'iald 'i
								(list 'exp (list 'Lmpd '(Lsyl bkS_TzeroLe (Lsyl indNatCv (Lsyl anl anr))) (list 'eord (hs 'p4cS_fpush0) (hs 'p4cS_fpushS))))))))))
		(theorem F p4cS_ftyCongM ((L J M M2 T N Y class))
			#"M = M2 -> (p4c_ty L J M T N Y <-> p4c_ty L J M2 T N Y)"
			'(oreqd
				(oreqd
					(!! exeqd aux1 @ aneqd (aneq1d @ Lsyl lit_belowLen Lid)
						(aneq1d @ Lsyl Teqeq2 @ bkS_nenCongM Lid))
					(!! exeqd aux2 @ aneqd (aneq2d @ Lsyl bkS_nisOpCong @ Lsyl bkS_nCongM Lid)
						(aneqd
							(Teqeqd (Lsyl Taddeq1 @ Lsyl Taddeq1 @ bkS_nenCongM Lid) (bkS_nenCongM Lid))
							(Lsyl p4cS_nresCong @ Lsyl bkS_nCongM Lid))))
				(!! exeqd aux3 @ aneq1d @ aneq2d @ Lsyl Teqeq1 @ Lsyl Taddeq1 @ bkS_nenCongM Lid)))
		(theorem F p4cS_fframeCongM ((L D J M M2 T class) (g m set))
			#"M = M2 -> (p4c_frame L D J M T g m <-> p4c_frame L D J M2 T g m)"
			'(!! aleqd aux1 @ imeqd (Lsyl lit_belowLen @ bkS_nenCongM Lid) @ !! exeqd aux2 @ !! exeqd aux3 @ aneqd
				(aneq2d @ Lsyl p4cS_ftyCongM Lid)
				(aneq2d @ bkS_frdD (Lsyl p4cS_fxaCongN @ bkS_nenCongM Lid) (La1i mEqId))))
		(theorem F p4cS_fhereCongM ((L D class) (c0 set) (J M M2 T class) (g w s m set))
			#"M = M2 -> (p4c_here L D c0 J M T g w s m <-> p4c_here L D c0 J M2 T g w s m)"
			'(aneqd (Lsyl bkS_fsrcCong @ Lsyl bkS_nCongM Lid) (aneq1d @ Lsyl p4cS_fframeCongM Lid)))
		# Advancing past an operation at an explicit next node `(M2, T2)`
		(theorem F p4cS_fadv
			((L D class) (c0 J set) (M T M2 T2 class) (g w s m k g2 m2 set) (bound x y0 s2 set))
			#"p4c_ok L D -> p4c_here L D c0 J M T g w s m -> bk_node L J M2 T2 = k -> bk_en L J M2 T2 = ms (bk_en L J M T) -> p4cS_ftyShift L J M T M2 T2 -> p4c_ty L J M2 T2 mz y0 -> p4c_val L D y0 x -> a64_wr m (p4c_ca L (bk_en L J M T)) (p4c_enc L D y0 x) m2 -> zOp x g g2 -> bkS_fstep L (bk_node L J M T) g w s k g2 w -> paLT (bk_en L J M T) bk_fs -> E. s2 p4c_here L D c0 J M2 T2 g2 w s2 m2"
			(mm1-proof
				(let* ((h (lambda (k) (sH 11 k))))
					(refine
						(sExps 11
							(list 'Lmpd (sApp 'bkS_fnext (list 'Lsyl 'anl (h 2)) (h 10) (h 3))
								(list '!! 'eximd 's2 (list 'exp (list 'iand 'anr (list 'iand (list 'Lsyl (sApp 'p4cS_framePush (list 'Lsyl 'anl (h 1)) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9) (list 'Lsyl 'anrl (h 2))) 'anl) (list 'Lsyl (sApp 'p4c_worldWr (h 1) (list 'Lsyl 'anrr (h 2)) (h 8) '(La1i bkS_enNat) (h 11)) 'anl)))))))))))
		# Advancing past an operation to `(bk_fwM M T, bk_fwT T)`
		(theorem F p4cS_fadvW ((L D class) (c0 J M T g w s m f a k g2 m2 set) (bound x y0 s2 set))
			#"p4c_ok L D -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f a k -> p4c_resTy (bk_node L J M T) y0 -> p4c_val L D y0 x -> a64_wr m (p4c_ca L (bk_en L J M T)) (p4c_enc L D y0 x) m2 -> zOp x g g2 -> bkS_fstep L (bk_node L J M T) g w s k g2 w -> paLT (bk_en L J M T) bk_fs -> E. s2 p4c_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(mm1-proof
				(let* ((h (lambda (k) (list 'Lsyl (sH 11 k) 'anl))))
					(let*
						((nM (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (h 2))))
							(nT (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (h 3))))
							(isOp (list 'Lsyl 'bkS_isOpI (h 5))) (up2 (lambda (p) (list 'Lsyl p 'anll)))
							(tr
								(lambda (r eM eT) (list 'Lmpd r (list '!! 'eximd 's2 (list 'exp (list 'mpbid (list 'bitrd (list 'Lsyl 'p4cS_fhereCongM (list 'Lsyl eM 'anl)) (list 'Lsyl 'p4cS_fhereCongT (list 'Lsyl eT 'anl))) 'anr)))))))
						(let* ((cT '(Lsyl bkS_nCongT anr)))
							(let* ((nd0 (list 'mEqTrd (list 'opsSym cT) (h 5))))
								(let* ((cz (tr (sApp 'p4cS_fadv (h 1) (h 4) (sApp 'bkS_nodeNextS nM (list 'orld nd0)) (list 'mEqTrd (sApp 'bkS_enOpS nM (list 'Lsyl 'bkS_isOpI nd0)) (list 'Tsuceqd '(bkS_nenCongT (Lsyl Teqcom anr)))) (list '!! 'iald 'N7 (list '!! 'iald 'Y7 (list 'exp (list 'exp (sApp 'p4cS_tyOpS (up2 nM) (up2 (list 'Lsyl 'bkS_isOpI nd0)) 'anlr (list 'mpbid (list 'Lsyl 'p4cS_ftyCongT (up2 'anr)) 'anr)))))) (sApp 'p4cS_tyResS nM (list 'mpbid (list 'Lsyl 'p4cS_nresCong cT) (h 6))) (h 7) (h 8) (h 9) (h 10) (h 11)) '(opsSym (Lsyl wr_iteT anr)) '(opsSym (Lsyl wr_iteT anr)))) (cn (tr (sApp 'p4cS_fadv (h 1) (h 4) (sApp 'bkS_nodeNextT nM nT (list 'orld (h 5))) (sApp 'bkS_enOpT nM nT isOp) (list '!! 'iald 'N7 (list '!! 'iald 'Y7 (list 'exp (list 'exp (sApp 'p4cS_tyOpT (up2 nM) (up2 nT) (up2 isOp) 'anlr 'anr))))) (sApp 'p4cS_tyResT nM nT (h 6)) (h 7) (h 8) (h 9) (h 10) (h 11)) '(opsSym (Lsyl wr_iteF anr)) '(opsSym (Lsyl wr_iteF anr))))) (refine (sExps 11 (list 'casesd (list 'exp cz) (list 'exp cn)))))))))))
		(theorem F p4cS_fokS1 ((L D J M T class) (f a l set))
			#"f = ir_fConst1 l -> p4cS_fokC L D J M T f a -> bkS_fk1 f a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (sOkSel 0)))
		(theorem F p4cS_fokS64 ((L D J M T class) (f a l set))
			#"f = ir_fConst64 l -> p4cS_fokC L D J M T f a -> bkS_fk2 f a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (sOkSel 1)))
		(theorem F p4cS_fokSAddr ((L D J M T class) (f a v s set))
			#"f = ir_fAddr v s -> p4cS_fokC L D J M T f a -> bkS_fk4 L f a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5) (sOkSel 5)))
		(theorem F p4cS_fokSTab ((L D J M T class) (f a h e set))
			#"f = ir_fTable h e -> p4cS_fokC L D J M T f a -> bkS_fk5 (p4_old D) f a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (sOkSel 6)))
		(theorem F p4cS_fokSGet ((L D J M T class) (f a e set))
			#"f = ir_fGet e -> p4cS_fokC L D J M T f a -> p4cS_fk6 L J M T f a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5) (sOkSel 7)))
		(theorem F p4cU_fokSLt ((L D J M T class) (f a set))
			#"f = ir_fLtU64 -> p4cS_fokC L D J M T f a -> p4cS_fk3 L J M T f a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5) (sOkSel 8)))
		(theorem F p4cS_fokSEq ((L D J M T class) (f a set))
			#"f = ir_fEq64 -> p4cS_fokC L D J M T f a -> p4cS_fk3 L J M T f a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5) (sOkSel 2)))
		(theorem F p4cS_fokSAdd ((L D J M T class) (f a set))
			#"f = ir_fAdd64 -> p4cS_fokC L D J M T f a -> p4cS_fk3 L J M T f a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5) (sOkSel 3)))
		(theorem F p4cS_fokSSub ((L D J M T class) (f a set))
			#"f = ir_fSub64 -> p4cS_fokC L D J M T f a -> p4cS_fk3 L J M T f a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5) (sOkSel 4)))
		# What a byte operation's support says, and the operations that are not byte operations
		(def F local p4cS_fnew ((f set) (dummy h set)) wff
			#"E. h f = ir_fMem h \/ ((f = ir_fShr32 \/ f = ir_fShl32 \/ f = ir_fTrunc8) \/ f = ir_fZext8 \/ p4c_load f)")
		(def F local p4cS_fhas ((L D J M T X class) (dummy r set)) wff #"E. r p4c_direct L D J M T X r")
		(def F local p4cS_fnewC ((L D J M T class) (f a set) (dummy h r x y set)) wff
			#"E. h ((f = ir_fMem h /\ a = cz) /\ E. r (word_below (p4_nh D) r /\ p4_handle D r = h)) \/ ((f = ir_fShr32 \/ f = ir_fShl32 \/ f = ir_fTrunc8) /\ E. x (a = ir_l1 x /\ p4c_arg L J M T x (ir_tWord ir_w64))) \/ (f = ir_fZext8 /\ E. x (a = ir_l1 x /\ p4c_arg L J M T x (ir_tWord ir_w8))) \/ (p4c_load f /\ E. x E. y (a = ir_l2 x y /\ (p4cS_fhas L D J M T x /\ p4c_arg L J M T y (ir_tWord ir_w64))))")
		(theorem F p4cS_fnewT ((L D J M T class) (f a f1 a1 set)) #"f1 = f -> a1 = a -> p4cS_fnewC L D J M T f1 a1 -> p4cS_fnewC L D J M T f a"
			(with-dummies (aux1 aux2 aux3 aux4)
				(let ((F% '(Lsyl Teqeq1 anl)) (A '(Lsyl Teqeq1 anr)))
					`(exp
						(bi1d
							(oreqd (oreqd (oreqd (exeqd (aneq1d (aneqd ,F% ,A))) (aneqd (oreqd (oreqd ,F% ,F%) ,F%) (exeqd (aneq1d ,A))))
									(aneqd ,F% (exeqd (aneq1d ,A)))) (aneqd (oreqd ,F% ,F%) (exeqd (exeqd (aneq1d ,A))))))))))
		(theorem F p4cS_fnewE ((L D J M T class) (f a k set))
			#"p4c_op1 L D J M T -> bk_node L J M T = ir_op f a k -> paLT (bk_en L J M T) bk_fs /\ p4cS_fnewC L D J M T f a"
			(let ((inj '(Lsyl sem_injO (mEqTrd (opsSym (Lsyl anr anl)) anrl))))
				(with-dummies (aux1 aux2 aux3 aux4)
					(sExps 2
						`(Lmpd anl
							,(sElim '(f1 a1 k1)
									`(iand (Lsyl anl anrr)
										,(sApp 'p4cS_fnewT `(Lsyl (bi2i mSetEq) (Lsyl anll ,inj)) `(Lsyl (bi2i mSetEq) (Lsyl anlr ,inj)) '(Lsyl anr anrr)))))))))
		# An operation node fits the frame, and is supported as an old operation or as a byte operation
		(theorem F p4cS_fopC ((L D class) (J M T f a k set))
			#"p4c_src L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> bk_node L J M T = ir_op f a k -> paLT (bk_en L J M T) bk_fs /\ (p4cS_fokC L D J M T f a \/ p4cS_fnewC L D J M T f a)"
			(let ((E (lambda (th or) `(exp (Lmpd (sylc ,th anr (Lsyl ,(sH 5 5) anl)) (La1i (anim2 ,or)))))))
				(sExps 5 `(Lmpd ,(apply sApp `(p4cS_fopOk ,@(map (lambda (k) (sH 5 k)) '(1 2 3 4 5)))) (eord ,(E 'p4cS_fokE 'orl) ,(E 'p4cS_fnewE 'orr))))))
		(theorem F p4cS_fnewK ((L D J M T class) (f a set)) #"p4cS_fnewC L D J M T f a -> p4cS_fnew f"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
				'(eori (eori (eori (Lsyl orl (!! eximi h anll)) (Lsyl orr (Lsyl orl (Lsyl orl anl)))) (Lsyl orr (Lsyl orl (Lsyl orr anl))))
					(Lsyl orr (Lsyl orr anl)))))
		(theorem F p4cS_foldK
			((bound h set) (A class) (f set) (n1 #"~ A = ir_fMem h") (n2 #"~ A = ir_fShr32") (n3 #"~ A = ir_fShl32") (n4 #"~ A = ir_fTrunc8")
				(n5 #"~ A = ir_fZext8") (n6 #"~ A = ir_fLoad8") (n7 #"~ A = ir_fLoad64"))
			#"f = A -> ~ p4cS_fnew f"
			(let* ((no (lambda (n up) `(sylc absurd (La1i ,n) (mEqTrd (opsSym ,(sUp up 'anl)) anr)))) (n (lambda (k) `(exp ,(no k 1)))))
				`(inotda (Lmpd anr (eord ,(sElim '(h) (no 'n1 1)) (eord (eord (eord (eord ,(n 'n2) ,(n 'n3)) ,(n 'n4)) ,(n 'n5)) (eord ,(n 'n6) ,(n 'n7))))))))
		(define (ne a b) (apart (list a) (list b)))
		(define (old-tag a) `(!! p4cS_foldK h8 ,@(map (λ (b) (ne a b)) '(ir_fMem ir_fShr32 ir_fShl32 ir_fTrunc8 ir_fZext8 ir_fLoad8 ir_fLoad64))))
		(theorem F p4cS_fokK ((L D J M T class) (f a set)) #"p4cS_fokC L D J M T f a -> ~ p4cS_fnew f"
			(let ((t old-tag))
				(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
					`(eori
						(eori
							(eori
								(eori (eori (!! eex l (Lsyl ,(t 'ir_fConst1) anll)) (!! eex l (Lsyl ,(t 'ir_fConst64) anll)))
									(Lsyl (eori (eori (eori ,(t 'ir_fEq64) ,(t 'ir_fAdd64)) ,(t 'ir_fSub64)) ,(t 'ir_fLtU64)) anl))
								(!! eex v (!! eex s (Lsyl ,(t 'ir_fAddr) anll)))) (!! eex h (!! eex e (Lsyl ,(t 'ir_fTable) anll))))
						(!! eex e (Lsyl ,(t 'ir_fGet) anl))))))
		(theorem F p4cS_fokO ((L D class) (J M T f a k set))
			#"p4c_src L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> bk_node L J M T = ir_op f a k -> ~ p4cS_fnew f -> paLT (bk_en L J M T) bk_fs /\ p4cS_fokC L D J M T f a"
			(let ((E (apply sApp `(p4cS_fopC ,@(map (lambda (k) (sH 6 k)) '(1 2 3 4 5))))))
				(sExps 6 `(iand (Lsyl anl ,E) (Lmpd (Lsyl anr ,E) (eord (La1i Lid) (exp (sylc absurd ,(sUp 1 (sH 6 6)) (Lsyl p4cS_fnewK anr)))))))))
		(theorem F p4cS_fokN ((L D class) (J M T f a k set))
			#"p4c_src L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> bk_node L J M T = ir_op f a k -> p4cS_fnew f -> paLT (bk_en L J M T) bk_fs /\ p4cS_fnewC L D J M T f a"
			(let ((E (apply sApp `(p4cS_fopC ,@(map (lambda (k) (sH 6 k)) '(1 2 3 4 5))))))
				(sExps 6 `(iand (Lsyl anl ,E) (Lmpd (Lsyl anr ,E) (eord (exp (sylc absurd (Lsyl p4cS_fokK anr) ,(sUp 1 (sH 6 6)))) (La1i Lid)))))))
		# Advancing past an operation with result `x` written encoded at type `y0`
		(theorem F p4cS_fadvV ((L D class) (c0 J M T g w s m f a k m2 set) (bound x y0 g2 s2 set))
			#"p4c_ok L D -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f a k -> paLT (bk_en L J M T) bk_fs -> bkS_fstepX L (bk_node L J M T) g w s k x -> E. y0 (p4c_resTy (bk_node L J M T) y0 /\ (p4c_val L D y0 x /\ a64_wr m (p4c_ca L (bk_en L J M T)) (p4c_enc L D y0 x) m2)) -> E. g2 E. s2 p4c_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(mm1-proof
				(let* ((h (lambda (k) (list 'Lsyl (sH 7 k) 'anll))) (yf '(Lsyl anr anl)))
					(refine
						(sExps 7
							(sElim '(y0)
								(list 'Lmpd '(La1i (! orderedPairExists x g g2)) (list '!! 'eximd 'g2 (list 'exp (sApp 'p4cS_fadvW (h 1) (h 2) (h 3) (h 4) (h 5) (list 'Lsyl 'anl yf) (list 'Lsyl 'anl (list 'Lsyl 'anr yf)) (list 'Lsyl 'anr (list 'Lsyl 'anr yf)) 'anr (sApp 'bkS_fstepXY (h 7) 'anr) (h 6)))))))))))
		(theorem F p4cS_fresI ((X Y class) (f a k set)) #"X = ir_op f a k -> bkS_fresC f Y -> p4c_resTy X Y"
			'(syl6 orl bkS_fresI))
		# A type with head `t` is not one of a heap
		(define (no-mem t s)
			`(!! iald w9
				(exp
					(sylc absurd (Lsyl (bkS_fhd ,(if (= t 0) 'ir_czIsSet (if (= t 1) 'ir_catS1 'ir_catS3)) ir_catS2 ,s ir_setIsSet ,(sNumNe t 2)) (Lsyl anr anl))
						anr))))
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
							
							(fhd3 (list 'bkS_fhd 'ir_czIsSet 'ir_catS3 wS 'ir_catPS (sNumNe 0 3))))
						(let*
							((opeq (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (c5 (h 9)) (list 'sylc 'ir_pairEq (c5 aeq) '(La1i mEqId))))))
							(let*
								((step (list '!! 'iald 'z (list '!! 'iald 'n (list '!! 'iald 't (sExps 5 (sApp (if (= w 1) 'bkS_srcConst1 'bkS_srcConst64) (sH 5 2) (sH 5 3) (c5 wbl) (list 'mEqTrd (sH 5 4) (list 'mEqTrd (c5 (h 5)) opeq)) (sH 5 5))))))) (yb (list 'iand (sApp 'p4cS_fresI (b (h 5)) (sOr 7 (+ w 0) (list 'iand (list 'Lsyl '(!! iex l) (b (h 9))) 'anr))) (list 'iand (list 'iand (list 'iand (list '!! 'put 'y8 (list 'exp (list '!! 'put 'x8 (list 'exp (list 'iand '(iand (Lsyl (bi2i mSetEq) anrl) (Lsyl (bi2i mSetEq) anl)) (list 'mpbird (list 'Lsyl (if (= w 1) 'bkS_valW1 'bkS_valW64) '(mEqTrd (Lsyl (bi2i mSetEq) anrl) (Lsyl anr (Lsyl anr anr)))) (list 'mpbid '(Lsyl bkS_sbelowCong (Lsyl eqcom anl)) (list 'Lsyl (b wbl) '(Lsyl anr anr))))))))) (list '!! 'iald 'w9 (list '!! 'iald 'e9 (list 'exp (list 'sylc 'absurd (list 'Lsyl fhd3 '(Lsyl anr anl)) 'anr))))) (no-mem 0 wS)) (list 'mpbird (list 'Lsyl 'bkS_fwrCongX (list 'mEqTrd '(Lsyl p4cS_fencCong anr) (list 'La1i (list 'p4cS_encWord wS)))) (b (h 8)))))))
								(sExps 9 (list 'Lmpd (sApp (if (= w 1) 'p4cS_fokS1 'p4cS_fokS64) (sH 9 9) (sH 9 7)) (sElim '(l1) (sApp 'p4cS_fadvV (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) step (list 'Lmpd (list 'La1i (list 'ir_pairIsSet 'ir_czIsSet wS)) (list '!! 'eximd 'y0 (list 'exp yb)))))))))))))
		(theorem F p4cS_fimm1 ((L D class) (c0 J M T g w s m f a k m2 set) (bound l g2 s2 set))
			#"p4c_ok L D -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f a k -> paLT (bk_en L J M T) bk_fs -> p4cS_fokC L D J M T f a -> a64_wr m (p4c_ca L (bk_en L J M T)) l m2 -> f = ir_fConst1 l -> E. g2 E. s2 p4c_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (sImmWord 1)))
		(theorem F p4cS_fimm64 ((L D class) (c0 J M T g w s m f a k m2 set) (bound l g2 s2 set))
			#"p4c_ok L D -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f a k -> paLT (bk_en L J M T) bk_fs -> p4cS_fokC L D J M T f a -> a64_wr m (p4c_ca L (bk_en L J M T)) l m2 -> f = ir_fConst64 l -> E. g2 E. s2 p4c_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (sImmWord 2)))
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
								((blkv (list 'Lsyl '(!! iex b) (list 'mpbid (list 'Lsyl 'irt_elCong (list 'sylc 'ir_pairEq e1 (list 'sylc 'ir_pairEq e2 '(La1i mEqId)))) (list 'mpbid (list 'Lsyl 'irt_elCong (list 'sylc 'ir_pairEq (list 'Lsyl 'anl parts) (list 'sylc 'ir_pairEq (list 'Lsyl 'anrl parts) (list 'Lsyl 'anrr parts)))) (sApp 'p4cS_fblockIn (list 'Lsyl 'anl (h 1)) (list 'Lsyl 'anl R)))))))
								(let* ((step (list '!! 'iald 'z (list '!! 'iald 'n (list '!! 'iald 't (sExps 5 (if (= kind 5) (sApp 'bkS_srcAddr (sH 5 2) (sH 5 3) (c5 blkv) (list 'mEqTrd (sH 5 4) (list 'mEqTrd (c5 (h 5)) opeq)) (sH 5 5)) (sApp 'bkS_srcTable (sH 5 2) (sH 5 3) (list 'mEqTrd (sH 5 4) (list 'mEqTrd (c5 (h 5)) opeq)) (sH 5 5)))))))) (isY (if (= kind 5) '(ir_pairIsSet ir_catS1 ir_setIsSet) '(ir_pairIsSet ir_catS3 (ir_pairIsSet ir_catS2 ir_setIsSet)))) (y8 '(mEqTrd (Lsyl (bi2i mSetEq) anrl) (Lsyl anr (Lsyl anr anr)))) (fhd13 `(bkS_fhd ir_catS1 ir_catS3 ir_setIsSet ir_catPS ,(sNumNe 1 3))) (fhd31 `(bkS_fhd ir_catS3 ir_catS1 (ir_pairIsSet ir_catS2 ir_setIsSet) ir_setIsSet ,(sNumNe 3 1)))) (let* ((res (sApp 'p4cS_fresI (b (h 5)) (sOr 7 kind (list 'Lsyl (if (= kind 5) '(!! iex v) '(!! iex h)) (list 'Lsyl (if (= kind 5) '(!! iex q) '(!! iex e)) (list 'iand (b (h 9)) 'anr)))))) (ival (if (= kind 5) (list 'mpbird (list 'Lsyl '(ax_mp ir_setIsSet ir_valCode) y8) (list 'mpbird '(Lsyl bkS_sblkCong anl) (list 'Lsyl (b blkv) '(Lsyl anr anr)))) (list 'Lsyl '(ax_mp ir_setIsSet (ax_mp ir_catS2 ir_valTable)) y8))) (decl (if (= kind 5) (list '!! 'iald 'w9 (list '!! 'iald 'e9 (list 'exp (list 'sylc 'absurd (list 'Lsyl fhd13 '(Lsyl anr anl)) 'anr)))) (let* ((ee (list 'Lsyl 'anr (list 'Lsyl '(ax_mp ir_setIsSet (ax_mp ir_setIsSet (ax_mp ir_setIsSet (ax_mp ir_catS2 ir_pairInjC)))) (list 'sylc '(bkS_fhdEq ir_catS3 (ir_pairIsSet ir_catS2 ir_setIsSet) ir_catPS) '(Lsyl anr anl) 'anr)))) (bb (lambda (p) (list 'Lsyl p '(Lsyl anl anl))))) (list '!! 'iald 'w9 (list '!! 'iald 'e9 (list 'exp (list 'Lsyl '(!! iex r) (list 'iand (bb '(Lsyl anl anr)) (list 'iand (list 'mEqTrd (bb '(Lsyl anrl anr)) (bb e1)) (list 'mEqTrd (bb '(Lsyl anrr anr)) (list 'mEqTrd (bb e2) ee))))))))))) (enc (if (= kind 5) '(Lsyl wr_iteT (Lsyl (!! iex q) anr)) (list 'mEqTrd (list 'Lsyl 'wr_iteF (list '!! 'nexd 's9 (list 'Lsyl fhd31 'anr))) (list 'Lsyl 'wr_iteT (list 'Lmpd '(La1i ir_catS2) (list '!! 'eximd 'a8 (list 'exp (list 'Lsyl '(!! iex e) (list 'mEqTrd '(Lsyl anr anl) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq '(Lsyl ir_eqcom anr) '(La1i mEqId))))))))))))) (let* ((yb (list 'iand res (list 'iand (list 'iand (list 'iand (list '!! 'put 'y8 (list 'exp (list '!! 'put 'x8 (list 'exp (list 'iand '(iand (Lsyl (bi2i mSetEq) anrl) (Lsyl (bi2i mSetEq) anl)) ival))))) decl) (if (= kind 5) (no-mem 1 'ir_setIsSet) (no-mem 3 '(ir_pairIsSet ir_catS2 ir_setIsSet)))) (list 'mpbird (list 'Lsyl 'bkS_fwrCongX enc) (b (h 8))))))) (sExps 9 (list 'Lmpd (sApp (if (= kind 5) 'p4cS_fokSAddr 'p4cS_fokSTab) (sH 9 9) (sH 9 7)) (sElimC (if (= kind 5) '(v1 s1) '(h1 e1)) (if (= kind 5) '(j b) '(r)) (sApp 'p4cS_fadvV (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) step (list 'Lmpd (list 'La1i isY) (list '!! 'eximd 'y0 (list 'exp yb))))))))))))))))
		(theorem F p4cS_fimmA ((L D class) (c0 J M T g w s m f a k m2 set) (bound v q g2 s2 set))
			#"p4c_ok L D -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f a k -> paLT (bk_en L J M T) bk_fs -> p4cS_fokC L D J M T f a -> a64_wr m (p4c_ca L (bk_en L J M T)) (p4c_cv L v) m2 -> f = ir_fAddr v q -> E. g2 E. s2 p4c_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (sImmPtr 5)))
		(theorem F p4cS_fimmT ((L D class) (c0 J M T g w s m f a k m2 set) (bound h e g2 s2 set))
			#"p4c_ok L D -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f a k -> paLT (bk_en L J M T) bk_fs -> p4cS_fokC L D J M T f a -> a64_wr m (p4c_ca L (bk_en L J M T)) (p4c_ta L D (bk_tix (p4_old D) h)) m2 -> f = ir_fTable h e -> E. g2 E. s2 p4c_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (sImmPtr 6)))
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
								
								(fhd3 (list 'bkS_fhd 'ir_czIsSet 'ir_catS3 wS 'ir_catPS (sNumNe 0 3)))
								(wc (if (= op 0) (list 'Lsyl 'anr (list 'Lsyl 'anl (hb 12))) (if (= op 1) (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anl (hb 12)))) (list 'Lmpd (hb 12) '(eord (exp (Lsyl bkS_sc1Below (Lsyl anr anr))) (exp (Lsyl bkS_sczBelow (Lsyl anr anr)))))))))
							(let*
								((step (list '!! 'iald 'z (list '!! 'iald 'n (list '!! 'iald 't (sExps 5 (list 'Lmpd (sApp (if (= op 0) 'bkS_srcAdd (if (= op 1) 'bkS_srcSub (if (= op 2) 'bkS_srcEq 'bkU_srcLt))) (sH 5 2) (sH 5 3) (list 'Lsyl (S13 7) (sH 5 1)) (list 'Lsyl (S13 8) (sH 5 1)) (list 'Lsyl (S13 9) (sH 5 1)) (list 'Lsyl (S13 10) (sH 5 1)) teq (sH 5 5)) (list 'Lcom12 (list '!! 'eex 'c9 (list 'Lcom12 (list '!! 'eximd 'g2 (list '!! 'eximd 's2 (list 'exp (list 'iand (list 'iand (list 'mpbid (list 'Lsyl 'opCongA (list 'Lsyl '(bi1i mSetEq) ceq)) '(Lsyl anlr anr)) '(Lsyl anrl anr)) '(Lsyl anrr anr)))))))))))))) (yb (list 'iand (sApp 'p4cS_fresI (list 'Lsyl n5 'anl) (if (>= op 2) (sOr 7 3 (list 'iand (list (if (= op 2) 'orld 'orrd) (list 'Lsyl (S13 11) 'anl)) 'anr)) (sOr 7 4 (list 'iand (list (if (= op 0) 'orld 'orrd) (list 'Lsyl (S13 11) 'anl)) 'anr)))) (list 'iand (list 'iand (list 'iand (list '!! 'put 'y8 (list 'exp (list '!! 'put 'x8 (list 'exp (list 'iand '(iand (Lsyl (bi2i mSetEq) anrl) (Lsyl (bi2i mSetEq) anl)) (list 'mpbird (list 'Lsyl (if (>= op 2) 'bkS_valW1 'bkS_valW64) '(mEqTrd (Lsyl (bi2i mSetEq) anrl) (Lsyl anr (Lsyl anr anr)))) (list 'mpbid '(Lsyl bkS_sbelowCong (Lsyl eqcom anl)) (list 'Lsyl wc '(Lsyl anr anr))))))))) (list '!! 'iald 'w9 (list '!! 'iald 'e9 (list 'exp (list 'sylc 'absurd (list 'Lsyl fhd3 '(Lsyl anr anl)) 'anr))))) (no-mem 0 wS)) (list 'mpbird (list 'Lsyl 'bkS_fwrCongX (list 'mEqTrd '(Lsyl p4cS_fencCong anr) (list 'La1i (list 'p4cS_encWord wS)))) (hb 13))))))
								(sExps 13 (list 'Lmpd '(La1i ir_catL2S) (sElim '(a9) (sApp 'p4cS_fadvV (S13 1) (S13 2) (S13 3) (S13 4) n5 (S13 6) step (list 'Lmpd (list 'La1i (list 'ir_pairIsSet 'ir_czIsSet wS)) (list '!! 'eximd 'y0 (list 'exp yb)))))))))))))
		(theorem F p4cS_fbinA ((L D class) (c0 J M T g w s m f x y k va vb m2 set) (bound c g2 s2 set))
			#"p4c_ok L D -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f (ir_l2 x y) k -> paLT (bk_en L J M T) bk_fs -> ir_look g x va -> ir_look g y vb -> word_below word_mod64 va -> word_below word_mod64 vb -> f = ir_fAdd64 -> word_addAt word_mod64 va vb c -> a64_wr m (p4c_ca L (bk_en L J M T)) c m2 -> E. g2 E. s2 p4c_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (sBin 0)))
		(theorem F p4cS_fbinS ((L D class) (c0 J M T g w s m f x y k va vb m2 set) (bound c g2 s2 set))
			#"p4c_ok L D -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f (ir_l2 x y) k -> paLT (bk_en L J M T) bk_fs -> ir_look g x va -> ir_look g y vb -> word_below word_mod64 va -> word_below word_mod64 vb -> f = ir_fSub64 -> word_subAt word_mod64 va vb c -> a64_wr m (p4c_ca L (bk_en L J M T)) c m2 -> E. g2 E. s2 p4c_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (sBin 1)))
		(theorem F p4cS_fbinE ((L D class) (c0 J M T g w s m f x y k va vb m2 set) (bound c g2 s2 set))
			#"p4c_ok L D -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f (ir_l2 x y) k -> paLT (bk_en L J M T) bk_fs -> ir_look g x va -> ir_look g y vb -> word_below word_mod64 va -> word_below word_mod64 vb -> f = ir_fEq64 -> (va = vb /\ c = c1 \/ ~ va = vb /\ c = cz) -> a64_wr m (p4c_ca L (bk_en L J M T)) c m2 -> E. g2 E. s2 p4c_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (sBin 2)))
		(theorem F p4cU_fbinLt ((L D class) (c0 J M T g w s m f x y k va vb m2 set) (bound c g2 s2 set))
			#"p4c_ok L D -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f (ir_l2 x y) k -> paLT (bk_en L J M T) bk_fs -> ir_look g x va -> ir_look g y vb -> word_below word_mod64 va -> word_below word_mod64 vb -> f = ir_fLtU64 -> (paLT va vb /\ c = c1 \/ ~ paLT va vb /\ c = cz) -> a64_wr m (p4c_ca L (bk_en L J M T)) c m2 -> E. g2 E. s2 p4c_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (sBin 3)))
		# Word arguments of a binary operation, and the written value is the source result
		(theorem F p4cS_fvalW64 ((L D class) (v set))
			#"p4c_val L D (ir_tWord ir_w64) v -> word_below word_mod64 v"
			(with-dummies (aux1 aux2 aux3 aux4 aux5) '(Lsyl (! bkS_fvalW64 L (p4_old D) v) anl)))
		(theorem F p4cS_fargCong ((L J M T X X2 Y class))
			#"X = X2 -> (p4c_arg L J M T X Y <-> p4c_arg L J M T X2 Y)"
			(with-dummies (aux1) '(oreqd bkS_fargCong (!! exeqd o @ aneq1d @ !! exeqd n @ aneq1d @ Lsyl Teqeq1 Lid))))
		(theorem F p4cS_fwordArg ((L D class) (c0 set) (J M T class) (g w s m x va set))
			#"p4c_here L D c0 J M T g w s m -> p4c_arg L J M T x (ir_tWord ir_w64) -> ir_look g x va -> word_below word_mod64 va"
			(sExps 3
				(list 'Lmpd (sApp 'p4c_hereArg (sH 3 1) (sH 3 2))
					(sElim '(v9)
						(list 'mpbid
							(list 'Lsyl 'bkS_sbelowCong (list 'Lsyl 'eqcom (list 'sylc 'ir_lookFun (list 'Lsyl (sH 3 3) 'anl) '(Lsyl anl anr))))
							'(Lsyl p4cS_fvalW64 (Lsyl anrl anr)))))))
		(theorem F p4cS_fbinArgs ((L D class) (c0 set) (J M T class) (g w s m f a x y va vb set))
			#"p4c_here L D c0 J M T g w s m -> a = ir_l2 x y -> p4cS_fk3 L J M T f a -> ir_look g x va -> ir_look g y vb -> word_below word_mod64 va /\ word_below word_mod64 vb"
			(mm1-proof
				(let*
					((xy
							(list 'Lsyl 'ir_catL2E
								(list 'mEqTrd '(opsSym (Lsyl anl anr)) (list 'Lsyl (sH 5 2) 'anl)))))
					(refine
						(sExps 5
							(list 'Lmpd (list 'Lsyl 'anr (sH 5 3))
								(sElim '(x1 y1) (list 'iand (sApp 'p4cS_fwordArg (list 'Lsyl (sH 5 1) 'anl) (list 'mpbid (list 'Lsyl 'p4cS_fargCong (list 'Lsyl 'anl xy)) '(Lsyl anrl anr)) (list 'Lsyl (sH 5 4) 'anl)) (sApp 'p4cS_fwordArg (list 'Lsyl (sH 5 1) 'anl) (list 'mpbid (list 'Lsyl 'p4cS_fargCong (list 'Lsyl 'anr xy)) '(Lsyl anrr anr)) (list 'Lsyl (sH 5 5) 'anl))))))))))
		# Straight-line nodes: the result stored in frame cell `en` gives the position at the next node
		# A handle of a declared heap
		(define (clash a b p) `(p4c_clash ,(ne a b) ,p anr))
		(theorem F p4cS_fnewM ((L D J M T class) (f a h set) (bound r set))
			#"f = ir_fMem h -> p4cS_fnewC L D J M T f a -> a = cz /\ E. r (word_below (p4_nh D) r /\ p4_handle D r = h)"
			(let ((no (λ (b) `(exp ,(clash 'ir_fMem b '(Lsyl anl anl))))))
				(with-dummies (aux1 aux2) `(exp
					(Lmpd anr
						(eord
							(eord
								(eord
									,(sElim '(h1)
										`(iand (Lsyl anlr anr)
											(mpbid (Lsyl (!! exeqd r (aneq2d (Lsyl Teqeq2 Lid))) (sylc (bkS_fhdEq ir_catS9 ir_setIsSet ir_setIsSet) (Lsyl anll anr) (Lsyl anl anl))) (Lsyl anr anr))))
									(syl5 anl (eord (eord ,(no 'ir_fShr32) ,(no 'ir_fShl32)) ,(no 'ir_fTrunc8)))) (syl5 anl ,(no 'ir_fZext8)))
							(syl5 anl (eord ,(no 'ir_fLoad8) ,(no 'ir_fLoad64)))))))))
		# The result type of a byte operation
		(theorem F p4cS_fextN ((X Y class) (f a k set) (bound h set))
			#"X = ir_op f a k -> ((f = ir_fLoad8 \/ f = ir_fTrunc8) /\ Y = ir_tWord ir_w8) \/ (((f = ir_fZext8 \/ f = ir_fShr32 \/ f = ir_fShl32 \/ f = ir_fLoad64) /\ Y = ir_tWord ir_w64) \/ E. h (f = ir_fMem h /\ Y = ir_tMem ir_w64)) -> p4c_extraTy X Y"
			(let*
				((e (lambda (p) `(opsSym (Lsyl (bi2i mSetEq) ,p)))) (F% '(Lsyl Teqeq1 Lid)))
				`(exp
					(Lsyl Lid
						(!! put f1
							(exp
								(!! put a1
									(exp
										(!! put k1
											(exp
												(iand
													(mEqTrd (Lsyl anl (Lsyl anr (Lsyl anr anr)))
														(sylc ir_pairEq (La1i mEqId)
															(sylc ir_pairEq ,(e '(Lsyl anl (Lsyl anr anr))) (sylc ir_pairEq ,(e '(Lsyl anl anr)) ,(e 'anl)))))
													(mpbid
														(Lsyl (oreqd (aneq1d (oreqd ,F% ,F%)) (oreqd (aneq1d (oreqd (oreqd (oreqd ,F% ,F%) ,F%) ,F%)) (!! exeqd h (aneq1d ,F%)))) ,(e '(Lsyl anl (Lsyl anr anr))))
														(Lsyl anr (Lsyl anr (Lsyl anr anr)))))))))))))))
		(theorem F p4cS_fresN ((X Y class) (f a k set) (bound h set))
			#"X = ir_op f a k -> ((f = ir_fLoad8 \/ f = ir_fTrunc8) /\ Y = ir_tWord ir_w8) \/ (((f = ir_fZext8 \/ f = ir_fShr32 \/ f = ir_fShl32 \/ f = ir_fLoad64) /\ Y = ir_tWord ir_w64) \/ E. h (f = ir_fMem h /\ Y = ir_tMem ir_w64)) -> p4c_resTy X Y"
			'(syl6 orr p4cS_fextN))
		# The heap argument of a byte access has heap type
		(theorem F p4cS_defAtO ((L J M T X A B class)) #"A = B -> (p4c_defAt L J M T X A <-> p4c_defAt L J M T X B)"
			(let ((E '(aneq2d (aneq2d (Lsyl Teqeq1 Lid)))))
				`(!! exeqd n (aneq2d (aneq2d (oreqd (!! exeqd i ,E) (!! exeqd i ,E)))))))
		(theorem F p4cS_dirArg ((L D J M T X class) (r set)) #"p4c_direct L D J M T X r -> p4c_arg L J M T X (ir_tMem ir_w64)"
			(let ((id '(La1i mEqId)))
				`(Lmpd anr
					,(sElim '(h k1)
						`(Lmpd (La1i (ir_pairIsSet ir_n9IsSet ir_setIsSet))
							,(sElim '(f0)
								`(Lmpd (La1i ir_czIsSet)
									,(sElim '(a0)
										`(Lmpd (La1i (ir_pairIsSet ir_czIsSet (ir_pairIsSet ir_setIsSet (ir_pairIsSet ir_setIsSet ir_setIsSet))))
											,(sElim '(o)
												`(orrd
													(Lsyl (!! iex o)
														(iand
															(mpbid
																(Lsyl p4cS_defAtO (opsSym (mEqTrd anr (sylc ir_pairEq ,id (sylc ir_pairEq ,(sUp 2 'anr) (sylc ir_pairEq ,(sUp 1 'anr) ,id))))))
																,(sUp 3 'anrr))
															(sylc (!! p4cS_fextN h) anr (orrd (orrd (Lsyl (!! iex h) (iand ,(sUp 2 'anr) ,id))))))))))))))))))
		(theorem F p4cS_encMem ((L D W X class) (hW #"ir_isSet W")) #"p4c_enc L D (ir_tMem W) X = p4c_ha L D (p4c_hix D X)"
			(let ((other (lambda (k t) (tags-ne 2 'hW k t))))
				`(Teqtr (ax_mp (!! nexi s ,(other 1 'ir_setIsSet)) wr_iteF) @ Teqtr
					(ax_mp (!! nexi w (!! nexi e ,(other 3 '(ir_pairIsSet ir_setIsSet ir_setIsSet)))) wr_iteF)
					(ax_mp (ax_mp hW (!! eximi w (sylc ir_pairEq (La1i mEqId) ir_eqcom))) wr_iteT))))
		# The handle of a declared heap
		(theorem F p4cS_fvalMem ((L D class) (h set) (bound r set)) #"E. r (word_below (p4_nh D) r /\ p4_handle D r = h) -> p4c_val L D (ir_tMem ir_w64) h"
			`(iand
				(iand
					(Lmpd (La1i (ir_pairIsSet ir_n2IsSet ir_n2IsSet))
						(!! eximd y
							(exp (!! put x (exp (iand (iand (Lsyl anr anr) (Lsyl (bi2i mSetEq) anl)) (Lmpd (Lsyl anr anr) (La1i (ax_mp ir_n2IsSet ir_valMem)))))))))
					(!! iald w (!! iald e (exp (sylc absurd (La1i ,(tags-ne 2 'ir_n2IsSet 3 '(ir_pairIsSet ir_setIsSet ir_setIsSet))) anr)))))
				(!! iald w (exp anl))))
		(theorem F p4cS_fimmM ((L D class) (c0 J M T g w s m f a k m2 set) (bound h g2 s2 set))
			#"p4c_ok L D -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f a k -> paLT (bk_en L J M T) bk_fs -> p4cS_fnewC L D J M T f a -> a64_wr m (p4c_ca L (bk_en L J M T)) (p4c_ha L D (p4c_hix D h)) m2 -> f = ir_fMem h -> E. g2 E. s2 p4c_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(let*
				((h (lambda (k) (sH 9 k))) (E (sApp '(!! p4cS_fnewM r) (h 9) (h 7)))
					(hM `(Lmpd (Lsyl anr ,E) ,(sElim '(r) `(mEqTrd (opsSym anrr) (Lmpd anrl (Lsyl (!! eal r) (Lsyl anr (Lsyl p4cL_srcHeaps (Lsyl anl ,(sUp 1 (h 1)))))))))))
					(base (lambda (p) `(Lsyl ,p ,(sH 5 1)))) (op '(sylc ir_pairEq (La1i mEqId)))
					(node `(mEqTrd ,(sH 5 4) (mEqTrd ,(base (h 5)) (,@op (sylc ir_pairEq (mEqTrd ,(base (h 9)) (,@op ,(base hM))) (sylc ir_pairEq ,(base `(Lsyl anl ,E)) (La1i mEqId)))))))
					(step `(!! iald z (!! iald n (!! iald t
						,(sExps 5
							(sApp '(p4cB_node0 (ir_pairIsSet ir_n9IsSet ir_czIsSet)) `(mpbid (Lsyl fem_opCongX (opsSym ,(base hM))) (La1i fem_opMem))
								(sH 5 2) (sH 5 3) node (sH 5 5)))))))
					(u (lambda (k) (sUp 1 (h k)))))
				(with-dummies (aux1 aux2 aux3) (sExps 9
					(sApp 'p4cS_fadvV (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) step
						`(Lmpd (La1i (ir_pairIsSet ir_n2IsSet ir_n2IsSet))
							(!! eximd y0
								(exp
									(iand ,(sApp 'p4cS_fresN (u 5) `(Lsyl orr (Lsyl orr (Lsyl (!! iex h) (iand ,(u 9) anr)))))
										(iand (mpbird (Lsyl p4cS_fvalCong anr) (Lsyl p4cS_fvalMem (Lsyl anr ,(sUp 1 E))))
											(mpbird (Lsyl bkS_fwrCongX (mEqTrd (Lsyl p4cS_fencCong anr) (La1i (p4cS_encMem ir_n2IsSet)))) ,(u 8))))))))))))
		(theorem F p4c_advImm
			((L D class) (c0 J M T g w s m f a k set) (V class) (m2 set) (bound g2 s2 set))
			#"p4c_ok L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f a k -> p4c_immV L D f V -> a64_wr m (p4c_ca L (bk_en L J M T)) V m2 -> E. g2 E. s2 p4c_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(let*
				((at (lambda (th tag up veq hf)
							(let*
								((h (lambda (k) (sUp up (sH 8 k)))) (E (sApp (if tag 'p4cS_fokO 'p4cS_fokN) `(Lsyl anl ,(h 1)) (h 2) (h 3) (h 4) (h 6)
											(if tag `(Lsyl ,(old-tag tag) ,hf) `(Lsyl orl (Lsyl (!! iex h5) ,hf))))))
								(sApp th (h 1) (h 3) (h 4) (h 5) (h 6) `(Lsyl anl ,E) `(Lsyl anr ,E) `(mpbid (Lsyl bkS_fwrCongX ,veq) ,(h 8)) hf)))))
				(with-dummies () (sExps 8
					`(Lmpd ,(sH 8 7)
						(eord
							(eord
								(eord
									,(sElim '(l5)
										`(Lmpd (Lsyl anl anr) (eord (exp ,(at 'p4cS_fimm1 'ir_fConst1 2 '(Lsyl anr anlr) 'anr)) (exp ,(at 'p4cS_fimm64 'ir_fConst64 2 '(Lsyl anr anlr) 'anr)))))
									,(sElim '(v5 s5) (at 'p4cS_fimmA 'ir_fAddr 1 'anrr 'anrl)))
								,(sElim '(h5 e5) (at 'p4cS_fimmT 'ir_fTable 1 'anrr 'anrl)))
							,(sElim '(h5) (at 'p4cS_fimmM #f 1 'anrr 'anrl))))))))
		(theorem F p4c_advBin
			((L D class) (c0 J M T g w s m f x y k va vb set) (R class) (m2 set) (bound g2 s2 set))
			#"p4c_ok L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f (ir_l2 x y) k -> ir_look g x va -> ir_look g y vb -> (f = ir_fAdd64 /\ R = a64_wrap (pAdd va vb) \/ f = ir_fSub64 /\ (x_word R /\ a64_wrap (pAdd vb R) = va) \/ f = ir_fEq64 /\ (va = vb /\ R = u1 \/ ~ va = vb /\ R = mz) \/ f = ir_fLtU64 /\ bk_ltResult va vb R) -> a64_wr m (p4c_ca L (bk_en L J M T)) R m2 -> E. g2 E. s2 p4c_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(mm1-proof
				(let* ((H (lambda (k) (list 'Lsyl (sH 10 k) 'anl))))
					(let*
						((nd
								(list 'mEqTrd (H 6) '(sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (opsSym anr) (La1i mEqId)))))))
						(let*
							((E (lambda (tag)
								(sApp 'p4cS_fokO (list 'Lsyl 'anl (list 'Lsyl (H 1) 'anl)) (list 'Lsyl (H 2) 'anl) (list 'Lsyl (H 3) 'anl) (list 'Lsyl (H 4) 'anl) (list 'Lsyl nd 'anl)
									`(Lsyl ,(old-tag tag) (Lsyl anl anr))))))
							(let*
								((br (lambda (tag fok shc kind rc) (let* ((C (lambda (p) (list 'Lsyl p 'anl))) (B2 (lambda (k) (list 'Lsyl (sH 10 k) '(Lsyl anl (Lsyl anl anl)))))) (let* ((args (sApp 'p4cS_fbinArgs (C (H 5)) '(Lsyl anr anl) (sApp fok '(Lsyl anl anr) (list 'Lsyl 'anr (E tag))) (C (H 7)) (C (H 8))))) (list 'exp (list 'Lmpd shc (sElim '(c) (sApp kind (B2 1) (B2 3) (B2 4) (B2 5) (B2 6) (list 'Lsyl 'anl (list 'Lsyl (E tag) 'anl)) (B2 7) (B2 8) (list 'Lsyl 'anl (list 'Lsyl args 'anl)) (list 'Lsyl 'anr (list 'Lsyl args 'anl)) '(Lsyl anl (Lsyl anr anl)) 'anr (list 'mpbid (list 'Lsyl 'bkS_fwrCongX rc) (B2 10)))))))))))
								(let* ((args0 (lambda (tag fok) (sApp 'p4cS_fbinArgs (list 'Lsyl (H 5) 'anl) '(Lsyl anr anl) (sApp fok '(Lsyl anl anr) (list 'Lsyl 'anr (E tag))) (list 'Lsyl (H 7) 'anl) (list 'Lsyl (H 8) 'anl))))) (with-dummies () (sExps 10 (list 'Lmpd '(La1i ir_catL2S) (sElim '(a9) (list 'Lmpd (H 9) (list 'eord (list 'eord (list 'eord (br 'ir_fAdd64 'p4cS_fokSAdd (list 'Lsyl 'bkS_shcAdd (args0 'ir_fAdd64 'p4cS_fokSAdd)) 'p4cS_fbinA (sApp 'bkS_fRadd '(Lsyl anr (Lsyl anr anl)) 'anr)) (br 'ir_fSub64 'p4cS_fokSSub (list 'Lsyl 'bkS_shcSub (args0 'ir_fSub64 'p4cS_fokSSub)) 'p4cS_fbinS (sApp 'bkS_fRsub '(Lsyl anl (Lsyl anr (Lsyl anr anl))) '(Lsyl anr (Lsyl anr (Lsyl anr anl))) 'anr))) (br 'ir_fEq64 'p4cS_fokSEq 'bkS_shcEq 'p4cS_fbinE (sApp 'bkS_fReq '(Lsyl anr (Lsyl anr anl)) 'anr))) (br 'ir_fLtU64 'p4cU_fokSLt 'bkS_shcEq 'p4cU_fbinLt (sApp 'bkS_fReq '(Lsyl anr (Lsyl anr anl)) 'anr)))))))))))))))
		# Tables: declared element types are value types; a handle value is a declared handle; values of value types
		# The old part of the data
		(define (old-data src) `(Lsyl anl (Lsyl anr (Lsyl anl (Lsyl anrr ,src)))))
		(define (sTB src) `(Lsyl anr (Lsyl anr (Lsyl anr ,(old-data src)))))
		(theorem F p4cS_fdataTab ((L D class) (bound r set))
			#"p4c_src L D -> word_below (bk_nt (p4_old D)) r -> bk_valTy (bk_te (p4_old D) r)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
				`(exp (Lsyl anll (Lmpd anr (Lsyl eal ,(sTB 'anl)))))))
		(theorem F p4cS_fvalTab ((L D class) (e v set) (bound r set))
			#"p4c_val L D (ir_tTable ir_w64 e) v -> E. r (word_below (bk_nt (p4_old D)) r /\ (bk_th (p4_old D) r = v /\ bk_te (p4_old D) r = e))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5) '(Lsyl (! bkS_fvalTab L (p4_old D) e v r) anl)))
		(theorem F p4cS_fvalVT ((L D class) (y x set))
			#"bk_valTy y -> ir_val word_V (bk_prog L) y x -> p4c_val L D y x"
			(let ((no (lambda (t s n) `(sylc absurd (Lsyl (bkS_fhd ,t ir_catS2 ,s ir_setIsSet ,(sNumNe n 2)) anr) (Lsyl anr anl)))))
				(with-dummies (aux1 aux2 aux3 aux4) `(exp
					(iand (imp (! bkS_fvalVT L (p4_old D) y x))
						(!! iald w9
							(exp
								(Lmpd (Lsyl anl anl)
									(eord (eord (exp ,(no 'ir_czIsSet 'ir_czIsSet 0)) (exp ,(no 'ir_czIsSet 'ir_catS2 0)))
										,(sElim '(s9) (no 'ir_catS1 'ir_setIsSet 1)))))))))))
		# The cell `u` read by a `get` of a declared table is a value of its element type
		(theorem F p4cS_fgetVal ((L D class) (w m e vt vi u set) (bound r set))
			#"p4c_src L D -> p4c_tabs L D w m -> word_below (bk_nt (p4_old D)) r -> bk_th (p4_old D) r = vt -> bk_te (p4_old D) r = e -> paLT vi (bk_ncell (p4_old D)) -> table_cell w vt vi u -> p4c_val L D e u /\ ir_val word_V (bk_prog L) e u"
			(mm1-proof
				(let* ((G '(Lsyl anl anl)) (I '(Lsyl anr anl)))
					(let* ((H (lambda (k) (list 'Lsyl (sH 7 k) G))))
						(let*
							((h1vt (list 'mEqTrd '(Lsyl anll anr) (H 4)))
								(y1e (list 'mEqTrd '(Lsyl anl (Lsyl anrl anr)) (H 5))))
							(let*
								((cellvt (list 'mpbid (list 'sylc 'bkS_wCellCong (list 'Lsyl '(bi1i mSetEq) h1vt) I) '(Lsyl anlr anr))))
								(let* ((ux (list 'sylc 'bkS_cellFun cellvt (H 7)))) (let* ((ival (list 'mpbid (list 'sylc 'ir_valCong (list 'Lsyl '(bi1i mSetEq) y1e) (list 'Lsyl 'eqcom ux)) '(Lsyl anr (Lsyl anrl anr)))) (vty (list 'mpbid (list 'Lsyl 'bkS_fvalTyCong (H 5)) (sApp 'p4cS_fdataTab (H 1) (H 3))))) (let* ((H2 (lambda (k) (list 'Lsyl (sH 7 k) 'anl)))) (let* ((pi9 (list 'mpbird '(Lsyl word_ltCongL (Lsyl (bi2i mSetEq) anr)) (H2 6)))) (let* ((wbI (list 'iand (sApp 'bkS_fltFin pi9 '(La1i pTheNat)) pi9))) (let* ((W (list 'Lmpd wbI (list 'Lmpd (H2 3) (list 'Lsyl 'eal (list 'Lsyl 'eal (H2 2))))))) (with-dummies (aux1 aux2 aux3) (sExps 7 (list 'Lmpd (list 'La1i '(! bkS_Lcp vi i9)) (sElim '(i9) (list 'Lmpd W (sElim '(x1 h1 y1) (list 'iand (sApp 'p4cS_fvalVT vty ival) ival)))))))))))))))))))
		# The table argument of a `get` is a declared handle
		(theorem F p4cS_fgetH ((L D class) (c0 set) (J M T class) (g w s m x e vt set) (bound r set))
			#"p4c_here L D c0 J M T g w s m -> p4c_arg L J M T x (ir_tTable ir_w64 e) -> ir_look g x vt -> E. r (word_below (bk_nt (p4_old D)) r /\ (bk_th (p4_old D) r = vt /\ bk_te (p4_old D) r = e))"
			(mm1-proof
				(let*
					((vv
							(list 'Lsyl '(bi2i mSetEq)
								(list 'Lsyl 'eqcom (list 'Lsyl (list 'sylc 'ir_lookFun (list 'Lsyl (sH 3 3) 'anl) '(Lsyl anl anr)) 'anl)))))
					(refine
						(sExps 3
							(list 'Lmpd (sApp 'p4c_hereArg (sH 3 1) (sH 3 2))
								(sElim '(v9) (list 'Lmpd '(Lsyl p4cS_fvalTab (Lsyl anrl anr)) (list '!! 'eximd 'r (list 'exp (list 'iand '(Lsyl anl anr) (list 'iand (list 'mEqTrd '(Lsyl anrl anr) vv) '(Lsyl anrr anr)))))))))))))
		# `p4c_advGet` with the element type and the cell bound
		(theorem F p4cS_fgetB ((L D class) (c0 J M T g w s m x y k vt vi m2 set) (bound e u g2 s2 set))
			#"p4c_ok L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_op (ir_fGet e) (ir_l2 x y) k -> ir_look g x vt -> ir_look g y vi -> paLT vi (bk_ncell (p4_old D)) -> table_cell w vt vi u -> a64_wr m (p4c_ca L (bk_en L J M T)) (p4c_enc L D e u) m2 -> E. g2 E. s2 p4c_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(mm1-proof
				(let*
					((H (lambda (k) (list 'Lsyl (sH 11 k) 'anll))) (A '(Lsyl anr anl)) (F% 'anr)
						(up3 (lambda (p) (list 'Lsyl p 'anll))) (up4 (lambda (p) (list 'Lsyl p 'anl))))
					(let*
						((nd
								(list 'mEqTrd (H 6) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (list 'opsSym F%) (list 'sylc 'ir_pairEq (list 'opsSym A) '(La1i mEqId)))))))
						(let* ((OP (sApp 'p4cS_fokO (list 'Lsyl 'anl (H 1)) (H 2) (H 3) (H 4) nd (list 'Lsyl (old-tag 'ir_fGet) F%))))
							(let* ((E OP))
								(let* ((K6 (sApp 'p4cS_fokSGet F% (list 'Lsyl 'anr E))) (ee1 (list 'sylc '(bkS_fhdEq ir_catS7 ir_setIsSet ir_setIsSet) (up3 F%) '(Lsyl anr anl))) (xy (list 'Lsyl 'ir_catL2E (list 'mEqTrd '(opsSym (Lsyl anl anr)) (up3 A)))) (here (up3 (H 5)))) (let* ((argX (list 'mpbid (list 'Lsyl 'p4cS_fargCong (list 'Lsyl 'anl xy)) '(Lsyl anrl anr))) (argY (list 'mpbid (list 'Lsyl 'p4cS_fargCong (list 'Lsyl 'anr xy)) '(Lsyl anrr anr)))) (let* ((wWvi (list 'Lsyl '(bi2i word_W64) (sApp 'p4cS_fwordArg here argY (up3 (H 8))))) (HND (sApp 'p4cS_fgetH here argX (up3 (H 7)))) (H4 (lambda (k) (up4 (up3 (H k))))) (here4 (up4 here))) (let* ((VAL (sApp 'p4cS_fgetVal (list 'Lsyl 'anl (H4 1)) (list 'Lsyl 'anl (list 'Lsyl 'anrr here4)) '(Lsyl anl anr) '(Lsyl anrl anr) (list 'mEqTrd '(Lsyl anrr anr) (list 'opsSym (up4 ee1))) (H4 9) (H4 10))) (nd4 (up4 (up3 nd)))) (let* ((c (lambda (p) (list 'Lsyl p (sH 5 1))))) (let* ((STEP (list '!! 'iald 'z (list '!! 'iald 'n (list '!! 'iald 't (sExps 5 (sApp 'bkS_srcGet (sH 5 2) (sH 5 3) (c (H4 7)) (c (H4 8)) (c (up4 wWvi)) (c (H4 10)) (c (list 'Lsyl 'anr VAL)) (list 'mEqTrd (sH 5 4) (c (H4 6))) (sH 5 5))))))) (RES (let* ((e8 '(opsSym (Lsyl (bi2i mSetEq) anl)))) (sApp 'p4cS_fresI nd4 (sOr 7 7 (list '!! 'put 'e8 (list 'exp (list 'iand (list 'mEqTrd (list 'Lsyl (up4 (up3 F%)) 'anr) (list 'sylc 'ir_pairEq '(La1i mEqId) e8)) e8)))))))) (let* ((Y8 (list 'Lsyl '(!! iex e) (list 'iand RES (list 'iand (list 'Lsyl 'anl VAL) (H4 11)))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (sExps 11 (list 'Lmpd '(La1i ir_catL2S) (sElim '(a9) (list 'Lmpd '(La1i (ir_pairIsSet ir_catS7 ir_setIsSet)) (sElim '(f9) (list 'Lmpd K6 (sElimC '(e1) '(x1 y1) (list 'Lmpd HND (sElim '(r) (sApp 'p4cS_fadvV (H4 1) (H4 3) (H4 4) here4 nd4 (list 'Lsyl 'anl (up4 (up3 E))) STEP Y8))))))))))))))))))))))))
		(theorem F p4c_advGet ((L D class) (c0 J M T g w s m e x y k vt vi u m2 set) (bound g2 s2 set))
			#"p4c_ok L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_op (ir_fGet e) (ir_l2 x y) k -> ir_look g x vt -> ir_look g y vi -> paLT vi (bk_ncell (p4_old D)) -> table_cell w vt vi u -> a64_wr m (p4c_ca L (bk_en L J M T)) (p4c_enc L D e u) m2 -> E. g2 E. s2 p4c_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(mm1-proof
				(let*
					((H (lambda (k) (list 'Lsyl (sH 11 k) 'anll))) (EE '(Lsyl (bi2i mSetEq) (Lsyl anr anl)))
						(UU '(Lsyl (bi2i mSetEq) anr)))
					(let*
						((nd
								(list 'mEqTrd (H 6) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'opsSym EE)) '(La1i mEqId)))))
							(cell (list 'mpbird '(Lsyl bkS_bcellX anr) (H 10)))
							(wr
								(list 'mpbird (list 'Lsyl 'bkS_fwrCongX (list 'mEqTrd (list 'Lsyl 'p4cS_fencCong EE) (list 'Lsyl 'p4cS_fencCongX UU))) (H 11))))
						(refine
							(sExps 11
								(list 'Lmpd '(La1i (! bkS_Lcp e e9)) (sElim '(e9) (list 'Lmpd '(La1i (! bkS_Lcp u u9)) (sElim '(u9) (sApp 'p4cS_fgetB (H 1) (H 2) (H 3) (H 4) (H 5) nd (H 7) (H 8) (H 9) cell wr)))))))))))
		# A spine branch on the bit `c`
		(define (sBr which below kEq en tyi)
			(let* ((h (lambda (k) (sH 8 k))) (g5 (lambda (p) (list 'Lsyl p (sH 5 1)))))
				(let*
					((nM (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (h 3))))
						(hereE (list 'mpbid (list 'Lsyl 'p4cS_fhereCongT (h 4)) (h 5)))
						(nd0 (list 'mpbid (list 'Lsyl 'Teqeq1 (list 'Lsyl 'bkS_fnodeCongT (h 4))) (h 6))))
					(let*
						((notOp (list 'Lsyl 'bkS_notOpBr nd0))
							(step
								(list '!! 'iald 'z (list '!! 'iald 'n (list '!! 'iald 't (sExps 5 (list 'Lmpd (g5 (h 8)) (list 'Lsyl which (sApp 'bkS_srcBr (sH 5 2) (sH 5 3) (g5 (h 7)) (list 'Lsyl below (g5 (h 8))) (list 'mEqTrd (sH 5 4) (g5 nd0)) (sH 5 5))))))))))
						(let*
							((src2 (sApp 'bkS_fnext (list 'Lsyl 'anl hereE) step (kEq nM nd0)))
								(fr (sApp 'p4cS_frameKeep (en nM notOp) (list '!! 'iald 'N7 (list '!! 'iald 'Y7 (tyi nM notOp))) (list 'Lsyl 'anrl hereE))))
							(sExps 8
								(list 'Lmpd src2 (list '!! 'eximd 's2 (list 'exp (list 'iand 'anr (list 'iand (list 'Lsyl fr 'anl) (list 'Lsyl 'anrr (list 'Lsyl hereE 'anl)))))))))))))
		(define (sBr%m which below kEq en tyi)
			(mm1-lazy
				(let* ((h (lambda (k) (sH 8 k))) (g5 (lambda (p) (list 'Lsyl p (sH 5 1)))))
					(let*
						((nM (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (h 3))))
							(hereE (list 'mpbid (list 'Lsyl 'p4cS_fhereCongT (h 4)) (h 5)))
							(nd0 (list 'mpbid (list 'Lsyl 'Teqeq1 (list 'Lsyl 'bkS_fnodeCongT (h 4))) (h 6))))
						(let*
							((notOp (list 'Lsyl 'bkS_notOpBr nd0))
								(step (list '!! 'iald 'z (list '!! 'iald 'n (list '!! 'iald 't (sExps 5 (list 'Lmpd (g5 (h 8)) (list 'Lsyl which (sApp 'bkS_srcBr (sH 5 2) (sH 5 3) (g5 (h 7)) (list 'Lsyl below (g5 (h 8))) (list 'mEqTrd (sH 5 4) (g5 nd0)) (sH 5 5))))))))))
							(tac-bind
								(tac-bind (mm1-call kEq nM nd0) (lambda (%v39) (tac-return (sApp 'bkS_fnext (list 'Lsyl 'anl hereE) step %v39))))
								(lambda (src2) (tac-bind (tac-bind (mm1-call en nM notOp) (lambda (%v42) (tac-bind (tac-bind (tac-bind (mm1-call tyi nM notOp) (lambda (%v40) (tac-return (list '!! 'iald 'Y7 %v40)))) (lambda (%v41) (tac-return (list '!! 'iald 'N7 %v41)))) (lambda (%v43) (tac-return (sApp 'p4cS_frameKeep %v42 %v43 (list 'Lsyl 'anrl hereE))))))) (lambda (fr) (tac-return (sExps 8 (list 'Lmpd src2 (list '!! 'eximd 's2 (list 'exp (list 'iand 'anr (list 'iand (list 'Lsyl fr 'anl) (list 'Lsyl 'anrr (list 'Lsyl hereE 'anl))))))))))))))))))
		(theorem F p4c_brThen ((L D class) (c0 J M T g w s m x b d c set) (bound s2 set))
			#"p4c_ok L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> T = mz -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_br x b d -> ir_look g x c -> c = c1 -> E. s2 p4c_here L D c0 J M u1 g w s2 m"
			(with-dummies (aux1 aux2)
				(sBr 'anl 'bkS_sc1Below (lambda (nM nd0) (sApp 'bkS_nodeThen nM nd0))
					(lambda (nM notOp)
						(list 'mEqTrd '(Lsyl bkS_fenCongT (La1i Tb10))
							(sApp 'bkS_enKeepT nM '(La1i pZeroNat) notOp)))
					(lambda (nM notOp)
						(list 'exp
							(list 'syl6 '(bi1i (ax_mp (ax_mp Tb10 Teqcom) p4cS_ftyCongT))
								(sApp 'p4cS_tyKeepT (list 'Lsyl nM 'anl) '(La1i pZeroNat) (list 'Lsyl notOp 'anl) 'anr)))))))
		(theorem F p4c_brElse ((L D class) (c0 J M T g w s m x b d c set) (bound s2 set))
			#"p4c_ok L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> T = mz -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_br x b d -> ir_look g x c -> c = cz -> E. s2 p4c_here L D c0 J (ms M) mz g w s2 m"
			(with-dummies (aux1 aux2)
				(sBr 'anr 'bkS_sczBelow (lambda (nM nd0) (sApp 'bkS_nodeElse nM nd0))
					(lambda (nM notOp) (sApp 'bkS_enKeepS nM notOp))
					(lambda (nM notOp)
						(list 'exp (sApp 'p4cS_tyKeepS (list 'Lsyl nM 'anl) (list 'Lsyl notOp 'anl) 'anr))))))
		# `exit` of the bit `c`
		(theorem F p4c_exitSrc ((L D class) (c0 J set) (M T class) (g w s x c set))
			#"p4c_ok L D -> word_below (bk_nb L) J -> bk_node L J M T = ir_exit x -> bk_srcAt L c0 J (bk_node L J M T) g w s -> ir_look g x c -> bk_exits L c0 c"
			(mm1-proof
				(let* ((inE (lambda (p) (list 'Lsyl p 'anr))) (g5 (lambda (k) (list 'Lsyl (sH 5 k) 'anl))))
					(let* ((X1 (inE 'anl)) (X2 (inE 'anr)))
						(let* ((Sx (list 'Lsyl 'anll X2)) (Bx (list 'Lsyl 'anlr X2)) (Y (list 'Lsyl 'anr X2)))
							(with-dummies (aux1 aux2 aux3 aux4)
								(sExps 5 (list 'Lmpd (sH 5 4) (sElim '(v e c2 S b s0) (sApp 'p4cS_fexit (g5 1) (g5 2) (g5 3) (g5 5) (list 'Lsyl 'anll X1) (list 'Lsyl 'anlr X1) (list 'Lsyl 'anr X1) (list 'Lsyl 'anl Sx) (list 'Lsyl 'anr Sx) (list 'Lsyl 'anl Bx) (list 'Lsyl 'anr Bx) (list 'Lsyl 'anr Y) (list 'Lsyl 'anl Y)))))))))))))
