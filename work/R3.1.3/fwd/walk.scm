# Copied from R3.4b/bkt.scm for the byte backend; this is the source
(define-library (R3.1.3 fwd walk)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 fwd path) F) path:)
		(prefix (only (R3.1.3 fwd a64fwdRegs) xic-tab) a64fwdRegs:)
		(only (R3.2.3 a64 sem) bkM-lt bkM-nat)
		(only (R3.1.3 stagebe R3.2.3 bk dcell) sApp sElim sExps sH sIexs)
		(only (R3.1.3 stagebe R3.2.3 bk exec) bkx-at bkx-code)
		(only (R3.1.3 stagebe R3.2.3 x xsLib) xs-clt xs-cnat xs-dbody xs-ev)
		(only (R3.1.3 fwd path) af-and af-elim af-intro af-p af-left)
		(only (R3.1.3 fwd a64fwdShift) n1f-dex))
	(export F p4t-eq)
	(begin
		(define F (unit "R3.1.3/fwd/walk"))
		(import-unit F path:F)
		# `s` is reachable inside the block entered at its actual typed entry `c`
		(def F p4t_ready ((P class) (c s set) (dummy b e s0 sig v set)) wff
			#"E. v E. e E. sig E. b E. s0 ((zOp v e c /\ ir_block v sig b e. P /\ ir_typed word_V P e sig) /\ (ir_start b e s0 /\ yReach (ir_int word_V P) s0 s))")
		# `s` is ready to apply a table `get` or `set` with index `i`; the collected list holds the last operand first
		(def F p4t_index ((s i set) (dummy b g h k p q t v w set)) wff
			#"E. p E. b E. g E. w E. q E. k E. t E. h (ir_state p b g w q s /\ yT1 p /\ ((b = ir_pair cz (ir_kOp (ir_fGet t) k) /\ q = ir_l3 i h w) \/ (b = ir_pair cz (ir_kEff (ir_eSet t) k) /\ E. v q = ir_pair v (ir_l3 i h w))))")
		# Every table index the source applies after `c0` is in the finite prefix of `2^K` cells
		(def F p4t_range ((L D class) (c0 set) (dummy c i s set)) wff
			#"A. c A. s A. i (yReach (bk_mach L) c0 c -> p4t_ready (bk_prog L) c s -> p4t_index s i -> word_below (bk_ncell (p4_old D)) i)")
		# The image, started at rip `p` and bank `r`, makes the Linux `exit` call with status `bit` and emits nothing
		(def F p4t_nativeExit ((Y class) (p r bit set) (dummy tr set)) wff
			#"E. tr (zEmpty tr /\ p4c_run Y p r tr bit)")
		# Native position at the entry of block `J`, configuration `c`, with entry `g`, world `w`, start state `s`, memory `m`
		(def F local p4t_at ((L D class) (c0 c J g w s m set) (dummy b v set)) wff
			#"(word_below (bk_nb L) J /\ E. v (v = bk_bv L J /\ zOp v g c)) /\ (E. b (b = bk_body L J /\ ir_start b g s) /\ (p4c_mem L D m /\ p4c_here L D c0 J mz mz g w s m))")
		# The run from rip `p`, bank `r`, trace `tr` reaches the native entry of the source configuration `c`
		(def F local p4t_ent ((L D class) (c0 set) (Y class) (p r tr c set) (dummy g j k m s w set)) wff
			#"E. j E. g E. w E. s E. k E. m (p4f_seen Y p r tr (bk_addr (p4c_bs L j)) k m /\ p4t_at L D c0 c j g w s m)")
		(theorem F p4t_entCong ((L D class) (c0 set) (Y class) (p r tr c c2 set))
			#"c =s c2 -> (p4t_ent L D c0 Y p r tr c <-> p4t_ent L D c0 Y p r tr c2)"
			(with-dummies (aux1)
				'(!! exeqd j @ !! exeqd g @ !! exeqd w @ !! exeqd s @ !! exeqd k @ !! exeqd m @ aneq2d @
					aneq1d @ aneq2d @ !! exeqd v @ aneq2d opCongP)))
		(theorem F p4t_seenCongP ((I class) (p r tr set) (P P2 S M class))
			#"P = P2 -> (p4f_seen I p r tr P S M <-> p4f_seen I p r tr P2 S M)"
			'(!! exeqd n @ !! exeqd w @ !! exeqd q @ !! exeqd s @ !! exeqd m @ aneq1d @ aneq1d @ aneq2d
				Teqeq2))
		# Outer induction: native entries along the source reach, then the native exit of the exiting block
		(def F local p4t_inv ((G wff) (L D class) (c0 set) (Y class) (p r tr set) (dummy z set)) class
			#"{z | G -> yReach (bk_mach L) c0 z /\ p4t_ent L D c0 Y p r tr z}")
		(theorem F p4t_invAt ((G wff) (L D class) (c0 set) (Y class) (p r tr a set))
			#"a ec. p4t_inv G L D c0 Y p r tr <-> (G -> yReach (bk_mach L) c0 a /\ p4t_ent L D c0 Y p r tr a)"
			'(!! clabE z @ imeq2d @ aneqd reachCongR p4t_entCong))
		(theorem F p4t_invStep
			((G wff) (L D class) (c0 set) (Y class) (p r tr set) (bound x y o set)
				(seg
					#"G -> yReach (bk_mach L) c0 x -> p4t_ent L D c0 Y p r tr x -> yRun (bk_mach L) x o -> yJc o y -> p4t_ent L D c0 Y p r tr y"))
			#"x ec. p4t_inv G L D c0 Y p r tr -> yStep (bk_mach L) x y -> y ec. p4t_inv G L D c0 Y p r tr"
			(let* ((rx '(Lmpd anr anll)) (rk '(Lsyl (Lmpd anr anll) anr)))
				`(sylbi p4t_invAt
					(exp
						(sylibr p4t_invAt
							(exp
								(iand (sylc ir_reachSnoc (Lsyl anl ,rx) anlr) (Lmpd anlr (Lcom12 (!! eex o (exp (Lmpd anlr (Lmpd anll (Lmpd (Lsyl anr ,rk) (Lmpd (Lsyl anl ,rk) (Lsyl seg (Lsyl anr anr)))))))))))))))))
		(theorem F p4t_compose
			((G wff) (L D class) (c0 set) (Y class) (p r tr bit set) (bound x y o a set)
				(start #"G -> p4t_ent L D c0 Y p r tr c0")
				(seg
					#"G -> yReach (bk_mach L) c0 x -> p4t_ent L D c0 Y p r tr x -> yRun (bk_mach L) x o -> yJc o y -> p4t_ent L D c0 Y p r tr y")
				(fin
					#"G -> yReach (bk_mach L) c0 a -> p4t_ent L D c0 Y p r tr a -> yRun (bk_mach L) a o -> yExit word_V o bit -> zEmpty tr -> p4c_run Y p r tr bit"))
			#"G -> bk_exits L c0 bit -> zEmpty tr -> p4c_run Y p r tr bit"
			(let*
				((ind '(ax_mp (mpbir p4t_invAt (iand (La1i reachRefl) start)) (reachInd (p4t_invStep seg)))))
				(define ra (list 'Lmpd 'anr (list 'Lsyl '(bi1i p4t_invAt) (list 'Lsyl ind '(Lsyl anll anl)))))
				`(Lcom12
					(!! eex a
						(!! eex o
							(exp
								(Lmpd (Lsyl anr anl) (Lmpd (Lsyl anlr anl) (Lmpd (Lsyl anr ,ra) (Lmpd (Lsyl anl ,ra) (Lsyl fin anr)))))))))))
		# Native position at slot `K`: node `(j, M, T)` in phase 0 with source state `s`, reached in the block entered at `c`
		(def F local p4t_node ((L D class) (c0 set) (Y class) (p r tr c s set) (K class) (dummy M T b g j m w set)) wff
			#"E. j E. M E. T E. g E. w E. b E. m ((((word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) /\ word_below (bk_gl L j M) T) /\ (K = p4c_idx L j M T mz /\ ((pNat K /\ pNat (p4c_total L)) /\ paLT K (p4c_total L)))) /\ (p4f_seen Y p r tr (bk_addr K) b m /\ ((p4c_mem L D m /\ p4c_here L D c0 j M T g w s m) /\ p4t_ready (bk_prog L) c s)))")
		# What a run reaching outcome `o` of the current block owes: the native entry of a jump target, the native `exit`
		(def F local p4t_goal ((L D class) (c0 set) (Y class) (p r tr o set) (dummy bit d set)) wff
			#"A. d (yJc o d -> p4t_ent L D c0 Y p r tr d) /\ A. bit ((bit = mz \/ bit = u1) -> yExit word_V o bit -> zEmpty tr -> p4c_run Y p r tr bit)")
		(def F local p4t_q ((L D class) (c0 set) (Y class) (p r tr set) (K class) (dummy c o s set)) wff
			#"A. c A. s A. o (yReach (bk_mach L) c0 c -> p4t_node L D c0 Y p r tr c s K -> ir_out word_V (bk_prog L) s o -> p4t_goal L D c0 Y p r tr o)")
		(theorem F p4t_nodeK ((L D class) (c0 set) (Y class) (p r tr c s set) (K class))
			#"p4t_node L D c0 Y p r tr c s K -> (pNat K /\ pNat (p4c_total L)) /\ paLT K (p4c_total L)"
			'(!! eex j @ !! eex M @ !! eex T @ !! eex g @ !! eex w @ !! eex b @ !! eex m @ Lsyl anr @ Lsyl
				anr anl))
		(theorem F p4t_nodeCong ((L D class) (c0 set) (Y class) (p r tr c s set) (K K2 class))
			#"K = K2 -> (p4t_node L D c0 Y p r tr c s K <-> p4t_node L D c0 Y p r tr c s K2)"
			'(!! exeqd j @ !! exeqd M @ !! exeqd T @ !! exeqd g @ !! exeqd w @ !! exeqd b @ !! exeqd m @
				aneqd (aneq2d @ aneqd Teqeq1 @ aneqd (aneq1d bNatCong) word_ltCongL)
				(aneq1d @ Lsyl p4t_seenCongP bkL_addrCong)))
		(theorem F p4t_qCong ((L D class) (c0 set) (Y class) (p r tr set) (K K2 class))
			#"K = K2 -> (p4t_q L D c0 Y p r tr K <-> p4t_q L D c0 Y p r tr K2)"
			'(!! aleqd c @ !! aleqd s @ !! aleqd o @ imeq2d @ imeq1d p4t_nodeCong))
		# Inner induction on the distance of the slot to the end of the code: every node lies before a later node
		(def F local p4t_meas ((L D class) (c0 set) (Y class) (p r tr set) (X class) (dummy k set)) wff
			#"A. k (~ paLT (pAdd k X) (p4c_total L) -> p4t_q L D c0 Y p r tr k)")
		(theorem F p4t_measCong ((L D class) (c0 set) (Y class) (p r tr set) (X X2 class))
			#"X = X2 -> (p4t_meas L D c0 Y p r tr X <-> p4t_meas L D c0 Y p r tr X2)"
			'(!! aleqd k @ imeq1d @ noteqd @ Lsyl word_ltCongL Taddeq2))
		(theorem F p4t_measArith ((A B N T class))
			#"pNat A -> pNat N -> paLT A B -> ~ paLT (pAdd A (ms N)) T -> ~ paLT (pAdd B N) T"
			(let* ((e '(mEqTrd (DaddS1 anll anlr) (opsSym (DaddS2 anll anlr)))))
				(define c1
					(list 'bi1d
						(list 'Lsyl 'word_ltCongL
							(list 'mEqTrd '(Lsyl Taddeq1 (opsSym anr)) (list 'Lsyl e 'anl)))))
				(define c2
					(list 'exp
						(list 'mpbid (list 'Lsyl 'word_ltCongL (list 'Lsyl e 'anll))
							(list 'Lmpd 'anr
								(list 'Lmpd '(Lmpd anlr (sylc bkP4_ltAddR (Lsyl pSuccNat (Lsyl anll anll)) (Lsyl anlr anll))) '(Lsyl ordTrans (sylc pAddNat (Lsyl pSuccNat (Lsyl anll anll)) (Lsyl anlr anll))))))))
				`(exp (exp (con3d (Lmpd (sylc ordSuccBound anll anr) (eord (exp ,c1) (exp ,c2))))))))
		(theorem F p4t_measTop ((K T class)) #"pNat K -> pNat T -> ~ paLT (pAdd K T) T"
			(let*
				((lt1
						'(mpbid (Lsyl word_ltCongL (Dadd01 anlr))
							(Lmpd anr (sylc bkP4_ltAddR (La1i pZeroNat) anlr)))))
				`(exp
					(Lmpd (Lsyl bkS_LzeroLe anl)
						(eord
							(exp
								(mpbird (noteqd (Lsyl word_ltCongL (mEqTrd (Lsyl Taddeq1 (opsSym anr)) (Dadd01 anlr)))) (Lsyl ordIrrefl anlr)))
							(exp
								(mtd (Lsyl ordIrrefl anlr) (exp (Lmpd anr (Lmpd (Lsyl ,lt1 anl) (Lsyl ordTrans (Lsyl anlr anl))))))))))))
		(theorem F p4t_measBase ((L D class) (c0 set) (Y class) (p r tr set)) #"p4t_meas L D c0 Y p r tr mz"
			(mm1-proof
				(let* ((nd '(Lsyl p4t_nodeK anr)))
					(refine
						`(!! ax_gen k
							(!! iald c
								(!! iald s (!! iald o (a1d (exp (a1d (sylc absurd anl (mpbird (Lsyl word_ltCongL (Dadd02 (Lsyl anll ,nd))) (Lsyl anr ,nd))))))))))))))
		(theorem F p4t_measStep
			((G wff) (L D class) (c0 set) (Y class) (p r tr y set) (bound k k2 c s o set)
				(step
					#"G -> yReach (bk_mach L) c0 c -> p4t_node L D c0 Y p r tr c s k -> ir_out word_V (bk_prog L) s o -> A. k2 (paLT k k2 -> p4t_q L D c0 Y p r tr k2) -> p4t_goal L D c0 Y p r tr o"))
			#"G /\ pNat y -> p4t_meas L D c0 Y p r tr y -> p4t_meas L D c0 Y p r tr (ms y)"
			(mm1-proof
				(let* ((nk (list 'Lsyl 'anll (list 'Lsyl 'p4t_nodeK (sH 8 6)))))
					(let
						((ih
								(list '!! 'iald 'k2 (list 'exp (list 'Lmpd (sApp 'p4t_measArith nk (sH 8 2) (sH 8 8) (sH 8 4)) (list 'Lsyl '(!! eal k2) (sH 8 3)))))))
						(refine
							(list 'exp
								(list '!! 'iald 'k (list 'exp (list '!! 'iald 'c (list '!! 'iald 's (list '!! 'iald 'o (list 'exp (list 'exp (list 'exp (sApp 'step (sH 7 1) (sH 7 5) (sH 7 6) (sH 7 7) ih)))))))))))))))
		# Every node position owes the goal of every outcome it reaches, given the step of one node
		(theorem F p4t_inner
			((G wff) (L D class) (c0 set) (Y class) (p r tr set) (bound k k2 c s o set)
				(step
					#"G -> yReach (bk_mach L) c0 c -> p4t_node L D c0 Y p r tr c s k -> ir_out word_V (bk_prog L) s o -> A. k2 (paLT k k2 -> p4t_q L D c0 Y p r tr k2) -> p4t_goal L D c0 Y p r tr o"))
			#"G -> A. k p4t_q L D c0 Y p r tr k"
			(mm1-proof
				(let*
					((nd (list 'Lsyl 'p4t_nodeK (sH 4 3)))
						(ind
							'(!! interpIndD x y p4t_measCong p4t_measCong p4t_measCong p4t_measCong
								(La1i p4t_measBase) (p4t_measStep step))))
					(let ((nK (list 'Lsyl 'anll nd)))
						(let ((nT (list 'Lsyl 'anlr nd)))
							(let
								((qk (list 'Lmpd (list 'sylc 'p4t_measTop nK nT) (list 'Lsyl '(!! eal k) (sApp ind (sH 4 1) nT)))))
								(let ((go (list 'Lsyl '(!! eal o) (list 'Lsyl '(!! eal s) (list 'Lsyl '(!! eal c) qk))))) (refine (list '!! 'iald 'k (list '!! 'iald 'c (list '!! 'iald 's (list '!! 'iald 'o (list 'exp (list 'exp (list 'exp (list 'Lmpd (sH 4 4) (list 'Lmpd (sH 4 3) (list 'Lmpd (sH 4 2) go))))))))))))))))))
		# Building a node position from the layout facts of `(j, M, T)`
		(theorem F p4t_ltNat ((A B class)) #"pNat A -> paLT A B -> pNat B"
			'(Lcom12 @ !! eex d @ exp @ mpbid (Lsyl bNatCong (Lsyl anr anl))
				(sylc pAddNat (Lsyl pSuccNat anr) (Lsyl indNatCv (Lsyl anl anl)))))
		(theorem F p4t_slotIn ((L D class) (c0 set) (J M T class) (g w s m set))
			#"p4c_ok L D -> pNat J -> paLT J (bk_nb L) -> pNat M -> paLT M (ms (bk_n L J)) -> pNat T -> paLT T (bk_gl L J M) -> p4c_here L D c0 J M T g w s m -> (pNat (p4c_idx L J M T mz) /\ pNat (p4c_total L)) /\ paLT (p4c_idx L J M T mz) (p4c_total L)"
			(mm1-proof
				(let* ((eq '(Lsyl anll anr)) (bd (lambda (p) (list 'Lsyl p '(Lsyl anlr anr)))))
					(let
						((lt
								(sApp 'p4c_idxLt (list 'Lsyl 'anl (list 'Lsyl (sH 8 1) 'anl)) (bd 'anll) (bd 'anlr) (bd 'anrl) (bd 'anrr))))
						(let ((nK (list 'mpbird (list 'Lsyl 'bNatCong eq) (list 'Lsyl 'anl lt))))
							(let ((lK (list 'mpbird (list 'Lsyl 'word_ltCongL eq) (list 'Lsyl 'anr lt))))
								(with-dummies (aux1) (sExps 8 (list 'Lmpd (sApp 'p4c_enterPh (sH 8 1) (sH 8 2) (sH 8 3) (sH 8 4) (sH 8 5) (sH 8 6) (sH 8 7) (sH 8 8)) (sElim '(j1 M1 T1 q1) (list 'iand (list 'iand nK (list 'sylc 'p4t_ltNat nK lK)) lK)))))))))))
		(theorem F p4t_mkNode
			((L D class) (c0 set) (Y class) (p r tr c s j set) (M T class) (bound g w b m set))
			#"p4c_ok L D -> word_below (bk_nb L) j -> pNat M /\ paLT M (ms (bk_n L j)) -> pNat T /\ paLT T (bk_gl L j M) -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T mz)) b m -> p4c_mem L D m -> p4c_here L D c0 j M T g w s m -> p4t_ready (bk_prog L) c s -> p4t_node L D c0 Y p r tr c s (p4c_idx L j M T mz)"
			(mm1-proof
				(let*
					((up (lambda (p) (list 'Lsyl p '(Lsyl anl (Lsyl anl anl)))))
						(xM '(Lsyl anr (Lsyl anr anl))) (fx '(Lsyl anl (Lsyl anr anl))) (yT '(Lsyl anr anr))
						(fy '(Lsyl anl anr)) (js '(Lsyl anr (Lsyl anl anl))))
					(let ((jeq (list 'Lsyl '(bi2i mSetEq) js)))
						(let
							((pos (sApp 'p4t_slotIn (sH 8 1) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (sH 8 2))) (list 'Lsyl 'anr (sH 8 2)) (list 'Lsyl 'anl (sH 8 3)) (list 'Lsyl 'anr (sH 8 3)) (list 'Lsyl 'anl (sH 8 4)) (list 'Lsyl 'anr (sH 8 4)) (sH 8 7))))
							(let ((jb (list 'mpbird (list 'Lsyl 'bkS_sbelowCong js) (up (sH 8 2)))))
								(let ((wbM (list 'iand fx (list 'mpbird (list 'bitrd (list 'Lsyl 'word_ltCongL xM) (list 'Lsyl 'ordLtCongR (list 'Lsyl 'Tsuceq (list 'Lsyl 'bkLc_k_bk_n_1 jeq)))) (up (list 'Lsyl 'anr (sH 8 3))))))) (let ((wbT (list 'iand fy (list 'mpbird (list 'bitrd (list 'Lsyl 'word_ltCongL yT) (list 'Lsyl 'ordLtCongR (list 'mEqTrd (list 'Lsyl 'bkLc_k_bk_gl_1 jeq) (list 'Lsyl 'bkLc_k_bk_gl_2 xM)))) (up (list 'Lsyl 'anr (sH 8 4))))))) (let ((keq (list 'mEqTrd (list 'Lsyl 'p4cLc_k_idx_1 (list 'opsSym jeq)) (list 'mEqTrd (list 'Lsyl 'p4cLc_k_idx_2 (list 'opsSym xM)) (list 'Lsyl 'p4cLc_k_idx_3 (list 'opsSym yT)))))) (let ((here (list 'mpbid (list 'bitrd (list 'Lsyl 'p4cSc_k_here_3 (list 'opsSym jeq)) (list 'bitrd (list 'Lsyl 'p4cS_fhereCongM (list 'opsSym xM)) (list 'Lsyl 'p4cS_fhereCongT (list 'opsSym yT)))) (up (sH 8 7))))) (let ((body (list 'iand (list 'iand (list 'iand (list 'iand jb wbM) wbT) (list 'iand keq (up pos))) (list 'iand (up (sH 8 5)) (list 'iand (list 'iand (up (sH 8 6)) here) (up (sH 8 8))))))) (refine (sExps 8 (list '!! 'opsUse 'j2 '(La1i bkS_Lcp) (list '!! 'opsUseNat 'x (list 'Lsyl 'anl (list 'Lsyl (sH 8 3) 'anl)) (list '!! 'opsUseNat 'y (list 'Lsyl 'anl (list 'Lsyl (sH 8 4) '(Lsyl anl anl))) (sIexs '(j2 x y g w b m) body)))))))))))))))))
		# Entering a block: the native entry of the configuration is the node position of its first node
		(theorem F p4t_blockOf ((L D class) (bound j set) (v q b set))
			#"p4c_src L D -> word_below (bk_nb L) j -> ir_block v q b e. bk_prog L -> v = bk_bv L j -> b = bk_body L j"
			(mm1-proof
				(let*
					((up (lambda (p) (list 'Lsyl p '(Lsyl anl anl))))
						(at '(mEqTrd (Lsyl bkS_nthAt (Lsyl anr anr)) (Lsyl anrl anl))))
					(let ((parts (list 'Lsyl 'bkS_fblockParts at)))
						(let ((bi (sApp 'p4cS_jBlkEq (up (sH 4 1)) '(Lsyl anl anr) (list 'Lsyl 'anl parts))))
							(let
								((bj (sApp 'p4cS_jBlkEq (up (sH 4 1)) (up (sH 4 2)) (list 'opsSym (up (sH 4 4))))))
								(let ((ij (list 'mEqTrd (list 'opsSym bi) bj))) (refine (sExps 4 (list 'Lmpd (sH 4 3) (sElim '(y) (list 'Lmpd '(Lsyl (bi1i bkS_fprogEl) (Lsyl anr anr)) (sElim '(i) (list 'mEqTrd (list 'opsSym (list 'Lsyl 'anrr parts)) (list 'Lsyl 'bkLc_k_bk_body_1 ij)))))))))))))))
		(theorem F p4t_startCong ((b e s b2 e2 set))
			#"b =s b2 -> e =s e2 -> (ir_start b e s <-> ir_start b2 e2 s)"
			'(exp @ !! exeqd z @ !! exeqd w @ !! exeqd n @ aneqd (aneq2d (Lsyl bkS_slastCongE anr))
				(bitrd (Lsyl sem_stCb anl) (Lsyl sem_stCg anr))))
		(theorem F p4t_outCongS ((V P class) (s s2 o set)) #"s =s s2 -> (ir_out V P s o <-> ir_out V P s2 o)"
			'(!! exeqd d @ aneq1d reachCongL))
		(theorem F p4t_entPull ((L D class) (c0 set) (Y class) (p r tr c set) (bound j g w s b m set))
			#"p4t_ent L D c0 Y p r tr c -> E. s E. j E. g E. w E. b E. m (p4f_seen Y p r tr (bk_addr (p4c_bs L j)) b m /\ p4t_at L D c0 c j g w s m)"
			'(Lsyl excom @ Lsyl (!! eximi j excom) (!! eximi j @ !! eximi g excom)))
		(theorem F p4t_denRun ((V P class) (c o set) (bound v e q b s set))
			#"yRun (ir_den V P) c o -> E. v E. e E. q E. b E. s (zOp v e c /\ ((ir_block v q b e. P /\ ir_typed V P e q) /\ (ir_start b e s /\ ir_out V P s o)))"
			(let*
				((hs
						'(sylc (!! eximd s (exp (iand (Lsyl anl anl) (iand (Lsyl anr anl) anr))))
							(iand anl (Lsyl anl anr)) (Lsyl anr anr))))
				`(Lsyl (!! eximi v (!! eximi e (imp (!! eximd q (!! eximd b (exp ,hs)))))) (bi1i ir_denRun))))
		(theorem F p4t_entNode ((L D class) (c0 set) (Y class) (p r tr c o set) (bound s k set))
			#"p4c_ok L D -> p4t_ent L D c0 Y p r tr c -> yRun (bk_mach L) c o -> E. s E. k (p4t_node L D c0 Y p r tr c s k /\ ir_out word_V (bk_prog L) s o)"
			(mm1-proof
				(let* ((h (lambda (i) (sH 5 i))))
					(let ((ok (list 'Lsyl 'anl (h 1))))
						(let ((seen (list 'Lsyl 'anl (h 2))))
							(let ((at (list 'Lsyl 'anr (h 2))))
								(let ((jb (list 'Lsyl 'anll at))) (let ((mh (list 'Lsyl 'anrr at))) (let ((vop1 (list 'Lsyl 'anl (h 5)))) (let ((inj (list 'sylc 'opInject vop1 (list 'Lsyl 'anr (h 3))))) (let ((v1eq (list 'mEqTrd (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'anl inj)) (list 'Lsyl 'anl (h 3))))) (let ((rb (lambda (p) (list 'Lsyl p (list 'Lsyl 'anr (h 5)))))) (let ((b1eq (sApp 'p4t_blockOf (list 'Lsyl 'anl ok) jb (rb 'anll) v1eq))) (let ((b1b2 (list 'Lsyl '(bi1i mSetEq) (list 'mEqTrd b1eq (list 'opsSym (list 'Lsyl 'anl (h 4))))))) (let ((st1 (list 'mpbid (sApp 'p4t_startCong b1b2 (list 'Lsyl 'anr inj)) (rb 'anrl)))) (let ((ss (list 'sylc 'bkS_sstartFun st1 (list 'Lsyl 'anr (h 4))))) (let ((out (list 'mpbid (list 'Lsyl 'p4t_outCongS ss) (rb 'anrr)))) (let ((ready (sIexs '(v1 e q b1 s1) (list 'iand (list 'iand (list 'iand vop1 (rb 'anll)) (rb 'anlr)) (list 'iand (rb 'anrl) (list 'mpbid (list 'Lsyl 'reachCongR ss) '(La1i reachRefl))))))) (let ((idxB (sApp 'p4c_idxBlock (list 'Lsyl 'anl ok) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl jb)) (list 'Lsyl 'anr jb)))) (let ((seen2 (list 'mpbird (list 'Lsyl 'p4t_seenCongP (list 'Lsyl 'bkL_addrCong (list 'Lsyl 'anl idxB))) seen))) (let ((node (sApp 'p4t_mkNode ok jb (list 'iand '(La1i pZeroNat) (list 'Lsyl 'anrl idxB)) (list 'iand '(La1i pZeroNat) (list 'Lsyl 'anrr idxB)) seen2 (list 'Lsyl 'anl mh) (list 'Lsyl 'anr mh) ready))) (let ((U (lambda (p) (list 'Lsyl p '(Lsyl anl anr))))) (let ((keq '(mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anr (Lsyl anr anr))))) (let ((fin (list '!! 'opsUseNat 'k1 (list 'Lsyl 'anll (list 'Lsyl 'p4t_nodeK node)) (list '!! 'put 'k (list 'exp (list 'iand (list 'mpbird (list 'Lsyl 'p4t_nodeCong keq) (U node)) (U out))))))) (let ((body (sElim '(j g w b m) (list 'Lmpd '(Lsyl anr (Lsyl anl (Lsyl anr anr))) (sElim '(v) (list 'Lmpd '(Lsyl anl (Lsyl anr (Lsyl anr (Lsyl anr anl)))) (sElim '(b2) (list 'Lmpd (list 'Lsyl 'p4t_denRun (list 'Lsyl 'anr (list 'Lsyl '(bi1i ir_machineRun) (list 'Lsyl 'anr (sH 4 1))))) (sElim '(v1 e q b1 s1) fin))))))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26) (sExps 3 (list 'Lmpd (list 'Lsyl 'p4t_entPull (sH 3 2)) (list 'Lsyl (list '!! 'eximd 's body) (list 'iand (sH 3 1) (sH 3 3)))))))))))))))))))))))))))))))
		# Composition: the native run follows the source reach block by block, given the step of every node
		(theorem F p4t_runCongB ((Y class) (p r tr a b set))
			#"a =s b -> (p4c_run Y p r tr a <-> p4c_run Y p r tr b)"
			'(!! exeqd n @ !! exeqd w @ !! exeqd q @ !! exeqd s @ !! exeqd m @ !! exeqd t @ aneq2d
				bkK_exitB))
		(theorem F p4t_close
			((G wff) (L D class) (c0 set) (Y class) (p r tr bit set) (bound o k k2 c s set)
				(ok #"G -> p4c_ok L D") (start #"G -> p4t_ent L D c0 Y p r tr c0") (bitok #"G -> bit = mz \/ bit = u1")
				(step
					#"G -> yReach (bk_mach L) c0 c -> p4t_node L D c0 Y p r tr c s k -> ir_out word_V (bk_prog L) s o -> A. k2 (paLT k k2 -> p4t_q L D c0 Y p r tr k2) -> p4t_goal L D c0 Y p r tr o"))
			#"G -> bk_exits L c0 bit -> zEmpty tr -> p4c_run Y p r tr bit"
			(mm1-proof
				(let*
					((go
							(lambda (n v)
								(list 'Lmpd (list 'Lsyl 'anr (sH n n)) (list 'Lmpd (list 'Lsyl 'anl (sH n n)) (list 'Lmpd (sH n 2) (list 'Lsyl '(!! eal o) (list 'Lsyl '(!! eal s) (list 'Lsyl (list '!! 'eal v) (list 'Lsyl '(!! eal k) (list 'Lsyl '(p4t_inner step) (sH n 1))))))))))))
					(let
						((seg
								(sExps 5 (list 'Lmpd (sApp 'p4t_entNode (list 'Lsyl 'ok (sH 5 1)) (sH 5 3) (sH 5 4)) (sElim '(s k) (list 'Lmpd (sH 6 5) (list 'Lsyl '(!! eal y) (list 'Lsyl 'anl (go 6 'x)))))))))
						(let
							((fin (sExps 6 (list 'Lmpd (sApp 'p4t_entNode (list 'Lsyl 'ok (sH 6 1)) (sH 6 3) (sH 6 4)) (sElim '(s k) (list 'Lmpd (sH 7 6) (list 'Lmpd (sH 7 5) (list 'Lmpd (list 'Lsyl 'bitok (sH 7 1)) (list 'Lsyl '(!! get bb (bi1d (imeqd (oreqd (Lsyl Teqeq1 (bi2i mSetEq)) (Lsyl Teqeq1 (bi2i mSetEq))) (imeqd bkS_dexitCong (imeq2d p4t_runCongB))))) (list 'Lsyl 'anr (go 7 'a)))))))))))
							(with-dummies (aux1 aux2) (list 'p4t_compose 'start seg fin)))))))
		# Instruction steps in deduction form, from the slot octets of the image
		(theorem F p4t_moveD ((M P R G V class))
			#"bk_slot M P (bk_eMovI G V) -> pNat G -> paLT G u10 -> pNat V -> a64_ins M P R (pAdd P bk_ten) (x_put R G V) M"
			(mm1-proof
				(let* ((sl (sH 4 1)) (hl (list 'sylc 'bkMe_hiLo (sH 4 2) (sH 4 3))))
					(let
						((fe
								(lambda (k) (list 'Lsyl 'anl (list 'Lmpd (list 'La1i (bkM-lt k 10)) (list 'Lmpd (list 'La1i (bkM-nat k)) (list 'Lsyl 'bkM_slotAt sl)))))))
						(let
							((four (lambda (k) (list 'iand (list 'iand (list 'iand (fe k) (fe (+ k 1))) (fe (+ k 2))) (fe (+ k 3))))))
							(let ((c (lambda (k) (bkx-code sl k))))
								(let ((imm (list 'mEqTrd (list 'x_digitEq (c 2) (list 'x_digitEq (c 3) (list 'x_digitEq (c 4) (list 'x_digitEq (c 5) (list 'x_digitEq (c 6) (list 'x_digitEq (c 7) (list 'x_digitEq (c 8) (c 9)))))))) (list 'Lsyl 'bkMe_movIImm (sH 4 4))))) (let ((oct0 (bkx-at sl 0 '(La1i (ax_mp (ax_mp bkMe_hiNat (ax_mp pZeroNat bkMe_rexNat)) bkMe_movIAt0))))) (let ((oct1 (bkx-at sl 1 (list 'La1i (list 'ax_mp (list 'ax_mp 'bkMe_loNat (list 'ax_mp (bkM-nat 184) 'pAddNat)) 'bkMe_movIAt1))))) (let ((eff (list 'mpbird (list 'bkM_effD 'sem_ceqidd 'sem_ceqidd (list 'Lsyl 'anr hl) imm) (list 'sylc 'x_putMove (sH 4 2) (sH 4 4))))) (let ((body (list 'iand (list 'Lsyl 'anl hl) (list 'iand (list 'iand oct0 oct1) (list 'iand (list 'iand (four 2) (four 6)) (list 'iand '(La1i mEqId) eff)))))) (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (tac-bind (tac-bind (tac-bind (xs-dbody 'a64_movI) (lambda (%v1) (n1f-dex a64fwdRegs:xic-tab %v1 '((bk_hi G) (bk_lo G)) '((La1i (xi_natSet bkMe_hiNat)) (La1i (xi_natSet bkMe_loNat))) body))) (lambda (%v2) (tac-return (list 'Lsyl 'a64f_movI %v2)))) (lambda (%v3) (tac-return (sExps 4 %v3))))))))))))))))
		(theorem F p4t_advN ((I P R M N S W class) (p r set) (bound tr set))
			#"p4_ins M P R N S W -> ir_isSet N -> ir_isSet S -> ir_isSet W -> p4f_seen I p r tr P R M -> p4f_seen I p r tr N S W"
			(mm1-proof
				(let*
					((g (lambda (j) (af-left 5 (list 'Lsyl (af-p 5 j) 'anr))))
						(hh (lambda (i k) (af-left k (list 'Lsyl (sH 4 i) 'anl)))) (en (af-left 4 'anr))
						(es (af-left 3 'anr)) (ew (af-left 2 'anr)) (cfg (af-left 1 'anr)))
					(let
						((eq
								(list 'bitrd (list 'p4cX_insD (g 5) (g 3) (g 4)) (list 'bitrd (list 'Lsyl 'p4f_insN en) (list 'bitrd (list 'Lsyl 'p4f_insS es) (list 'Lsyl 'p4f_insW ew))))))
						(let
							((edge (list 'Lmpd (list 'mpbird eq (hh 1 5)) (list 'sylc 'p4f_edge (g 2) cfg))))
							(let
								((result (af-and (list (list 'Lmpd edge (list 'sylc 'p4f_snoc (g 1) 'anr)) cfg en es ew))))
								(refine (sExps 4 (list 'Lcom12 (af-elim '(n w a b c) (list 'Lcom12 (list 'exp (list '!! 'opsUse 'an (hh 2 0) (list '!! 'opsUse 'bs (hh 3 1) (list '!! 'opsUse 'cw (hh 4 2) (list '!! 'opsUse 'w2 '(La1i bk_cfgExists) (list '!! 'opsUseSucc 'n2 (af-intro '(n2 w2 an bs cw) result))))))))))))))))))
		(theorem F p4t_adv ((I P R M N S W class) (p r set) (bound tr set))
			#"a64_ins M P R N S W -> ir_isSet N -> ir_isSet S -> ir_isSet W -> p4f_seen I p r tr P R M -> p4f_seen I p r tr N S W"
			'(Lsyl p4t_advN p4f_old))
		(theorem F p4t_seenCongSM ((I class) (p r tr set) (P S S2 M M2 class))
			#"S = S2 -> M = M2 -> (p4f_seen I p r tr P S M <-> p4f_seen I p r tr P S2 M2)"
			'(exp @ !! exeqd n @ !! exeqd w @ !! exeqd q @ !! exeqd s @ !! exeqd m @ aneqd
				(aneq2d (Lsyl Teqeq2 anl)) (Lsyl Teqeq2 anr)))
		# The loaded image runs its entry `mov rax, 0` and stands at the native entry of the source start
		(theorem F p4t_start ((L D Y class) (c0 w p r set) (bound tr set))
			#"p4c_compile L D = bk_okv Y -> p4c_init L D c0 w -> a64_start Y p -> p4t_ent L D c0 Y p r tr c0"
			(mm1-proof
				(let*
					((H (lambda (i) (sH 10 i)))
						(okAt
							(lambda (n)
								(list 'Lsyl 'anl (list 'Lsyl '(bi1i p4c_okIff) (list 'Lsyl (sH 3 1) (sH n 1)))))))
					(let ((ok (okAt 10)))
						(let
							((yeq (list 'Lsyl 'anr (list 'Lsyl '(bi1i p4c_okIff) (list 'Lsyl (sH 3 1) (H 1))))))
							(let ((init (list 'Lsyl (sH 3 2) (H 1))))
								(let ((peq (list 'Lsyl 'anr (list 'Lsyl (sH 3 3) (H 1))))) (let ((meq (H 2))) (let ((B1 (H 3))) (let ((B2 (H 4))) (let ((j0eq (list 'Lsyl 'anr (H 8)))) (let ((mimg (list 'mEqTrd meq yeq))) (let ((mem (sApp 'p4c_imageMem ok mimg))) (let ((src (list 'Lsyl 'anl ok))) (let ((ENT (list 'Lsyl 'anl (list 'Lsyl 'anr B1)))) (let ((H2 (list 'Lsyl 'anr (list 'Lsyl 'anr B1)))) (let ((TYPED (sApp 'bkS_ftyped (sApp 'p4cS_fiH1 src ENT (list 'Lsyl 'anll B2)) H2 (list 'Lsyl 'anr B2)))) (let ((HERE (list 'iand (sApp 'bkS_fiSrcAt (list 'Lsyl 'anlr B1) (list 'Lsyl 'anll B1) (list 'Lsyl 'anll B2) TYPED (list 'Lsyl 'anlr B2) (H 5) (sApp 'bkS_fiLast '(La1i pTheNat) H2)) (list 'iand (sApp 'p4cS_fiFrame ok ENT mimg) (sApp 'p4cS_fiWorld ok (list 'Lsyl 'anlr init) (list 'Lsyl 'anr init) mimg))))) (let ((here (list 'mpbird (list 'bitrd (list 'Lsyl 'p4cSc_hereCw (H 10)) (list 'Lsyl 'p4cSc_k_here_3 j0eq)) HERE))) (let ((seen0 (sApp 'p4f_startI meq (H 6) (H 7) peq '(La1i mEqId)))) (let ((slot (list 'mpbid (list 'Lsyl 'a64f_slotM meq) (sApp 'p4cI_entrySlot ok mem)))) (let ((ins (sApp 'p4t_moveD slot '(La1i pZeroNat) (list 'La1i (bkM-lt 0 16)) '(La1i pZeroNat)))) (let ((seen1 (sApp 'p4t_adv ins '(La1i (bkLc_natSet (mpbi (bNatCong bkI_addr0) (bk_addrNat pZeroNat)))) '(La1i (a64f_bankSet ir_setIsSet (bkLc_natSet pZeroNat) (bkLc_natSet pZeroNat))) (list 'Lsyl '(!! iex m) meq) seen0))) (let ((addr (list 'mEqTrd (list 'Lsyl 'bkSc_k_bk_addr_0 (list 'mEqTrd (list 'Lsyl 'p4cLc_k_bs_1 j0eq) '(La1i p4c_bsZero))) '(La1i bkI_addr0)))) (let ((seen2 (list 'mpbird (list 'bitrd (list 'Lsyl 'p4t_seenCongP addr) (sApp 'p4t_seenCongSM (H 9) meq)) seen1))) (let ((jb (list 'iand (list 'Lsyl 'anl (H 8)) (list 'mpbird (list 'Lsyl 'word_ltCongL j0eq) (list 'Lsyl 'anlr src))))) (let ((vpart (list 'Lsyl '(!! iex v1) (list 'iand (list 'mEqTrd (list 'Lsyl 'anlr B1) (list 'Lsyl 'bkLc_k_bk_bv_1 (list 'opsSym j0eq))) (list 'Lsyl 'anll B1))))) (let ((bpart (list 'Lsyl '(!! iex b1) (list 'iand (list 'mEqTrd (list 'opsSym (list 'Lsyl 'anlr B2)) (list 'Lsyl 'bkLc_k_bk_body_1 (list 'opsSym j0eq))) (H 5))))) (let ((at (list 'iand (list 'iand jb vpart) (list 'iand bpart (list 'iand mem here))))) (let ((fin (sIexs '(j0 e1 w2 s9 k m) (list 'iand seen2 at)))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26) (sExps 3 (list 'Lmpd (list 'Lsyl 'bytes_materialize (list 'Lsyl 'anll (list 'Lsyl 'anl (list 'Lsyl 'anl (sH 3 3))))) (sElim '(m) (list 'Lmpd (list 'Lsyl 'anll (list 'Lsyl (sH 3 2) (sH 2 1))) (sElim '(v1 e1) (list 'Lmpd (sApp 'p4cS_fblk0 (list 'Lsyl 'anl (okAt 3))) (sElim '(s1 b1) (list 'Lmpd (list 'Lsyl 'bkS_startExists (sApp 'bkS_fiLast '(La1i pTheNat) (list 'Lsyl 'anr (list 'Lsyl 'anr (sH 4 3))))) (sElim '(s9) (list 'Lmpd '(La1i bk_cfgExists) (sElim '(c) (list 'Lmpd '(La1i emptySet) (sElim '(e) (list '!! 'opsUseNat 'j0 '(La1i pZeroNat) (list 'Lmpd '(La1i (a64f_bankSet ir_setIsSet (bkLc_natSet pZeroNat) (bkLc_natSet pZeroNat))) (sElim '(k) (list '!! 'opsUse 'w2 '(La1i bkS_Lcp) fin))))))))))))))))))))))))))))))))))))))))))))))))
		# The premises of the backend termination used by the native construction
		(def F local p4t_pre ((L D Y class) (c0 w p set)) wff
			#"((p4c_compile L D = bk_okv Y /\ p4c_init L D c0 w) /\ a64_start Y p) /\ p4t_range L D c0")
		# The backend termination from the step of one node: the remaining obligation is `step`, one case per template
		(theorem F p4t_termOf
			((L D Y class) (c0 w p r bit set) (bound tr o k k2 c s set)
				(step
					#"p4t_pre L D Y c0 w p -> yReach (bk_mach L) c0 c -> p4t_node L D c0 Y p r tr c s k -> ir_out word_V (bk_prog L) s o -> A. k2 (paLT k k2 -> p4t_q L D c0 Y p r tr k2) -> p4t_goal L D c0 Y p r tr o"))
			#"p4c_compile L D = bk_okv Y -> p4c_init L D c0 w -> a64_start Y p -> p4t_range L D c0 -> bk_exits L c0 bit -> (bit = mz \/ bit = u1) -> p4t_nativeExit Y p r bit"
			(mm1-proof
				(let*
					((ok '(Lsyl anl (Lsyl (bi1i p4c_okIff) (Lsyl anl (Lsyl anll anl)))))
						(st (sApp 'p4t_start '(Lsyl anl (Lsyl anll anl)) '(Lsyl anr (Lsyl anll anl)) '(Lsyl anr (Lsyl anl anl)))))
					(let ((pre (list 'iand (list 'iand (list 'iand (list 'iand (sH 7 1) (sH 7 2)) (sH 7 3)) (sH 7 4)) (sH 7 6))))
						(let
							((run (list 'Lmpd (sH 7 7) (list 'Lmpd (sH 7 5) (list 'Lsyl (list 'p4t_close ok st 'anr '(Lsyl step anl)) pre)))))
							(refine
								(sExps 6 (list 'Lmpd '(La1i emptySet) (sElim '(tr) (list 'Lsyl '(!! iex tr) (list 'iand (sH 7 7) run)))))))))))
		# Slot octets of phase `Q` of a node, and the padding, exit and final-run steps in deduction form
		(theorem F p4t_slotE ((M P E E2 class)) #"E = E2 -> (bk_slot M P E <-> bk_slot M P E2)"
			'(!! aleqd aux1 @ imeq2d @ aneq2d @ Lsyl Teqeq2 bkR_atCongM))
		(theorem F p4t_slotQ ((L D class) (m j M T set) (Q E class))
			#"p4c_ok L D -> p4c_mem L D m -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> pNat Q -> paLT Q (p4c_size L j M T) -> p4c_ins L D j M T Q E -> bk_slot m (bk_addr (p4c_idx L j M T Q)) E"
			(mm1-proof
				(let* ((up (lambda (p) (list 'Lsyl p 'anl))) (qQ '(Lsyl anr anr)))
					(let ((src (list 'Lsyl 'anl (up (sH 8 1)))))
						(let
							((wq (list 'iand '(Lsyl anl anr) (list 'mpbird (list 'Lsyl 'word_ltCongL qQ) (up (sH 8 7))))))
							(let ((ins (list 'mpbird (list 'Lsyl 'p4cLc_k_ins_5 qQ) (up (sH 8 8)))))
								(let ((lt (sApp 'p4c_idxLt src (up (sH 8 3)) (up (sH 8 4)) (up (sH 8 5)) wq))) (let ((at (sApp 'p4c_EAt src (up (sH 8 3)) (up (sH 8 4)) (up (sH 8 5)) wq ins))) (let ((sl (list 'Lsyl 'anl (sApp 'p4c_slotAt (up (sH 8 1)) (up (sH 8 2)) (list 'Lsyl 'anl lt) (list 'Lsyl 'anr lt))))) (refine (sExps 8 (list '!! 'opsUseNat 'q (sH 8 6) (list 'mpbid (list 'bitrd (list 'Lsyl 'p4t_slotE at) (list 'Lsyl 'bkI_slotP (list 'Lsyl 'bkSc_k_bk_addr_0 (list 'Lsyl 'p4cLc_k_idx_4 qQ)))) sl)))))))))))))
		(theorem F p4t_nopD ((M P E J R class))
			#"bk_slot M P E -> pNat P -> pNat J -> paLT J bk_ten -> x_at E J = bk_nopB -> a64_ins M (pAdd P J) R (pAdd (pAdd P J) u1) R M"
			(mm1-proof
				(let*
					((at
							(list 'mpbid (list 'aneq2d (list 'Lsyl 'Teqeq2 (sH 5 5)))
								(list 'Lmpd (sH 5 4) (list 'Lmpd (sH 5 3) (list 'Lsyl 'bkM_slotAt (sH 5 1)))))))
					(refine
						(sExps 5
							(list 'orld
								(list 'iand '(La1i mEqId) (list 'orrd (list 'orrd (list 'orrd (list 'orrd (list 'iand (list 'mpbid (list 'sylc 'bkM_atShift (sH 5 2) (sH 5 3)) at) '(La1i (iani mEqId mEqId))))))))))))))
		(theorem F p4t_sysD ((M P R B class))
			#"bk_slot M P bk_eSys -> pNat P -> x_reg R x_rax = x_exitNr -> x_reg R x_rdi = B -> B = mz \/ B = u1 -> x_exitStep M P R B"
			(mm1-proof
				(let*
					((h (bkx-at (sH 5 1) 0 (list 'La1i (list 'bkMe_e2At0 (bkM-nat 15)))))
						(j (bkx-at (sH 5 1) 1 (list 'La1i (list 'bkMe_e2At1 (bkM-nat 5))))))
					(refine
						(sExps 5
							(list 'iand
								(list 'iand (list 'iand (list 'iand (list 'mpbid (list 'bkM_fetchD '(La1i mEqId) (list 'Dadd02 (sH 5 2))) (list 'Lsyl 'anl h)) (list 'Lsyl 'anl j)) (list 'iand (list 'mEqTrd (list 'opsSym (list 'Lsyl 'x_byteCong (list 'Dadd02 (sH 5 2)))) (list 'Lsyl 'anr h)) (list 'opsSym (list 'Lsyl 'anr j)))) (sH 5 3))
								(list 'iand (sH 5 4) (sH 5 5))))))))
		(theorem F p4t_endD ((I P R M B class) (p r bit set) (bound tr set))
			#"x_exitStep M P R B -> p4f_seen I p r tr P R M -> zEmpty tr -> bit = B -> p4c_run I p r tr bit"
			(mm1-proof
				(let* ((bp (lambda (j) (list 'Lsyl (af-p 5 j) '(Lsyl anr (Lsyl anll anr))))))
					(let
						((ex
								(list 'mpbird (list 'p4f_exitD (bp 5) (bp 3) (bp 4) '(Lsyl anr anr)) '(Lsyl anl (Lsyl anll anr)))))
						(let
							((body (list 'iand (list 'iand (bp 1) (list 'iand (list 'mpbird '(Lsyl bkM_cfgT anl) (bp 2)) '(mpbird (Lsyl emptyCong anl) (Lsyl anlr anr)))) ex)))
							(refine
								(list 'Lcom12 (af-elim '(n w q s m) (list 'Lcom12 (list 'exp (list 'exp (list 'exp (af-intro '(n w q s m) (list '!! 'put 't (list 'exp body)))))))))))))))
		(theorem F p4t_dispD ((M P O G A class))
			#"bk_slot M P (bk_eAbs O G A) -> pNat A -> paLT A u80000000 -> a64_d32 M P = A"
			(mm1-proof
				(let* ((c (lambda (k) (bkx-code (sH 3 1) k))))
					(refine
						(sExps 3
							(list 'mEqTrd
								(list 'x_digitEq (c 4) (list 'x_digitEq (c 5) (list 'x_digitEq (c 6) (c 7))))
								(list 'Lsyl 'bkMe_absD32 (list 'iand (sH 3 2) (sApp 'ordTrans (sH 3 2) (sH 3 3) (list 'La1i (bkM-lt 2147483648 4294967296)))))))))))
		(theorem F p4t_absD ((M P O G A class))
			#"bk_slot M P (bk_eAbs O G A) -> pNat O -> a64_low G -> pNat A -> paLT A u80000000 -> a64_absOp M P O G"
			(mm1-proof
				(let* ((sl (sH 5 1)))
					(let
						((fe
								(lambda (k) (list 'Lsyl 'anl (list 'Lmpd (list 'La1i (bkM-lt k 10)) (list 'Lmpd (list 'La1i (bkM-nat k)) (list 'Lsyl 'bkM_slotAt sl)))))))
						(let ((oct0 (bkx-at sl 0 (list 'La1i (list 'bkMe_absAt0 (bkM-nat 72))))))
							(let ((oct1 (bkx-at sl 1 (list 'Lsyl 'bkMe_absAt1 (sH 5 2)))))
								(let ((oct2 (bkx-at sl 2 (list 'Lsyl 'bkMe_absAt2 (list 'sylc 'pAddNat (list 'sylc 'pMulNat '(La1i tu8) (list 'Lsyl 'anl (sH 5 3))) '(La1i tu4)))))) (let ((oct3 (bkx-at sl 3 (list 'La1i (list 'bkMe_absAt3 (bkM-nat 37)))))) (let ((disp (sApp 'p4t_dispD sl (sH 5 4) (sH 5 5)))) (refine (sExps 5 (list 'iand (list 'iand (list 'iand oct0 oct1) (list 'iand oct2 oct3)) (list 'iand (list 'iand (list 'iand (list 'iand (fe 4) (fe 5)) (fe 6)) (fe 7)) (list 'mpbird (list 'Lsyl 'word_ltCongL disp) (sH 5 5)))))))))))))))
		(theorem F p4t_loadD ((M P R G A V class))
			#"bk_slot M P (bk_eLd G A) -> a64_low G -> pNat A -> paLT A u80000000 -> pNat V -> a64_rd M A V -> a64_ins M P R (pAdd P u8) (x_put R G V) M"
			(mm1-proof
				(let* ((sl (sH 6 1)) (g (sH 6 2)))
					(let ((disp (sApp 'p4t_dispD sl (sH 6 3) (sH 6 4))))
						(let
							((body (list 'iand (list 'iand g (sApp 'p4t_absD sl (list 'La1i (bkM-nat 139)) g (sH 6 3) (sH 6 4))) (list 'iand (list 'iand '(La1i mEqId) (list 'mpbird (list 'bkM_rdD 'sem_ceqidd disp 'sem_ceqidd) (sH 6 6))) (list 'sylc 'x_putMove (list 'Lsyl 'anl g) (sH 6 5))))))
							(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
								(tac-bind (tac-bind (tac-bind (xs-dbody 'a64_ld) (lambda (%v5) (n1f-dex a64fwdRegs:xic-tab %v5 '(G V) (list (list 'Lsyl 'xi_natSet (list 'Lsyl 'anl g)) (list 'Lsyl 'xi_natSet (sH 6 5))) body))) (lambda (%v6) (tac-return (list 'Lsyl 'a64f_ld %v6)))) (lambda (%v7) (tac-return (sExps 6 %v7))))))))))
		(theorem F p4t_storeD ((M P R G A W class))
			#"bk_slot M P (bk_eSt G A) -> a64_low G -> pNat A -> paLT A u80000000 -> a64_wr M A (x_reg R G) W -> a64_ins M P R (pAdd P u8) R W"
			(mm1-proof
				(let* ((sl (sH 5 1)) (g (sH 5 2)))
					(let ((disp (sApp 'p4t_dispD sl (sH 5 3) (sH 5 4))))
						(let
							((body (list 'iand (list 'iand g (sApp 'p4t_absD sl (list 'La1i (bkM-nat 137)) g (sH 5 3) (sH 5 4))) (list 'iand '(La1i (iani mEqId mEqId)) (list 'mpbird (list 'bkM_wrD 'sem_ceqidd disp 'sem_ceqidd) (sH 5 5))))))
							(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
								(tac-bind (tac-bind (tac-bind (xs-dbody 'a64_st) (lambda (%v9) (n1f-dex a64fwdRegs:xic-tab %v9 '(G) (list (list 'Lsyl 'xi_natSet (list 'Lsyl 'anl g))) body))) (lambda (%v10) (tac-return (list 'Lsyl 'a64f_st %v10)))) (lambda (%v11) (tac-return (sExps 5 %v11))))))))))
		# Running the `NOP` padding of a slot from octet `J` to the next slot
		(define (p4t-eq a b)
			(mm1-lazy
				(tac-bind (tac-bind (xs-ev a) (lambda (%v18) (tac-return (mm1-nth 1 %v18))))
					(lambda (%v21)
						(tac-bind
							(tac-bind (tac-bind (xs-ev b) (lambda (%v19) (tac-return (mm1-nth 1 %v19))))
								(lambda (%v20) (tac-return (list 'Teqcom %v20))))
							(lambda (%v22) (tac-return (list 'Teqtr %v21 %v22))))))))
		(def F local p4t_nops ((E J class) (dummy a set)) wff
			#"A. a (pNat a -> ~ paLT a J -> paLT a bk_ten -> x_at E a = bk_nopB)")
		(theorem F p4t_nopsCong ((E J J2 class)) #"J = J2 -> (p4t_nops E J <-> p4t_nops E J2)"
			'(!! aleqd a @ imeq2d @ imeq1d @ noteqd ordLtCongR))
		(theorem F p4t_nopsSucc ((E J class)) #"pNat J -> p4t_nops E J -> p4t_nops E (ms J)"
			(list 'exp
				(list '!! 'iald 'a
					(list 'exp
						(list 'exp
							(list 'exp (list 'Lmpd (sH 5 5) (list 'Lmpd (list 'mtd (sH 5 4) (list 'exp (list 'word_cmpLtStep (list 'Lsyl (sH 5 3) 'anl) 'anr))) (list 'Lmpd (sH 5 3) (list 'Lsyl '(!! eal a) (sH 5 2)))))))))))
		(theorem F p4t_nopsAt ((E J A class))
			#"p4t_nops E J -> pNat A -> ~ paLT A J -> paLT A bk_ten -> x_at E A = bk_nopB"
			(mm1-proof
				(let* ((aeq '(Lsyl anr anr)) (U (lambda (p) (list 'Lsyl p 'anl))))
					(refine
						(sExps 4
							(list '!! 'opsUseNat 'a2 (sH 4 2)
								(list 'mEqTrd (list 'Lsyl 'x_atCong (list 'opsSym aeq)) (list 'Lmpd (list 'mpbird (list 'Lsyl 'word_ltCongL aeq) (U (sH 4 4))) (list 'Lmpd (list 'mpbird (list 'noteqd (list 'Lsyl 'word_ltCongL aeq)) (U (sH 4 3))) (list 'Lmpd '(Lsyl indNatCv (Lsyl anl anr)) (list 'Lsyl '(!! eal a2) (U (sH 4 1)))))))))))))
		(def F local p4t_padP ((I class) (p r tr set) (M P E R X class) (dummy i set)) wff
			#"A. i (pNat i -> pAdd i X = bk_ten -> p4t_nops E i -> p4f_seen I p r tr (pAdd P i) R M -> p4f_seen I p r tr (pAdd P bk_ten) R M)")
		(theorem F p4t_padCong ((I class) (p r tr set) (M P E R X X2 class))
			#"X = X2 -> (p4t_padP I p r tr M P E R X <-> p4t_padP I p r tr M P E R X2)"
			'(!! aleqd i @ imeq2d @ imeq1d @ Lsyl Teqeq1 Taddeq2))
		(theorem F p4t_padBase ((I class) (p r tr set) (M P E R class)) #"p4t_padP I p r tr M P E R mz"
			'(!! ax_gen i @ exp @ a1d @ bi1d @ Lsyl p4t_seenCongP @ Lsyl Taddeq2 @ mEqTrd
				(opsSym (Dadd02 anl)) anr))
		(theorem F p4t_padStep ((I class) (p r set) (bound tr set) (M P E R class) (y set))
			#"((bk_slot M P E /\ pNat P) /\ (ir_isSet R /\ ir_isSet M)) /\ pNat y -> p4t_padP I p r tr M P E R y -> p4t_padP I p r tr M P E R (ms y)"
			(mm1-proof
				(let*
					((G (list 'Lsyl 'anll (sH 5 1))) (ny (list 'Lsyl 'anlr (sH 5 1)))
						(IH (list 'Lsyl 'anr (sH 5 1))) (ni (sH 5 2)))
					(let ((slot (list 'Lsyl 'anll G)))
						(let ((nP (list 'Lsyl 'anlr G)))
							(let ((sR (list 'Lsyl 'anrl G)))
								(let ((sM (list 'Lsyl 'anrr G))) (let ((sum1 (list 'mEqTrd (list 'DaddSass ni ny) (sH 5 3)))) (let ((lt (list 'word_ltI ny sum1))) (let ((nop (sApp 'p4t_nopsAt (sH 5 4) ni (list 'Lsyl 'ordIrrefl ni) lt))) (let ((ins (sApp 'p4t_nopD slot nP ni lt nop))) (let ((setN (list 'Lsyl 'bkLc_natSet (list 'sylc 'pAddNat (list 'sylc 'pAddNat nP ni) '(La1i tu1))))) (let ((seen1 (sApp 'p4t_adv ins setN sR sM (sH 5 5)))) (let ((eqP (list 'mEqTrd (list 'Daddass nP ni '(La1i tu1)) (list 'Lsyl 'Taddeq2 (list 'mEqTrd '(La1i (Taddeq2 Tb10)) (list 'Dadd12 ni)))))) (let ((U (lambda (p) (list 'Lsyl p 'anl)))) (let ((i2eq '(Lsyl anr anr))) (let ((res (list 'Lmpd (list 'mpbird (list 'Lsyl 'p4t_seenCongP (list 'mEqTrd (list 'Lsyl 'Taddeq2 i2eq) (list 'opsSym (U eqP)))) (U seen1)) (list 'Lmpd (list 'mpbird (list 'Lsyl 'p4t_nopsCong i2eq) (U (sApp 'p4t_nopsSucc ni (sH 5 4)))) (list 'Lmpd (list 'mEqTrd (list 'Lsyl 'Taddeq1 i2eq) (U sum1)) (list 'Lmpd '(Lsyl indNatCv (Lsyl anl anr)) (list 'Lsyl '(!! eal i2) (U IH)))))))) (refine (list 'exp (list '!! 'iald 'i (list 'exp (list 'exp (list 'exp (list 'exp (list '!! 'opsUseNat 'i2 (list 'Lsyl 'pSuccNat ni) res)))))))))))))))))))))))))
		(theorem F p4t_pads ((I class) (p r set) (bound tr set) (M P E R J N class))
			#"bk_slot M P E -> pNat P -> ir_isSet R -> ir_isSet M -> pNat J -> pNat N -> pAdd J N = bk_ten -> p4t_nops E J -> p4f_seen I p r tr (pAdd P J) R M -> p4f_seen I p r tr (pAdd P bk_ten) R M"
			(mm1-proof
				(let*
					((ind
							'(!! interpIndD x y p4t_padCong p4t_padCong p4t_padCong p4t_padCong
								(La1i p4t_padBase) p4t_padStep)) (U (lambda (p) (list 'Lsyl p 'anl)))
						(jeq '(Lsyl anr anr)))
					(let
						((padN
								(sApp ind (list 'iand (list 'iand (sH 9 1) (sH 9 2)) (list 'iand (sH 9 3) (sH 9 4))) (sH 9 6))))
						(let
							((res (list 'Lmpd (list 'mpbird (list 'Lsyl 'p4t_seenCongP (list 'Lsyl 'Taddeq2 jeq)) (U (sH 9 9))) (list 'Lmpd (list 'mpbird (list 'Lsyl 'p4t_nopsCong jeq) (U (sH 9 8))) (list 'Lmpd (list 'mEqTrd (list 'Lsyl 'Taddeq1 jeq) (U (sH 9 7))) (list 'Lmpd '(Lsyl indNatCv (Lsyl anl anr)) (list 'Lsyl '(!! eal j0) (U padN))))))))
							(refine (sExps 9 (list '!! 'opsUseNat 'j0 (sH 9 5) res))))))))
		# Exit outcomes, the source state at a node, and the next slot address
		(theorem F p4t_xInj0 ((r s t u w v o set))
			#"(upair r r t /\ zOp w t o) -> (upair s s u /\ zOp v u o) -> r =s s"
			'(exp @ Lsyl (bi1i oridm) @ mpbid (Lsyl upAt anrl) @ sylc ax_9
				(Lsyl anr (sylc opInject anlr anrr)) (Lsyl upLeft anll)))
		(theorem F p4t_xInj ((o r s set)) #"yX o r -> yX o s -> r =s s"
			'(!! eex w @ Lsyl (!! eex t @ Lcom12 @ !! eex v @ Lsyl (!! eex u @ Lcom12 p4t_xInj0) anr) anr))
		(theorem F p4t_xNotU ((o r set)) #"yX o r -> ~ yU o"
			'(!! eex w @ Lsyl (!! eex t @ Lsyl opNonEmpty anr) anr))
		(theorem F p4t_bitNum ((v set))
			#"word_below word_mod1 v -> wNum word_V c1 c1 v \/ wNum word_V c1 cz v"
			'(Lmpd bkP4_bit @ eord (exp @ orrd @ mpbird (La1i word_Num1) (iand anl anr))
				(exp @ orld @ mpbird (La1i word_Num1) (iand anl anr))))
		(theorem F p4t_exitBit ((o r u set))
			#"wNum word_V c1 c1 r \/ wNum word_V c1 cz r -> yExit word_V o r -> yExit word_V o u -> u =s r"
			(let*
				((xr
						'(Lmpd anlr
							(eord (eord (exp (Lsyl anr anr)) (exp (Lsyl anr anr)))
								(exp (Lmpd (Lsyl anll anl) (eord (exp (sylc absurd (Lsyl anll (Lsyl anr anl)) anr)) (exp (sylc absurd (Lsyl anlr (Lsyl anr anl)) anr)))))))))
				`(exp
					(exp
						(Lmpd (Lsyl exit_onlyBit anr)
							(eord (exp (sylc absurd (Lsyl (Lsyl p4t_xNotU ,xr) anl) anr))
								(exp (sylc p4t_xInj (Lsyl anr anr) (Lsyl ,xr anl)))))))))
		(theorem F p4t_hereState ((L D class) (c0 set) (J M T class) (g w s m set) (bound z n t set))
			#"p4c_here L D c0 J M T g w s m -> E. z E. n E. t ((zEmpty z /\ zEmpty n) /\ (t = bk_node L J M T /\ ir_state z t g w n s))"
			(with-dummies (aux1)
				'(Lsyl
					(!! eex v @ !! eex e @ !! eex c @ !! eex S @ !! eex b @ !! eex s0 @ Lsyl anl
						(Lsyl anr anr)) anl)))
		(theorem F p4t_nextSlot ((L D class) (j M T set) (Q class))
			#"p4c_src L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> pNat Q -> pNat (p4c_idx L j M T Q) -> pAdd (bk_addr (p4c_idx L j M T Q)) bk_ten = bk_addr (p4c_idx L j M T (ms Q))"
			(mm1-proof
				(let* ((s1 (lambda (n) (list 'mEqTrd '(La1i (Taddeq2 Tb10)) (list 'Dadd12 n)))))
					(refine
						(sExps 6
							(list 'mEqTrd (list 'Lsyl 'bk_addrSucc (sH 6 6))
								(list 'Lsyl 'bkSc_k_bk_addr_0 (list 'mEqTrd (list 'opsSym (s1 (sH 6 6))) (list 'mEqTrd (list 'opsSym (sApp 'p4c_idxPlus (sH 6 1) (sH 6 2) (sH 6 3) (sH 6 4) (sH 6 5) '(La1i tu1))) (list 'Lsyl 'p4cLc_k_idx_4 (s1 (sH 6 5))))))))))))
		(theorem F p4t_u1c1 () #"u1 = c1"
			'(Teqtr Tb10 mEqId))
		(theorem F p4t_idxNatQ ((L D class) (j M T set) (Q class))
			#"p4c_src L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> pNat Q -> paLT Q (p4c_size L j M T) -> pNat (p4c_idx L j M T Q)"
			(mm1-proof
				(let* ((up (lambda (k) (list 'Lsyl (sH 6 k) 'anl))) (qQ '(Lsyl anr anr)))
					(let
						((wq (list 'iand '(Lsyl anl anr) (list 'mpbird (list 'Lsyl 'word_ltCongL qQ) (up 6)))))
						(let ((lt (sApp 'p4c_idxLt (up 1) (up 2) (up 3) (up 4) wq)))
							(refine
								(sExps 6 (list '!! 'opsUseNat 'q (sH 6 5) (list 'mpbid (list 'Lsyl 'bNatCong (list 'Lsyl 'p4cLc_k_idx_4 qQ)) (list 'Lsyl 'anl lt))))))))))
		# Template `exit`: load the bit into rdi, `mov rax, 60`, `syscall`; every outcome of the source state is that exit
		(theorem F p4t_stepExit
			((L D class) (c0 set) (Y class) (p r set) (bound tr set) (j M T g w s b m set) (bound x set)
				(o set))
			#"p4c_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T mz)) b m -> p4c_mem L D m -> p4c_here L D c0 j M T g w s m -> bk_node L j M T = ir_exit x -> ir_out word_V (bk_prog L) s o -> p4t_goal L D c0 Y p r tr o"
			(mm1-proof
				(let*
					((H (lambda (i) (sH 11 i)))
						(xe9 (sApp 'p4cP4_xEnd (list 'Lsyl 'anl (sH 9 1)) (sH 9 2) (sH 9 3) (sH 9 4) (sH 9 8))))
					(let ((src (list 'Lsyl 'anl (H 1))))
						(let ((jb (H 2)))
							(let ((wM (H 3)))
								(let ((wT (H 4))) (let ((nd (H 8))) (let ((xe (sApp 'p4cP4_xEnd src jb wM wT nd))) (let ((xa (sApp 'p4cK_xaLt (H 1) (list 'Lsyl 'anl xe) (list 'Lsyl 'anr xe)))) (let ((rd (list 'mpbid '(bkM_rdD sem_ceqidd sem_ceqidd (La1i p4cS_encW1)) (list 'Lsyl 'anrr (H 10))))) (let ((below (list 'Lsyl 'p4cP4_fvalW1 (list 'Lsyl 'anrl (H 10))))) (let ((nv (list 'Lsyl 'indNatCv (list 'Lsyl 'anl below)))) (let ((b01 (list 'Lmpd (list 'Lsyl 'bkP4_bit below) '(eord (exp (orld (mEqTrd anr (La1i (Teqcom bkS_LmzCz))))) (exp (orrd (mEqTrd anr (La1i (Teqcom p4t_u1c1))))))))) (let ((ST (H 11))) (let ((yex (list 'mpbid (sApp 'bkS_srcExit (list 'Lsyl 'anll ST) (list 'Lsyl 'anlr ST) (list 'Lsyl 'anl (H 10)) (list 'mEqTrd (list 'Lsyl 'anrl ST) nd) (list 'Lsyl 'anrr ST)) (H 9)))) (let ((size (mm1-efn (lambda (q) (mm1-lazy (tac-bind (tac-bind (xs-clt q 3) (lambda (%v23) (tac-return (list 'La1i %v23)))) (lambda (%v24) (tac-return (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'p4c_sizeExit nd)) %v24))))))))) (let ((natQ (mm1-efn (lambda (q) (mm1-lazy (tac-bind (xs-cnat q) (lambda (%v25) (tac-return (list 'La1i %v25))))))))) (let ((ins0 (sApp 'p4cP4_insX nd '(orld (orld (iand (La1i mEqId) (La1i mEqId))))))) (let ((ins1 (sApp 'p4cP4_insX nd '(orld (orrd (iand (La1i (Teqcom Tb10)) (La1i mEqId))))))) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (p4t-eq '(ms (ms mz)) 'u2) (lambda (%v26) (tac-return (list 'La1i %v26)))) (lambda (%v27) (tac-return (list 'iand %v27 '(La1i mEqId))))) (lambda (%v28) (tac-return (list 'orrd %v28)))) (lambda (%v29) (tac-return (sApp 'p4cP4_insX nd %v29)))) (lambda (ins2) (let ((slot (mm1-efn (lambda (q ins) (mm1-lazy (tac-bind (mm1-call natQ q) (lambda (%v30) (tac-bind (mm1-call size q) (lambda (%v31) (tac-return (sApp 'p4t_slotQ (H 1) (H 6) jb wM wT %v30 %v31 ins))))))))))) (let ((nK (mm1-efn (lambda (q) (mm1-lazy (tac-bind (mm1-call natQ q) (lambda (%v32) (tac-bind (mm1-call size q) (lambda (%v33) (tac-return (sApp 'p4t_idxNatQ src jb wM wT %v32 %v33))))))))))) (let ((nP (mm1-efn (lambda (q) (mm1-lazy (tac-bind (mm1-call nK q) (lambda (%v34) (tac-return (list 'Lsyl 'bk_addrNat %v34))))))))) (let ((sM '(La1i ir_setIsSet))) (let ((R1s (sApp 'a64f_bankSet '(La1i ir_setIsSet) (list 'La1i (list 'bkLc_natSet (bkM-nat 7))) (list 'Lsyl 'bkLc_natSet nv)))) (tac-bind (xs-cnat '(x_exitNr)) (lambda (natX) (let ((R2s (sApp 'a64f_bankSet R1s '(La1i (bkLc_natSet pZeroNat)) (list 'La1i (list 'bkLc_natSet natX))))) (tac-bind (tac-bind (mm1-call slot 'mz ins0) (lambda (%v35) (tac-return (sApp 'p4t_loadD %v35 (list 'La1i (list 'iani (bkM-nat 7) (bkM-lt 7 8))) (list 'Lsyl 'anl xa) (list 'Lsyl 'anr xa) nv rd)))) (lambda (ld) (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call nP 'mz) (lambda (%v36) (tac-return (list 'sylc 'pAddNat %v36 '(La1i tu8))))) (lambda (%v37) (tac-return (list 'Lsyl 'bkLc_natSet %v37)))) (lambda (%v38) (tac-return (sApp 'p4t_adv ld %v38 R1s sM (H 5))))) (lambda (seenA) (tac-bind (tac-bind (mm1-call slot 'mz ins0) (lambda (%v40) (tac-bind (mm1-call nP 'mz) (lambda (%v41) (tac-bind (tac-bind (p4t-eq '(pAdd u8 u2) 'bk_ten) (lambda (%v39) (tac-return (list 'La1i %v39)))) (lambda (%v42) (tac-return (sApp 'p4t_pads %v40 %v41 R1s sM '(La1i tu8) '(La1i tu2) %v42 '(La1i (!! ax_gen a bk_padAbs)) seenA)))))))) (lambda (seenB) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call nK 'mz) (lambda (%v43) (tac-return (sApp 'p4t_nextSlot src jb wM wT '(La1i pZeroNat) %v43)))) (lambda (%v44) (tac-return (list 'opsSym %v44)))) (lambda (%v45) (tac-return (list 'Lsyl 'p4t_seenCongP %v45)))) (lambda (%v46) (tac-return (list 'mpbird %v46 seenB)))) (lambda (seen1) (tac-bind (tac-bind (mm1-call slot '(ms mz) ins1) (lambda (%v47) (tac-return (sApp 'p4t_moveD %v47 '(La1i pZeroNat) (list 'La1i (bkM-lt 0 16)) (list 'La1i natX))))) (lambda (mv) (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call nP '(ms mz)) (lambda (%v49) (tac-bind (tac-bind (xs-cnat 'bk_ten) (lambda (%v48) (tac-return (list 'La1i %v48)))) (lambda (%v50) (tac-return (list 'sylc 'pAddNat %v49 %v50)))))) (lambda (%v51) (tac-return (list 'Lsyl 'bkLc_natSet %v51)))) (lambda (%v52) (tac-return (sApp 'p4t_adv mv %v52 R2s sM seen1)))) (lambda (seenC) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call natQ '(ms mz)) (lambda (%v53) (tac-bind (mm1-call nK '(ms mz)) (lambda (%v54) (tac-return (sApp 'p4t_nextSlot src jb wM wT %v53 %v54)))))) (lambda (%v55) (tac-return (list 'opsSym %v55)))) (lambda (%v56) (tac-return (list 'Lsyl 'p4t_seenCongP %v56)))) (lambda (%v57) (tac-return (list 'mpbird %v57 seenC)))) (lambda (seen2) (let ((rdiNe (list 'mt (list 'mpbid '(Lsyl ordLtCongR Lid) (list 'La1i (bkM-lt 0 7))) '(ordIrrefl pZeroNat)))) (let ((rdi (list 'mEqTrd (list 'La1i (list 'bkK_movO (bkM-nat 7) (list 'x_putMove 'pZeroNat natX) rdiNe)) (list 'sylc 'bankValue (list 'La1i (bkM-nat 7)) nv)))) (tac-bind (tac-bind (mm1-call slot '(ms (ms mz)) ins2) (lambda (%v58) (tac-bind (mm1-call nP '(ms (ms mz))) (lambda (%v59) (tac-return (sApp 'p4t_sysD %v58 %v59 (list 'La1i (list 'bankValue 'pZeroNat natX)) rdi b01)))))) (lambda (ex) (let ((U (lambda (p) (list 'Lsyl p '(Lsyl anl anl))))) (let ((run (sApp 'p4t_endD (U ex) (U seen2) 'anr (list 'Lsyl '(bi2i mSetEq) (sApp 'p4t_exitBit (U (list 'Lsyl 'p4t_bitNum below)) (U yex) '(Lsyl anr anl)))))) (let ((goal (list 'iand (list '!! 'iald 'd (list 'exp (list 'sylc 'absurd (list 'Lsyl 'irt_exitNJ (list 'Lsyl yex 'anl)) 'anr))) (list '!! 'iald 'bit (list 'exp (list 'exp (list 'exp (list 'Lsyl run '(iand (iand (Lsyl anll anl) anlr) anr))))))))) (refine (sExps 9 (list 'Lmpd (sApp 'p4c_hereArg (sH 9 7) (list 'Lsyl 'anl xe9)) (sElim '(v) (list 'Lmpd (list 'Lsyl 'p4t_hereState (sH 10 7)) (sElim '(z n t) goal)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
