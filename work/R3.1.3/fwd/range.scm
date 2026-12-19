# Copied from R3.4b/range.scm for the byte backend; this is the source
(define-library (R3.1.3 fwd range)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 fwd rangeS) F) R3.1.3/fwd/rangeS:)
		(prefix (only (R3.1.3 fwd walk) F) R3.1.3/fwd/walk:)
		(prefix (only (R3.1.3 fwd budget) F) R3.1.3/fwd/budget:)
		(prefix (only (R3.1.3 stage R3.1.2 fg progCong) F) R3.1.3/stage/R3.1.2/fg/progCong:)
		(prefix (only (R3.1.3 fg bnd) F) R3.1.3/fg/bnd:)
		(prefix (only (R3.1.3 top deepP) F) R3.1.3/top/deepP:)
		(prefix (only (R3.1.3 top dataD) F) R3.1.3/top/dataD:)
		(prefix (only (R3.1.3 top heap) F) R3.1.3/top/heap:)
		(prefix (only (R3.1.3 stagebe R3.2.3 x xiLib) F) R3.1.3/stagebe/R3.2.3/x/xiLib:)
		(only (R3.1.1 stage R2.2-zf.1b core cong) ws-cw)
		(only (R3.1.3 stagebe R3.2.3 x xiLib) xiNat xiSuc)
		(only (R3.1.3 fwd rangeS) rgEexs)
		(only (R3.1.3 fwd rangeW) rgApp))
	(export F)
	(begin
		(define F (unit "R3.1.3/fwd/range"))
		(import-unit F R3.1.3/fwd/rangeS:F)
		(import-unit F R3.1.3/fwd/walk:F)
		(import-unit F R3.1.3/fwd/budget:F)
		(import-unit F R3.1.3/stage/R3.1.2/fg/progCong:F)
		(import-unit F R3.1.3/fg/bnd:F)
		(import-unit F R3.1.3/top/deepP:F)
		(import-unit F R3.1.3/top/dataD:F)
		(import-unit F R3.1.3/top/heap:F)
		(import-unit F R3.1.3/stagebe/R3.2.3/x/xiLib:F)
		(theorem F rgo_reachC ((Pc Pc2 class) (c d set)) #"Pc = Pc2 -> (yReach Pc c d <-> yReach Pc2 c d)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (ws-cw '(yReach Pc c d) 'Pc))))
		(theorem F rgo_elC ((A P P2 class)) #"P = P2 -> (A e. P <-> A e. P2)"
			(mm1-proof (mm1-with-dummies (aux1) (ws-cw '(wcel A P) 'P))))
		(theorem F rgo_belowC ((M M2 class) (x set)) #"M = M2 -> (word_below M x <-> word_below M2 x)"
			(mm1-proof (mm1-with-dummies (aux1) (ws-cw '(word_below M x) 'M))))
		(theorem F rgo_ixB ((s i set)) #"p4t_index s i -> rg_ix s i"
			'Lid)
		# The start is tracked by the frontend simulation
		(theorem F rgo_start ((M B D Args class) (c w set)) #"c ec. fgo_inv M B D Args c w"
			'(mpbir (!! fgo_invAt aux1) @ La1i @ ax_mp mEqId orl))
		# The range from the per-configuration obligation, over the frontend simulation's reach invariant: every index the
		# source applies is in the finite prefix
		(theorem F rgo_rangeOf ((M B D Args K L Dd class) (c0 w set))
			#"fgo_ctx M B D Args c0 w -> rg_win B c0 -> rgg_obl word_V (fe_prog M) (a64_pow2 K) B (fgo_inv M B D Args c0 w) (fgo_ctx M B D Args c0 w) -> bk_prog L = fe_prog M -> bk_ncell (p4_old Dd) = a64_pow2 K -> p4t_range L Dd c0"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
				(begin (define (h x) (list 'Lsyl x 'an3l)) (define CTXF (h 'an4l)) (define W0 (h 'an3lr))
					(define OBL (h 'anllr)) (define PEQ (h 'anlr)) (define NEQ (h 'anr))
					(define REACH (list 'mpbid (list 'Lsyl 'rgo_reachC (list 'Lsyl 'fgx_machP PEQ)) 'anllr))
					(define BLK (rgApp '(rgg_blk fgo_invCl) '(La1i rgo_start) (list 'a1d W0) CTXF OBL REACH))
					(define (l x) (list 'Lsyl x 'anl))
					(define blockP (list 'mpbid (list 'Lsyl 'rgo_elC (l PEQ)) '(Lsyl anllr anr)))
					(define reachP
						(list 'mpbid (list 'Lsyl 'rgo_reachC (list 'Lsyl 'fgx_intP (l PEQ))) '(Lsyl anrr anr)))
					(define RG
						(list 'Lmpd '(Lsyl anrl anr)
							(list 'Lmpd blockP
								(list 'Lmpd '(Lsyl an3l anr) (list 'Lsyl '(!! eal s0) (list 'Lsyl '(!! eal b) (list 'Lsyl '(!! eal sig) (list 'Lsyl '(!! eal e) (list 'Lsyl '(!! eal v) (l BLK))))))))))
					(define OK (list 'Lmpd reachP (list 'Lsyl '(!! eal s) RG)))
					(define IX
						(list 'Lmpd '(Lsyl rgo_ixB (Lsyl anr anl))
							(list 'Lsyl '(!! eal i) (list 'Lsyl 'anl OK))))
					(list 'exp
						(list 'exp
							(list 'exp
								(list 'exp (list '!! 'iald 'c (list '!! 'iald 's (list '!! 'iald 'i (list 'exp (list 'exp (list 'exp (list 'Lmpd 'anlr (rgEexs '(v e sig b s0) (list 'exp (list 'mpbird (list 'Lsyl 'rgo_belowC (l NEQ)) IX)))))))))))))))))
		# The input of an accepted invocation (B1.C)
		(def F r34b_input ((M Args B K class)) wff
			#"ws_valid M /\ fg_room M B (r34_depth M) /\ fg_stk (ws_params (fe_fn M mz)) Args /\ paLT K u20 /\ paLT (x_addr (p4_extent (p4c_total (r34_blocks M)) (r34_data M Args B K))) u80000000")
		(theorem F rgo_expNat ((K class)) #"paLT K u20 -> pNat K"
			`(sylc fgt_leNat (bi2i (ordLtCongR ,(xiSuc 31))) (La1i ,(xiNat 31))))
		(theorem F rgo_ncellC ((D T class)) #"D = T -> bk_ncell D = bk_ncell T" (proof (by cong)))
		# The range (B1.C `r34b_range`) from the per-configuration obligation: the source run of an accepted invocation
		# applies only indices below `2^K`
		(theorem F pub r34b_rangeOf ((M Args B K class) (c0 w set))
			#"r34b_input M Args B K -> r34b_cap M B K -> p4c_init (r34_blocks M) (r34_data M Args B K) c0 w -> fe_world word_V (fe_prog M) B w -> fe_mentry M Args c0 w -> rgg_obl word_V (fe_prog M) (a64_pow2 K) B (fgo_inv M B (r34_depth M) Args c0 w) (fgo_ctx M B (r34_depth M) Args c0 w) -> p4t_range (r34_blocks M) (r34_data M Args B K) c0"
			(begin (define (i x) (list 'Lsyl x 'an5l)) (define VALID (i 'an4l))
				(define HYP
					(list 'iand
						(list 'iand
							(list 'iand (list 'iand VALID (list 'Lsyl 'fg_hzMem VALID)) (list 'Lsyl 'anr (list 'Lsyl 'r34_deep VALID)))
							(i 'an3lr)) (list 'Lsyl 'fg_bndAll VALID)))
				(define CTX (list 'iand (list 'iand (list 'iand HYP (i 'anllr)) 'anllr) 'anlr))
				(define W0
					(list 'Lmpd '(Lsyl anl anlr)
						(list '!! 'sem_eexd 'sp '(exp (mpbird (Lsyl rg_winEq anrl) (La1i rg_winEntry))))))
				(define KN (list 'Lsyl 'rgo_expNat (i 'anlr)))
				(define OLD (list 'Lsyl 'anl (list 'Lsyl 'r34m_D (list 'iand (list 'iand VALID KN) '(La1i fgl_nLenNat)))))
				(define NEQ
					(list 'mEqTrd (list 'Lsyl 'rgo_ncellC OLD)
						(list 'bkM_pow2D (list 'sylc 'r34_dk KN '(La1i fgl_nLenNat)))))
				(list 'exp
					(list 'exp
						(list 'exp
							(list 'exp (list 'exp (rgApp 'rgo_rangeOf CTX W0 'anr (list 'Lsyl 'r34_progV VALID) NEQ))))))))))
