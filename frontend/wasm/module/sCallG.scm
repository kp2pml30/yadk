# Transpiled once from R3.1.3/fg/sCallG.mm1 at 53d8059; this is the source
(define-library (frontend wasm module sCallG)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend wasm module sCallF) F) frontend/wasm/module/sCallF:)
		(rename (only (frontend wasm tactic rules) call-cc call-cw) (call-cc ws-cc) (call-cw ws-cw))
		(only (model yair sumDen) nth)
		(only (frontend wasm module sCallB) fgk-cw-chain)
		(only (frontend wasm module sCallC) fgk-proj)
		(only (model yair irData) ir_numNe)
		(only (model yair irTyping) irt-app irt-expn irt-iands irt-iexs irt-pj irt-up))
	(export F fgk-tab fgk-wld fgk-set fgk-ex6 fgk-wld9 fgk-ctl fgk-orl fgk-keep fgk-cellk)
	(begin
		(define F (unit "frontend/wasm/module/sCallG"))
		(import-unit F frontend/wasm/module/sCallF:F)
		# The WASM successor of a call whose callee exists and whose arguments are present
		(theorem F fgk_enterF ((B F F2 S class)) #"F = F2 -> ws_enter B F S = ws_enter B F2 S"
			(mm1-proof (ws-cc '(ws_enter B F S) 'F)))
		(theorem F fgk_callNext
			((G wff) (M B I R K V L F U Mm Fn class) (hf #"G -> fe_fn M I = Fn") (hnf #"G -> ~ Fn = mz")
				(hp #"G -> ws_le (ws_len (ws_params Fn)) (ws_len K)"))
			#"G -> ws_next M B (ws_run (ws_cons (ws_inst ws_tCall I) R) K V L F U Mm) = ws_if (ws_le (pAdd U (ws_cost Fn)) B) (ws_run (ws_body Fn) bytes_empty (ws_app (ws_rev (seq_take K (ws_len (ws_params Fn)))) (seq_rep mz (ws_len (ws_locals Fn)))) mz (ws_cons (ws_frame (ws_len (ws_results Fn)) R (seq_drop K (ws_len (ws_params Fn))) V L U) F) (pAdd U (ws_cost Fn)) Mm) (ws_budget Mm)"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> ws_at (ws_funcs M) (ws_imm (ws_run (ws_cons (ws_inst ws_tCall I) R) K V L F U Mm)) = Fn")
								(lambda (%v2) (mm1-have 'EQF %v2 '(mEqTrd (sylc ws_atEq (La1i mEqId) (La1i ws_getImmR)) hf))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(mm1-refine '(mEqTrd (La1i (ws_doCall ws_runLive ws_getCode)) (mEqTrd (Lsyl ws_ifF (mtd hnf (exp (mEqTrd (anwl (opsSym EQF)) anr)))) (mEqTrd (Lsyl fgk_enterF EQF) (mEqTrd (Lsyl ws_ifT (mpbird (sylc ws_leCong (La1i mEqId) (La1i (ws_lenEq ws_getStack))) hp)) (La1i (ws_ifEq (ws_leCong (pAddEq ws_getUsed mEqId) mEqId) (ws_runEq mEqId mEqId (ws_appEq (ws_revEq (ws_takeEq ws_getStack mEqId)) mEqId) mEqId (ws_prEq (ws_frameEq mEqId ws_getRestR (ws_dropEq ws_getStack mEqId) ws_getVars ws_getLabels ws_getUsed) ws_getFrames) (pAddEq ws_getUsed mEqId) ws_getMem) (ws_prEq mEqId ws_getMem))))))))
								mm1-refine-value))))))
		# Generic obligation of a block run that exits 1 as WASM runs out of budget
		(theorem F fgk_okBud
			((bound o m set) (G (wff m)) (M B D S class) (d set) (hh #"G -> yHas (ir_dom (fe_prog M)) d")
				(hr #"G -> (yRun (ir_den word_V (fe_prog M)) d o <-> fe_exit word_V c1 o)")
				(hS #"G -> ws_next M B S = ws_budget m"))
			#"G -> fg_ok M B D S d"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> A. o (yRun (ir_machine word_V (fe_prog M)) d o <-> fe_exit word_V c1 o)")
								(lambda (%v3) (mm1-have 'hm %v3 '(iald (bitrd (La1i (ax_mp fe_validProg fe_machRun)) hr)))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(with-dummies (aux1 aux2) '(iand (sem_orN (sem_orN (Lsyl notnot1 hh) (nexd (sylibr notan2 (syld (bi1d (Lsyl eal hm)) (La1i fgc_exitNotU))))) (Lsyl notnot1 (Lmpd (La1i (ax_mp (ax_mp mEqId orl) fgc_exitEx)) (eximd (bi2d (Lsyl eal hm)))))) (iald (syld (bi1d (Lsyl eal hm)) (exp (Lsyl orl (Lsyl orr (iand anr (Lsyl iex (Lsyl orl (anwl hS)))))))))))
								mm1-refine-value))))))
		# The six writes of a frame record: they exist and keep the instance world
		(define (fgk-tab k) (nth (- k 1) '(fera_wvK fera_wvN fera_wvB fera_wvF fera_wvU fera_wvC1)))
		(define (fgk-wld k)
			(if (= k 0) (irt-pj 9 1)
				(irt-app 'fg_worldUp (list 'Lsyl (fgk-wld (- k 1)) 'anl) 'anr (irt-up k (irt-pj 9 2))
					(list 'Lsyl (fgk-tab k) (irt-up k (irt-pj 9 (+ 2 k)))))))
		(define (fgk-set k)
			(irt-up (- k 1) (if (< k 6) (list 'Lsyl 'fgc_w64Set (irt-pj 9 (+ 2 k))) (irt-pj 9 9))))
		(define (fgk-ex6 k)
			(if (= k 7)
				(irt-iands (irt-up 5 'anr) (irt-up 4 'anr) (irt-up 3 'anr) (irt-up 2 'anr) (irt-up 1 'anr)
					'anr)
				(list 'Lmpd
					(irt-app 'fgc_upEx (list 'Lsyl (irt-pj 9 (+ k 1)) (list 'Lsyl 'anl (fgk-wld (- k 1))))
						(irt-up (- k 1) (irt-pj 9 2)) (fgk-set k)) (list 'eximd (list 'exp (fgk-ex6 (+ k 1)))))))
		(define (fgk-wld9 k)
			(if (= k 0) (irt-pj 9 1)
				(irt-app 'fg_worldUp (fgk-wld9 (- k 1)) (list 'Lsyl (irt-pj 6 k) (irt-pj 9 9)) (irt-pj 9 2)
					(list 'Lsyl (fgk-tab k) (irt-pj 9 (+ 2 k))))))
		(theorem F fgk_ex6 ((bound d1 d2 d3 d4 d5 d6 set) (M B J X1 X2 X3 X4 X5 X6 class) (w set))
			#"fe_world word_V (fe_prog M) B w -> ws_w64 J -> ws_w64 X1 -> ws_w64 X2 -> ws_w64 X3 -> ws_w64 X4 -> ws_w64 X5 -> fe_has (fe_prog M) X6 fe_S0 -> ws_isSet X6 -> E. d1 E. d2 E. d3 E. d4 E. d5 E. d6 (fe_up w fe_hK J X1 d1 /\ fe_up d1 fe_hN J X2 d2 /\ fe_up d2 fe_hB J X3 d3 /\ fe_up d3 fe_hF J X4 d4 /\ fe_up d4 fe_hU J X5 d5 /\ fe_up d5 fe_hC1 J X6 d6)"
			(irt-expn 9 (fgk-ex6 1)))
		(theorem F fgk_wUp6 ((M B J X1 X2 X3 X4 X5 X6 class) (w d1 d2 d3 d4 d5 d6 set))
			#"fe_world word_V (fe_prog M) B w -> ws_w64 J -> ws_w64 X1 -> ws_w64 X2 -> ws_w64 X3 -> ws_w64 X4 -> ws_w64 X5 -> fe_has (fe_prog M) X6 fe_S0 -> (fe_up w fe_hK J X1 d1 /\ fe_up d1 fe_hN J X2 d2 /\ fe_up d2 fe_hB J X3 d3 /\ fe_up d3 fe_hF J X4 d4 /\ fe_up d4 fe_hU J X5 d5 /\ fe_up d5 fe_hC1 J X6 d6) -> fe_world word_V (fe_prog M) B d6"
			(irt-expn 9 (fgk-wld9 6)))
		(theorem F fgk_hrUp6 ((M Mem H1 H2 H3 H4 H5 H6 J X1 X2 X3 X4 X5 X6 class) (w d1 d2 d3 d4 d5 d6 set))
			#"fg_hr M Mem w -> (fe_up w H1 J X1 d1 /\ fe_up d1 H2 J X2 d2 /\ fe_up d2 H3 J X3 d3 /\ fe_up d3 H4 J X4 d4 /\ fe_up d4 H5 J X5 d5 /\ fe_up d5 H6 J X6 d6) -> fg_hr M Mem d6"
			`(exp @ sylc fg_hrUp (Lsyl ,(irt-pj 6 6) anr) @ sylc fg_hrUp (Lsyl ,(irt-pj 6 5) anr) @ sylc
				fg_hrUp (Lsyl ,(irt-pj 6 4) anr) @ sylc fg_hrUp (Lsyl ,(irt-pj 6 3) anr) @ sylc fg_hrUp
				(Lsyl ,(irt-pj 6 2) anr) @ sylc fg_hrUp (Lsyl ,(irt-pj 6 1) anr) anl))
		# Generic obligation of a block run that writes a frame record and jumps to one configuration of the successor
		(theorem F fgk_okUp6
			((bound o d1 d2 d3 d4 d5 d6 set) (G wff) (M B D S J X1 X2 X3 X4 X5 X6 class) (F (class d6))
				(d w set) (hh #"G -> yHas (ir_dom (fe_prog M)) d")
				(hr
					#"G -> (yRun (ir_den word_V (fe_prog M)) d o <-> E. d1 E. d2 E. d3 E. d4 E. d5 E. d6 (fe_up w fe_hK J X1 d1 /\ fe_up d1 fe_hN J X2 d2 /\ fe_up d2 fe_hB J X3 d3 /\ fe_up d3 fe_hF J X4 d4 /\ fe_up d4 fe_hU J X5 d5 /\ fe_up d5 fe_hC1 J X6 d6 /\ fe_go o F))")
				(hw #"G -> fe_world word_V (fe_prog M) B w") (hj #"G -> ws_w64 J") (h1 #"G -> ws_w64 X1")
				(h2 #"G -> ws_w64 X2") (h3 #"G -> ws_w64 X3") (h4 #"G -> ws_w64 X4") (h5 #"G -> ws_w64 X5")
				(h6 #"G -> fe_has (fe_prog M) X6 fe_S0") (s6 #"G -> ws_isSet X6") (hf #"G -> ws_isSet F")
				(hS
					#"G /\ (fe_up w fe_hK J X1 d1 /\ fe_up d1 fe_hN J X2 d2 /\ fe_up d2 fe_hB J X3 d3 /\ fe_up d3 fe_hF J X4 d4 /\ fe_up d4 fe_hU J X5 d5 /\ fe_up d5 fe_hC1 J X6 d6) -> fg_in M B D (ws_next M B S) F"))
			#"G -> fg_ok M B D S d"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind (mm1-have 'hm '(iald (bitrd (La1i (ax_mp fe_validProg fe_machRun)) hr)))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (mm1-have 'hex (irt-app 'fgk_ex6 'hw 'hj 'h1 'h2 'h3 'h4 'h5 'h6 's6)) mm1-refine-value)
								(lambda (%_) (tac-bind (with-dummies (aux1 aux2 aux3 aux4) `(iand (sem_orN (sem_orN (Lsyl notnot1 hh) (nexd (sylibr notan2 (syld (bi1d (Lsyl eal hm)) (La1i (eex (eex (eex (eex (eex (eex (Lsyl fek_goNotU anr)))))))))))) (Lsyl notnot1 (Lmpd hex (sem_eexd (sem_eexd (sem_eexd (sem_eexd (sem_eexd (sem_eexd (exp (Lmpd (Lsyl fgc_goEx (anwl hf)) (eximd (exp (mpbird (Lsyl eal (Lsyl hm anll)) ,(irt-iexs 6 '(iand (Lsyl anr anl) anr)))))))))))))))) (iald (syld (bi1d (Lsyl eal hm)) (sem_eexd (sem_eexd (sem_eexd (sem_eexd (sem_eexd (sem_eexd (exp (Lsyl (Lsyl orl orl) (Lmpd (Lsyl anr anr) (fgc_goJ (exp (Lsyl orr (mpbird (Lsyl fgc_inCong anr) (Lsyl hS (iand anll (Lsyl anl (Lsyl anr anl))))))))))))))))))))) mm1-refine-value))))))))
		(theorem F fgk_fctxFn ((M B D class) (w set) (Fs Fn Fn2 Fp Cb U class))
			#"Fn = Fn2 -> (fg_fctx M B D w Fs Fn Fp Cb U <-> fg_fctx M B D w Fs Fn2 Fp Cb U)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (ws-cw '(fg_fctx M B D w Fs Fn Fp Cb U) 'Fn))))
		(theorem F fgk_locsL ((w set) (L L2 V Fp class)) #"L = L2 -> (fg_locs w L V Fp <-> fg_locs w L2 V Fp)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (ws-cw '(fg_locs w L V Fp) 'L))))
		(theorem F fgk_ltEq ((F F2 class)) #"F = F2 -> fg_lt F = fg_lt F2"
			(mm1-proof (ws-cc '(fg_lt F) 'F)))
		(theorem F fgk_tbEq ((F F2 Fp class)) #"F = F2 -> fg_tb F Fp = fg_tb F2 Fp"
			(mm1-proof (ws-cc '(fg_tb F Fp) 'F)))
		(theorem F fgk_ctLR ((F L R D G C A Z P L2 R2 class))
			#"L = L2 -> R = R2 -> (fg_ct F L R D G C A Z P <-> fg_ct F L2 R2 D G C A Z P)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
					(tac-bind (fgk-cw-chain '(fg_ct F L R D G C A Z P) '(L R) '(L2 R2) 2 1)
						(lambda (%v8) (tac-return (irt-expn 2 %v8)))))))
		# The callee activation in a world `e` where the frame is pushed, the arguments sit at `OB` and the locals are zero
		(theorem F fgk_callAct
			((bound f j e set) (G (wff f j e)) (M B D S Fs OB CP1 class) (X U1 SP1 Ka (class f)) (m set)
				(hy #"G -> fg_hyp M B D") (hfn #"G -> fg_fnOf M f")
				(he #"G -> fe_world word_V (fe_prog M) B e /\ fg_hr M m e")
				(hF #"G -> fg_fctx M B D e (ws_cons X Fs) f OB CP1 U1") (hX #"G -> ws_isSet (ws_cons X Fs)")
				(hsP #"G -> fg_seg e (ws_params f) Ka OB")
				(hz
					#"G -> A. j (word_below (ws_len (ws_locals f)) j -> fe_cl e fe_hOS (pAdd (pAdd OB (ws_len (ws_params f))) j) mz)")
				(nOB #"G -> pNat OB") (nCP #"G -> pNat CP1") (hsub #"G -> ws_body f e. fe_sub M")
				(hder
					#"G -> fg_der (ws_funcs M) (fg_lt f) (ws_results f) D (ws_jdg (seq_cons (ws_results f) bytes_empty) (ws_body f) bytes_empty (ws_results f) (ws_peak f))")
				(hrg #"G -> fe_regs SP1 OB CP1 U1")
				(hsp #"G -> SP1 = pAdd (pAdd OB (ws_len (ws_params f))) (ws_len (ws_locals f))")
				(hnx
					#"G -> ws_next M B S = ws_run (ws_body f) bytes_empty (ws_app (ws_rev Ka) (seq_rep mz (ws_len (ws_locals f)))) mz (ws_cons X Fs) U1 m"))
			#"G -> fg_rel M B D (ws_next M B S) (fe_cfg (ws_body f) SP1 OB CP1 U1 e)"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind (mm1-have 'vf `(sylc fg_validFn (Lsyl ,(irt-pj 5 1) hy) hfn))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (mm1-have 'sigP (list 'Lsyl (irt-pj 5 2) 'vf)) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (mm1-have 'tR (list 'Lsyl 'fg_tysSig (list 'Lsyl (irt-pj 5 3) 'vf))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'tL (list 'Lsyl (irt-pj 5 4) 'vf)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'npk (list 'Lsyl (irt-pj 5 5) 'vf)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'lo (irt-app 'fg_locsCall 'sigP 'tL 'hsP 'nOB 'hz)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'nB0 '(sylc pAddNat nOB (La1i fgl_nLenNat))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_len (fg_lt f) = pAdd (ws_len (ws_params f)) (ws_len (ws_locals f))") (lambda (%v10) (mm1-have 'lenLt %v10 '(sylc fg_lenApp (Lsyl fg_tysIsSeq (Lsyl fg_tysSig sigP)) (Lsyl fg_tysIsSeq tL))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> SP1 = pAdd (pAdd OB (ws_len (fg_lt f))) (ws_len bytes_empty)") (lambda (%v11) (mm1-have 'spq %v11 '(mEqTrd hsp (opsSym (mEqTrd (Taddeq2d (La1i ws_lenEmpty)) (mEqTrd (Dadd02 nB0) (mEqTrd (Taddeq2d lenLt) (opsSym (Daddass nOB (La1i fgl_nLenNat) (La1i fgl_nLenNat))))))))))) mm1-refine-value) (lambda (%_) (letrec ((A (lambda (p) (irt-up 2 p)))) (let ((EQ '(Lsyl (bi2i mSetEq) (Lsyl eqcom anr)))) (let ((CB '(Lsyl anr anl))) (let ((r '(La1i mEqId))) (tac-bind (refine (list 'Lmpd '(Lsyl ws_natSet nCP) (list '!! 'sem_eexd 'aux2 (list 'exp (list 'Lmpd '(La1i ax_6) (list '!! 'sem_eexd 'aux1 (list 'exp (irt-app 'fgk_relAct (A '(Lsyl fgt_tySet hsub)) '(La1i (ax_mp fg_stkEmpty fg_stkSet)) (A '(Lsyl fg_stkSet (Lsyl anl (Lsyl fg_locsLen lo)))) '(La1i (ws_natSet pZeroNat)) (A 'hX) '(La1i ws_setSet) (A 'hnx) (A 'he) (A 'hrg) (list 'Lsyl 'Lid (irt-app 'fgc_actIX '(La1i ws_prNe) (list 'mpbid (list 'Lsyl 'fgk_fctxFn EQ) (list 'mpbird (list 'Lsyl 'fgc_fctxCb CB) (A 'hF))) (list 'mpbid (list 'Lsyl 'fgk_locsL (list 'Lsyl 'fgk_ltEq EQ)) (A 'lo)) (list 'mpbid (irt-app 'fgl_fLctxCong EQ (list 'Lsyl 'fgk_tbEq EQ) r r (list 'Taddeq2d (list 'Lsyl 'ws_lenEq (list 'Lsyl 'fgk_ltEq EQ))) r r r CB r) (irt-app 'fg_lctxBase (list 'mpbird '(Lsyl bNatCong (Lsyl anr anl)) (A 'nCP)) (A 'nB0) (A 'tR))) (list 'mpbid (irt-app 'fgk_ctLR (list 'Lsyl 'fgk_ltEq EQ) (list 'Lsyl 'fgk_resEq EQ)) (A '(Lsyl fg_ctDer hder))) (list 'mpbid (list 'sylc 'ws_leCong r (list 'Lsyl 'fgk_tbEq EQ)) (A '(fgl_leId (sylc pAddNat nB0 npk)))) '(La1i fg_segNil) (A 'spq) (A 'hsub) '(La1i (ws_natSet pZeroNat)) (A '(Lsyl fgl_fSeqSet (sylc fgl_isSeqCons (Lsyl fg_tysSet tR) (La1i fgl_isSeqNil)))) (A '(Lsyl fg_tysSet tR)) '(La1i fgl_fAddSet) (A '(Lsyl ws_natSet npk)))))))))))) mm1-refine-value))))))))))))))))))))))))))
		# The written frame record survives in a world that differs only in stack cells
		(define-values (fgk-ctl fgk-orl)
			(letrec
				((fgk-ctl
						(lambda (k)
							(let* ((base (if (= k 1) '(ax_mp mEqId orl) '(ax_mp mEqId orr))))
								(fgk-orl base (- 7 (if (= k 1) 2 k))))))
					(fgk-orl (lambda (p n) (if (= n 0) p (fgk-orl (list 'ax_mp p 'orl) (- n 1))))))
				(values fgk-ctl fgk-orl)))
		(define (fgk-keep k i p)
			(if (> i 6) p (fgk-keep k (+ i 1) (irt-app 'fgc_keep (irt-pj 10 i) (list 'La1i (ir_numNe k i)) p))))
		(define (fgk-cellk k agr)
			(irt-app 'fgl_nClAgrC agr (list 'La1i (fgk-ctl k)) (list 'fgl_leId (irt-pj 10 10))
				(list 'Lsyl 'ordLtSuccSelf (irt-pj 10 10))
				(fgk-keep k (+ k 1) (list 'mpbird (list 'Lsyl 'fe_upSame (irt-pj 10 k)) '(La1i mEqId)))))
		(theorem F fgk_frecE ((w d1 d2 d3 d4 d5 d6 e set) (J Nr OB FP U R P N class))
			#"fe_up w fe_hK J c2 d1 -> fe_up d1 fe_hN J Nr d2 -> fe_up d2 fe_hB J OB d3 -> fe_up d3 fe_hF J FP d4 -> fe_up d4 fe_hU J U d5 -> fe_up d5 fe_hC1 J R d6 -> fg_same d6 e P N -> pNat P -> pNat N -> pNat J -> fg_frec e J Nr OB FP U R"
			(mm1-proof
				(let*
					((agr
							(irt-app '(! fg_agrSame d6 e P N mz mz J (ms J)) (irt-pj 10 7) (irt-pj 10 8)
								(irt-pj 10 9) '(La1i pZeroNat) '(La1i pZeroNat)
								(list 'Lsyl 'orl (list 'fgc_le0 (irt-pj 10 8))))))
					(refine
						(irt-expn 10
							(mm1-apply-variadic irt-iands (map (lambda (k) (fgk-cellk k agr)) '(1 2 3 4 5 6))))))))
		(theorem F fgk_derF ((M F F2 D class))
			#"F = F2 -> (fg_der (ws_funcs M) (fg_lt F) (ws_results F) D (ws_jdg (seq_cons (ws_results F) bytes_empty) (ws_body F) bytes_empty (ws_results F) (ws_peak F)) <-> fg_der (ws_funcs M) (fg_lt F2) (ws_results F2) D (ws_jdg (seq_cons (ws_results F2) bytes_empty) (ws_body F2) bytes_empty (ws_results F2) (ws_peak F2)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
					(ws-cw
						'(fg_der (ws_funcs M) (fg_lt F) (ws_results F) D
							(ws_jdg (seq_cons (ws_results F) bytes_empty) (ws_body F) bytes_empty
								(ws_results F) (ws_peak F))) 'F))))
		(theorem F fgk_deepFn ((M D F class))
			#"fg_deep M D -> fg_fnOf M F -> fg_der (ws_funcs M) (fg_lt F) (ws_results F) D (ws_jdg (seq_cons (ws_results F) bytes_empty) (ws_body F) bytes_empty (ws_results F) (ws_peak F))"
			'(exp @ Lmpd anr @ !! sem_eexd aux1 @ !! sem_eexd aux2 @ exp @ mpbid (Lsyl fgk_derF (Lsyl anr anr))
				(Lmpd (Lsyl anl anr) (Lsyl eal (Lsyl eal (Lsyl anl anl))))))
		(theorem F fgk_zerosEq ((bound j set) (T T2 N N2 class) (e set))
			#"T = T2 -> N = N2 -> (A. j (word_below N j -> fe_cl e fe_hOS (pAdd T j) mz) <-> A. j (word_below N2 j -> fe_cl e fe_hOS (pAdd T2 j) mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(tac-bind
						(fgk-cw-chain '(wal j (wi (word_below N j) (fe_cl e fe_hOS (pAdd T j) mz))) '(T N)
							'(T2 N2) 2 1) (lambda (%v13) (tac-return (irt-expn 2 %v13)))))))
		# A call that fits the budget: the frame record is written, the locals are zero filled, the callee runs
		(theorem F fgk_fitCore
			((bound f d1 d2 d3 d4 d5 d6 e set) (G (wff f)) (M B D S Fs R C0 SP FP CP U OB CP1 class)
				(X Ka SP1 U1 Np Nl Nr Cst Bd (class f)) (d w m set) (hy #"G -> fg_hyp M B D")
				(hw #"G -> fe_world word_V (fe_prog M) B w /\ fg_hr M m w") (hrg #"G -> fe_regs SP FP CP U")
				(hd #"G -> d = fe_cfg C0 SP FP CP U w") (hc0 #"G -> ws_isSet C0")
				(hhc #"G -> fe_has (fe_prog M) C0 fe_S0")
				(blk #"G -> fe_blk (fe_prog M) C0 fe_S0 (fe_tCall Np Nl Nr Cst Bd R)")
				(hfn #"G -> fg_fnOf M f") (hR #"G -> R e. fe_sub M") (hBd #"G -> Bd e. fe_sub M")
				(eNp #"G -> Np = ws_len (ws_params f)") (eNl #"G -> Nl = ws_len (ws_locals f)")
				(eBd #"G -> Bd = ws_body f") (w1 #"G -> ws_w64 Np") (w2 #"G -> ws_w64 Nl")
				(w3 #"G -> ws_w64 Nr") (w4 #"G -> ws_w64 Cst") (fit #"G -> ~ paLT B U1")
				(hOB #"G -> pAdd OB Np = SP") (wOB #"G -> ws_w64 OB") (hSP1 #"G -> pAdd SP Nl = SP1")
				(wSP1 #"G -> ws_w64 SP1") (hCP1 #"G -> pAdd CP (ms mz) = CP1") (wCP1 #"G -> ws_w64 CP1")
				(hU1 #"G -> pAdd U Cst = U1") (wU1 #"G -> ws_w64 U1") (hX #"G -> ws_isSet (ws_cons X Fs)")
				(hV #"G -> ws_isSet (ws_app (ws_rev Ka) (seq_rep mz (ws_len (ws_locals f))))")
				(hnx
					#"G -> ws_next M B S = ws_run (ws_body f) bytes_empty (ws_app (ws_rev Ka) (seq_rep mz (ws_len (ws_locals f)))) mz (ws_cons X Fs) U1 m")
				(hpush
					#"G -> (fe_up w fe_hK CP c2 d1 /\ fe_up d1 fe_hN CP Nr d2 /\ fe_up d2 fe_hB CP OB d3 /\ fe_up d3 fe_hF CP FP d4 /\ fe_up d4 fe_hU CP U d5 /\ fe_up d5 fe_hC1 CP R d6) /\ (fe_world word_V (fe_prog M) B e /\ fg_same d6 e SP Nl) -> fg_fctx M B D e (ws_cons X Fs) f OB CP1 U1 /\ fg_seg e (ws_params f) Ka OB"))
			#"G -> fg_ok M B D S d"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (mm1-have 'nOB '(Lsyl anl wOB)) mm1-refine-value)
						(lambda (%_)
							(tac-bind (tac-bind (mm1-have 'nCP1 '(Lsyl anl wCP1)) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (mm1-have 'wSP (list 'Lsyl (irt-pj 4 1) 'hrg)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'regs1 '(iand (iand (iand wSP1 wOB) wCP1) wU1)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hder (list 'sylc 'fgk_deepFn (list 'Lsyl (irt-pj 5 3) 'hy) 'hfn)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hBf '(mpbid (Lsyl fek_elEq eBd) hBd)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> SP = pAdd OB (ws_len (ws_params f))") (lambda (%v15) (mm1-have 'eSP %v15 '(mEqTrd (opsSym hOB) (sylc pAddEq (La1i mEqId) eNp))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hsp '(mEqTrd (opsSym hSP1) (sylc pAddEq eSP eNl))) mm1-refine-value) (lambda (%_) (letrec ((L (lambda (k p) (irt-up k p)))) (letrec ((A (lambda (p) (list 'anwl p)))) (let ((PP (list 'Lmpd '(iand (Lsyl anr anl) (Lsyl anl anr)) (L 2 'hpush)))) (let ((POST (list 'mpbird (list 'Lsyl 'fgc_relCong (list 'Lsyl 'fgb_cfgC (L 2 'eBd))) (list 'fgk_callAct (L 2 'hy) (L 2 'hfn) (list 'iand '(Lsyl anll anr) (list 'sylc 'fg_hrMs '(Lsyl anr (Lsyl anlr anr)) (list 'sylc 'fgk_hrUp6 (L 2 '(Lsyl anr hw)) '(Lsyl anr anl)))) (list 'Lsyl 'anl PP) (L 2 'hX) (list 'Lsyl 'anr PP) (list 'mpbid (irt-app 'fgk_zerosEq (L 2 'eSP) (L 2 'eNl)) '(Lsyl anr anr)) (L 2 'nOB) (L 2 'nCP1) (L 2 'hBf) (L 2 'hder) (L 2 'regs1) (L 2 'hsp) (L 2 'hnx))))) (let ((ZF (irt-app 'fgk_zfI (A '(mpbird (Lsyl ws_isSetCong hnx) (sylc ws_prSet (La1i (ws_natSet pZeroNat)) (sylc ws_prSet (Lsyl fgt_tySet hBf) (sylc ws_prSet (La1i (ax_mp fg_stkEmpty fg_stkSet)) (sylc ws_prSet hV (sylc ws_prSet (La1i (ws_natSet pZeroNat)) (sylc ws_prSet hX (sylc ws_prSet (Lsyl fgc_w64Set wU1) (La1i ws_setSet)))))))))) (A '(mpbird (Lsyl fgk_liveCong hnx) (La1i ws_runLive))) (A '(Lsyl fgc_w64Set wSP)) (A '(Lsyl fgc_w64Set w2)) (A '(Lsyl fgt_tySet hBd)) (irt-app 'fgk_wUp6 (A '(Lsyl anl hw)) (A (list 'Lsyl (irt-pj 4 3) 'hrg)) '(La1i fer_w64two) (A 'w3) (A 'wOB) (A (list 'Lsyl (irt-pj 4 2) 'hrg)) (A (list 'Lsyl (irt-pj 4 4) 'hrg)) (A '(Lsyl fg_hasSub hR)) 'anr) (A 'regs1) (A 'wSP) (A 'w2) (A '(mpbird (Lsyl fgc_w64Cong hSP1) wSP1)) (list 'iald (list 'exp POST))))) (tac-bind (with-dummies (aux1 aux2 aux3 aux4 aux5) (list 'fgk_okUp6 (irt-app 'fgd_hasCfg 'hhc 'hc0 'hrg 'hd) (irt-app 'fe_rCallFit 'blk 'hc0 'hd 'hrg '(Lsyl anl (Lsyl anl hw)) 'w1 'w2 'w3 'w4 '(Lsyl anl (Lsyl fe_budgetRead (Lsyl anl hw))) '(Lsyl anr (Lsyl fe_budgetRead (Lsyl anl hw))) 'fit 'hOB 'wOB 'hSP1 'wSP1 'hCP1 'wCP1 'hU1 'wU1 '(Lsyl fgt_tySet hBd) '(Lsyl fgt_tySet hR) '(Lsyl fg_hasSub hR) '(Lsyl fg_hasSub hBd) '(La1i fg_hasZf)) '(Lsyl anl hw) (list 'Lsyl (irt-pj 4 3) 'hrg) '(La1i fer_w64two) 'w3 'wOB (list 'Lsyl (irt-pj 4 2) 'hrg) (list 'Lsyl (irt-pj 4 4) 'hrg) '(Lsyl fg_hasSub hR) '(Lsyl fgt_tySet hR) (irt-app 'fgk_cfgZSet '(La1i fgk_aZfSet) '(Lsyl fgc_w64Set wSP) '(Lsyl fgc_w64Set w2) '(Lsyl fgc_w64Set wSP1) '(Lsyl fgc_w64Set wOB) '(Lsyl fgc_w64Set wCP1) '(Lsyl fgc_w64Set wU1) '(Lsyl fgt_tySet hBd)) (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orr ZF))))) mm1-refine-value)))))))))))))))))))))))))
		# The block of `call I` before `R` and the numbers of the callee `F`
		(theorem F fgk_fnSet ((M F class)) #"fg_fnOf M F -> ws_isSet F"
			'(!! eex aux1 @ !! eex aux2 @ Lsyl iex anr))
		(theorem F fgk_bodySetEq ((F F2 class)) #"F = F2 -> fe_set (ws_body F) = fe_set (ws_body F2)"
			(mm1-proof (mm1-with-dummies (aux1) (ws-cc '(fe_set (ws_body F)) 'F))))
		(theorem F fgk_callee
			((G wff) (M B D I R F U class) (hy #"G -> fg_hyp M B D") (hfn #"G -> fg_fnOf M F")
				(hfe #"G -> fe_fn M I = F") (hsub #"G -> ws_cons (ws_inst ws_tCall I) R e. fe_sub M")
				(nU #"G -> pNat U") (uB #"G -> ws_le U B"))
			#"G -> fe_blk (fe_prog M) (ws_cons (ws_inst ws_tCall I) R) fe_S0 (fe_tCall (fe_set (ws_len (ws_params F))) (fe_set (ws_len (ws_locals F))) (fe_set (ws_len (ws_results F))) (fe_set (ws_cost F)) (fe_set (ws_body F)) R) /\ ws_isSet (ws_cons (ws_inst ws_tCall I) R) /\ fe_set (ws_len (ws_params F)) = ws_len (ws_params F) /\ fe_set (ws_len (ws_locals F)) = ws_len (ws_locals F) /\ fe_set (ws_len (ws_results F)) = ws_len (ws_results F) /\ fe_set (ws_cost F) = ws_cost F /\ fe_set (ws_body F) = ws_body F /\ ws_w64 (ws_len (ws_params F)) /\ ws_w64 (ws_len (ws_locals F)) /\ ws_w64 (ws_len (ws_results F)) /\ ws_w64 (ws_cost F) /\ ws_w64 (pAdd U (ws_cost F)) /\ ws_body F e. fe_sub M /\ R e. fe_sub M"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind (mm1-have 'vf `(sylc fg_validFn (Lsyl ,(irt-pj 5 1) hy) hfn))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind (tac-bind (mm1-have 'sr '(Lsyl fg_subRest hsub)) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (mm1-have 'bs '(sylc fg_blkSub hy hsub)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'sF '(Lsyl fgk_fnSet hfn)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'sBd (fgk-proj '(f s s s) 'sF)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'rc (irt-app 'fg_roomCost (list 'Lsyl (irt-pj 5 4) 'hy) 'hfn 'nU 'uB)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'npk (list 'Lsyl (irt-pj 5 5) 'vf)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'nNp '(La1i fgl_nLenNat)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'nNl '(La1i fgl_nLenNat)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'nPL '(sylc pAddNat nNp nNl)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'nX '(sylc pAddNat nPL npk)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le (pAdd (pAdd (ws_len (ws_params F)) (ws_len (ws_locals F))) (ws_peak F)) (ws_cost F)") (lambda (%v17) (mm1-have 'lX %v17 '(fgl_leAdd nX (La1i fgl_nTwoNat))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'lPL '(fgl_leTr nPL nX (fgl_leAdd nPL npk) lX)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'wcm '(Lsyl anl rc)) mm1-refine-value) (lambda (%_) (letrec ((S (lambda (p) (list 'Lsyl 'fg_setId p)))) (tac-bind (mm1-refine (irt-iands (list 'mpbid (list 'Lsyl 'fgc_blkCong (irt-app 'fg_tmplCall (list 'Lsyl (irt-pj 4 2) 'sr) (list 'Lsyl (irt-pj 4 3) 'sr) 'hfe (list 'Lsyl (irt-pj 5 1) 'vf))) '(Lsyl anr bs)) '(Lsyl anl bs) (S '(La1i (ws_natSet fgl_nLenNat))) (S '(La1i (ws_natSet fgl_nLenNat))) (S '(La1i (ws_natSet fgl_nLenNat))) (S '(La1i (ws_natSet fgl_nCostNat))) (S 'sBd) '(fgk_w64Le nNp (fgl_leTr nNp nPL (fgl_leAdd nNp nNl) lPL) wcm) '(fgk_w64Le nNl (fgl_leTr nNl nPL (fgl_nLeAddL nNp nNl) lPL) wcm) (list 'fgk_w64Le '(La1i fgl_nLenNat) (list 'Lsyl 'fg_sigLen (list 'Lsyl (irt-pj 5 3) 'vf)) '(La1i fgk_w64one)) 'wcm '(Lsyl anr rc) (list 'mpbid '(Lsyl fek_elEq (mEqTrd (Lsyl fgk_bodySetEq hfe) (Lsyl fg_setId sBd))) '(La1i fg_subBody)) (list 'Lsyl (irt-pj 4 4) 'sr))) mm1-refine-value)))))))))))))))))))))))))))))))))))
