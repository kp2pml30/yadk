# Transpiled once from R3.1.3/fg/sCallA.mm1 at 53d8059; this is the source
(define-library (frontend wasm module sCallA)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend wasm module sData) F) frontend/wasm/module/sData:)
		(prefix (only (frontend wasm module sCtlC) F) frontend/wasm/module/sCtlC:)
		(only (model wasm core cong) ws-cc ws-cw ws-subst)
		(only (frontend wasm instr valid) fev-by)
		(only (model yair irTyping) irt-app irt-expn irt-iands irt-iexs irt-pj irt-up))
	(export F fgk-chain fgk-cw-chain fgk-cc-chain fgk-intro)
	(begin
		(define F (unit "frontend/wasm/module/sCallA"))
		(import-unit F frontend/wasm/module/sData:F)
		(import-unit F frontend/wasm/module/sCtlC:F)
		(define (fgk-chain prove join)
			(letrec ((chain (lambda (e vs vs2 n i)
				(tac-bind (prove e (car vs)) (lambda (step)
					(let ((p (list 'Lsyl step (irt-pj n i))))
						(if (null? (cdr vs)) (tac-return p)
							(tac-bind (chain (ws-subst e (list (car vs)) (list (car vs2))) (cdr vs) (cdr vs2) n (+ i 1))
								(lambda (rest) (tac-return (list join p rest))))))))))) chain))
		(define fgk-cw-chain (fgk-chain ws-cw 'bitrd))
		(define fgk-cc-chain (fgk-chain ws-cc 'mEqTrd))
		(define (fgk-intro ps body k)
			(if (mm1-null? ps) body
				(list 'Lmpd (irt-up (- k 1) (car ps))
					(list 'sem_eexd (list 'exp (fgk-intro (cdr ps) body (+ k 1)))))))
		# A world given by a set variable may be renamed
		(theorem F fgk_stW ((s s2 h m set)) #"s =s s2 -> (state_table s h m <-> state_table s2 h m)"
			'(!! exeqd g @ !! exeqd t @ aneq1d opOut))
		(theorem F fgk_tcW ((s s2 h i x set)) #"s =s s2 -> (table_cell s h i x <-> table_cell s2 h i x)"
			'(!! exeqd t @ aneq1d fgk_stW))
		(theorem F fgk_clW ((w w2 set) (H I X class)) #"w =s w2 -> (fe_cl w H I X <-> fe_cl w2 H I X)"
			'(!! exeqd h @ !! exeqd i @ !! exeqd x @ aneq2d fgk_tcW))
		(theorem F fgk_cellsW ((V P H E class) (w w2 set))
			#"w =s w2 -> (fe_cells V P H E w <-> fe_cells V P H E w2)"
			'(!! exeqd h @ !! exeqd t @ aneq2d @ !! aleqd i @ imeq2d @ !! exeqd x @ aneq1d fgk_tcW))
		(theorem F fgk_budgetW ((V B class) (w w2 set)) #"w =s w2 -> (fe_budget V B w <-> fe_budget V B w2)"
			'(!! exeqd h @ !! exeqd i @ aneq2d @ !! aleqd x @ imeq1d fgk_tcW))
		(theorem F fgk_worldW ((V P B class) (w w2 set))
			#"w =s w2 -> (fe_world V P B w <-> fe_world V P B w2)"
			'(aneqd
				(aneqd
					(aneqd
						(aneqd
							(aneqd (aneqd (aneqd (aneqd (aneqd fgk_cellsW fgk_cellsW) fgk_cellsW) fgk_cellsW) fgk_cellsW) fgk_cellsW)
							fgk_cellsW) fgk_cellsW) fgk_cellsW) fgk_budgetW))
		(theorem F fgk_msEq ((w e set)) #"w =s e -> fem_msame w e"
			'(!! iald aux1 @ !! iald aux2 @ bicomd state_memCongS))
		(theorem F fgk_segW ((A K Bs class) (w w2 set)) #"w =s w2 -> (fg_seg w A K Bs <-> fg_seg w2 A K Bs)"
			'(aneq2d @ !! aleqd i @ !! aleqd j @ imeq2d @ imeq2d @ imeq2d fgk_clW))
		# Congruences
		(theorem F fgk_cfgEq ((C Sp Fp Cp U C2 Sp2 Fp2 Cp2 U2 W class))
			#"C = C2 -> Sp = Sp2 -> Fp = Fp2 -> Cp = Cp2 -> U = U2 -> fe_cfg C Sp Fp Cp U W = fe_cfg C2 Sp2 Fp2 Cp2 U2 W"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
					(tac-bind (fgk-cc-chain '(fe_cfg C Sp Fp Cp U W) '(C Sp Fp Cp U) '(C2 Sp2 Fp2 Cp2 U2) 5 1)
						(lambda (%v9) (tac-return (irt-expn 5 %v9)))))))
		(theorem F fgk_cfgW ((C Sp Fp Cp U W W2 class))
			#"W = W2 -> fe_cfg C Sp Fp Cp U W = fe_cfg C Sp Fp Cp U W2"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12) (ws-cc '(fe_cfg C Sp Fp Cp U W) 'W))))
		(theorem F fgk_regsEq ((A B C D A2 B2 C2 D2 class))
			#"A = A2 -> B = B2 -> C = C2 -> D = D2 -> (fe_regs A B C D <-> fe_regs A2 B2 C2 D2)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
					(tac-bind (fgk-cw-chain '(fe_regs A B C D) '(A B C D) '(A2 B2 C2 D2) 4 1)
						(lambda (%v12) (tac-return (irt-expn 4 %v12)))))))
		(theorem F fgk_rootEq ((M C K Sp V Ls Fs U Fp Cp C2 K2 Sp2 V2 Ls2 Fs2 U2 Fp2 Cp2 class) (w set))
			#"C = C2 -> K = K2 -> Sp = Sp2 -> V = V2 -> Ls = Ls2 -> Fs = Fs2 -> U = U2 -> Fp = Fp2 -> Cp = Cp2 -> (fg_root M w C K V Ls Fs U Sp Fp Cp <-> fg_root M w C2 K2 V2 Ls2 Fs2 U2 Sp2 Fp2 Cp2)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18)
					(tac-bind
						(fgk-cw-chain '(fg_root M w C K V Ls Fs U Sp Fp Cp) '(C K Sp V Ls Fs U Fp Cp)
							'(C2 K2 Sp2 V2 Ls2 Fs2 U2 Fp2 Cp2) 9 1)
						(lambda (%v14) (tac-return (irt-expn 9 %v14)))))))
		(theorem F fgk_hrEq ((M A A2 class) (w set)) #"A = A2 -> (fg_hr M A w <-> fg_hr M A2 w)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (ws-cw '(fg_hr M A w) 'A))))
		# Root introduction
		(theorem F fgk_relR0 ((bound c k v ls fs u m sp fp cp w set) (M B D S d class))
			#"S = ws_run c k v ls fs u m -> d = fe_cfg c sp fp cp u w -> fe_world word_V (fe_prog M) B w /\ fg_hr M m w -> fe_regs sp fp cp u -> fg_root M w c k v ls fs u sp fp cp -> fg_rel M B D S d"
			`(exp @ exp @ exp @ exp ,(irt-iexs 11 '(iand anl (Lsyl orl anr)))))
		(theorem F fgk_relRoot ((bound w set) (M B D S C K Mm Sp class))
			#"ws_isSet C -> ws_isSet K -> ws_isSet Mm -> ws_isSet Sp -> S = ws_run C K bytes_empty mz mz mz Mm -> fe_world word_V (fe_prog M) B w /\ fg_hr M Mm w -> fe_regs Sp mz mz mz -> fg_root M w C K bytes_empty mz mz mz Sp mz mz -> fg_rel M B D S (fe_cfg C Sp mz mz mz w)"
			(mm1-proof
				(let* ((H (lambda (j) (irt-up 11 (irt-pj 8 j)))) (E (lambda (l) (irt-up (- 11 l) 'anr))))
					(let* ((S (lambda (l) (list 'Lsyl 'Teqcom (E l)))) (z '(La1i (ws_natSet pZeroNat))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
							(irt-expn 8
								(fgk-intro (list (list 'sylc 'fgc_cfgSet (irt-pj 8 1) (irt-pj 8 7)) (irt-pj 8 1) (irt-pj 8 2) (irt-pj 8 3) (irt-pj 8 4) z z z z z z) (list 'mpbid (list 'Lsyl 'fgc_relCong (E 1)) (irt-app 'fgk_relR0 (list 'mEqTrd (H 5) (list 'ws_runEqd (S 2) (S 3) (S 6) (S 7) (S 8) (S 9) (S 4))) (list 'mEqTrd (E 1) (irt-app 'fgk_cfgEq (S 2) (S 5) (S 10) (S 11) (S 9))) (list 'iand (list 'Lsyl 'anl (H 6)) (list 'mpbid (list 'Lsyl 'fgk_hrEq (S 4)) (list 'Lsyl 'anr (H 6)))) (list 'mpbid (irt-app 'fgk_regsEq (S 5) (S 10) (S 11) (S 9)) (H 7)) (list 'mpbid (irt-app 'fgk_rootEq (S 2) (S 3) (S 5) (S 6) (S 7) (S 8) (S 9) (S 10) (S 11)) (H 8)))) 1)))))))
		# Host arguments in the stack table as an operand segment
		(theorem F fgk_w64z () #"ws_w64 mz"
			'(mpbi (ax_mp fe_czMz fgc_w64Cong) fer_w64z))
		(theorem F fgk_w64one () #"ws_w64 (ms mz)"
			'(mpbi (ax_mp fe_c1Ms fgc_w64Cong) fer_w64u))
		(theorem F fgk_repWord ((T K X class)) #"fe_rep T K X -> X = fg_word T K"
			'(eori (mEqTrd anr (opsSym (mEqTrd (Lsyl fgl_sWordT anl) (La1i fg_word32))))
				(mEqTrd anr (opsSym (mEqTrd (Lsyl fgl_sWordT anl) (La1i fg_word64))))))
		(theorem F fgk_repTy ((T K X class)) #"fe_rep T K X -> T = mz \/ T = ms mz"
			'(eori (Lsyl orl anl) (Lsyl orr anl)))
		(theorem F fgk_segOne
			((G wff) (w set) (T K class) (hst #"G -> fg_stk T K")
				(hT #"G -> T = seq_cons (ws_at T mz) bytes_empty") (hts #"G -> ws_isSet (ws_at T mz)")
				(hcl #"G -> fe_cl w fe_hOS mz (fg_word (ws_at T mz) (ws_at K mz))"))
			#"G -> fg_seg w T K mz"
			(mm1-proof
				(let*
					((ni '(Lsyl indNatCv (Lsyl anll anr))) (nj '(Lsyl indNatCv (Lsyl anlr anr)))
						(len
							'(mEqTrd (Lsyl fg_stkLen hst)
								(mEqTrd (Lsyl ws_lenEq hT) (Lsyl ws_lenOf (sylc ws_consSeq (Lsyl ws_univ hts) (La1i (! seq_emptySeq seq_univ))))))))
					(let*
						((s2
								`(mpbid (sylc pPeano2 (sylc pAddNat ,ni ,nj) (La1i pZeroNat)) (mEqTrd (opsSym (DaddS1 ,ni ,nj)) (mEqTrd (Lsyl anr anr) (anwl ,len))))))
						(let*
							((i0 `(fgl_sAddZeroL ,ni ,nj ,s2))
								(j0 `(fgl_sAddZeroL ,nj ,ni (mEqTrd (Daddcom ,nj ,ni) ,s2))))
							(refine
								`(!! fgl_sSegI aux1 aux2 hst ,(irt-app 'fgl_sClEq '(anwl hcl) `(mEqTrd (Taddeq2d ,j0) (Dadd02 (La1i pZeroNat))) `(sylc fgl_sWordEq (sylc ws_atEq (La1i mEqId) ,i0) (sylc ws_atEq (La1i mEqId) ,i0))))))))))
		(theorem F fgk_stackSeg
			((G wff) (T K class) (sp w set) (hst #"G -> fg_stk T K") (hs #"G -> fe_stack T K sp w"))
			#"G -> fg_seg w T K mz /\ sp = ws_len K /\ ws_w64 sp"
			(mm1-proof
				(let* ((b (lambda (i) (list 'Lsyl (irt-pj 7 i) 'anr))))
					(let* ((hts (list 'Lsyl 'fgl_sTySet (list 'Lsyl 'fgk_repTy (b 7)))))
						(let*
							((cellx (irt-app 'fer_clMk (b 1) (b 2) (b 6)))
								(len (list 'mEqTrd '(Lsyl fg_stkLen (anwl hst)) (list 'mEqTrd (list 'Lsyl 'ws_lenEq (b 3)) (list 'Lsyl 'ws_lenOf (list 'sylc 'ws_consSeq (list 'Lsyl 'ws_univ hts) '(La1i (! seq_emptySeq seq_univ))))))))
							(refine
								(list 'Lmpd 'hs (list 'eord '(exp (iand (iand (mpbird (bitrd (Lsyl fgb_segA (Lsyl anll anr)) (Lsyl fgc_segK (Lsyl anlr anr))) (La1i fg_segNil)) (mEqTrd (Lsyl anr anr) (opsSym (mEqTrd (Lsyl ws_lenEq (Lsyl anlr anr)) (La1i ws_lenEmpty))))) (mpbird (Lsyl fgc_w64Cong (Lsyl anr anr)) (La1i fgk_w64z)))) (list '!! 'sem_eexd 'aux1 (list '!! 'sem_eexd 'aux2 (list '!! 'sem_eexd 'aux3 (list 'exp (irt-iands (list 'fgk_segOne '(anwl hst) (b 3) hts (irt-app 'fgl_sClEq cellx '(La1i mEqId) (list 'opsSym (list 'Lsyl 'fgk_repWord (b 7))))) (list 'mEqTrd (b 5) (list 'opsSym len)) (list 'mpbird (list 'Lsyl 'fgc_w64Cong (b 5)) '(La1i fgk_w64one)))))))))))))))
		# The initial memory of a valid module that fits is a set
		(theorem F fgk_imgSet ((M class))
			#"ws_valid M -> ws_fits M -> ws_isSet (ws_image (ws_data M) (ws_memSize M))"
			(mm1-proof
				(let* ((ds '(sylc seq_widen (Lsyl (bi1i seq_bytes) anr) (iald (La1i (La1i seq_univAt))))))
					(let* ((nn (list 'Lsyl 'seq_nat ds)) (ln (list 'Lsyl 'ws_lenOf ds)))
						(let* ((fits (list 'mpbid (list 'sylc 'ws_leCong ln '(La1i mEqId)) '(Lsyl anr anl))))
							(let* ((nZ (list 'sylc 'fgl_leNatR nn fits)) (nd '(Lsyl indNatCv (Lsyl anl anr))))
								(let* ((e2 (list 'mpbid (list 'sylc 'pPeano2 (list 'sylc 'pAddNat (list 'anwl nn) nd) (list 'anwl nZ)) (list 'mEqTrd (list 'opsSym (list 'DaddS1 (list 'anwl nn) nd)) '(Lsyl anr anr))))) (let* ((mi (list 'opsSym (list 'mEqTrd (list 'Lsyl 'ws_minusEqN (list 'anwl ln)) (irt-app 'ws_minusOf (list 'anwl nn) nd e2))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12) (list 'exp (list 'Lmpd (list 'Lsyl (irt-pj 5 3) 'anl) (list 'sem_eexd (list 'exp (list 'Lmpd fits (list 'sem_eexd (list 'exp (list 'Lsyl 'ws_seqSet (list 'sylc 'ws_appSeq (list 'anwl ds) (list 'mpbid (list 'Lsyl 'seq_ofCong (list 'Lsyl 'ws_repEq mi)) (list 'Lsyl 'ws_repSeqZ nd))))))))))))))))))))
		# The entry block
		(theorem F fgk_hasEntry ((M class)) #"fe_has (fe_prog M) fe_aEntry fe_S0"
			(mm1-proof
				(fev-by '(sv_blkIn _ _ _ (Lsyl (bi2i fev_progAt) (Lsyl orl (Lsyl orl (Lsyl orl orr))))))))
		(theorem F fgk_aeSet () #"ws_isSet fe_aEntry"
			'(ax_mp ir_czIsSet (ax_mp ir_czIsSet ir_pairIsSet)))
		(theorem F fgk_entGo
			((bound o e set) (G wff) (M B D X C class) (c set) (hh #"G -> yHas (ir_dom (fe_prog M)) c")
				(hr #"G -> (yRun (ir_den word_V (fe_prog M)) c o <-> fe_go o C)") (hc #"G -> ws_isSet C")
				(hS #"G -> fg_rel M B D X C"))
			#"G -> ~ yBad (ir_machine word_V (fe_prog M)) (ir_dom (fe_prog M)) c /\ A. o (yRun (ir_machine word_V (fe_prog M)) c o -> E. e (yJc o e /\ fg_rel M B D X e) \/ (fe_exit word_V c1 o /\ X = ws_bounds mz))"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> A. o (yRun (ir_machine word_V (fe_prog M)) c o <-> fe_go o C)")
								(lambda (%v17) (mm1-have 'hm %v17 '(iald (bitrd (La1i (ax_mp fe_validProg fe_machRun)) hr)))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(refine '(iand (sem_orN (sem_orN (Lsyl notnot1 hh) (nexd (sylibr notan2 (syld (bi1d (Lsyl eal hm)) (La1i fek_goNotU))))) (Lsyl notnot1 (Lmpd (Lsyl fgc_goEx hc) (eximd (bi2d (Lsyl eal hm)))))) (iald (syld (bi1d (Lsyl eal hm)) (syl6 orl (fgc_goJ (exp (mpbird (Lsyl fgc_relCong anr) (anwl hS)))))))))
								mm1-refine-value))))))
		(theorem F fgk_entTrap
			((bound o e set) (G wff) (M B D X class) (c set) (hh #"G -> yHas (ir_dom (fe_prog M)) c")
				(hr #"G -> (yRun (ir_den word_V (fe_prog M)) c o <-> fe_exit word_V c1 o)")
				(hS #"G -> X = ws_bounds mz"))
			#"G -> ~ yBad (ir_machine word_V (fe_prog M)) (ir_dom (fe_prog M)) c /\ A. o (yRun (ir_machine word_V (fe_prog M)) c o -> E. e (yJc o e /\ fg_rel M B D X e) \/ (fe_exit word_V c1 o /\ X = ws_bounds mz))"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> A. o (yRun (ir_machine word_V (fe_prog M)) c o <-> fe_exit word_V c1 o)")
								(lambda (%v18) (mm1-have 'hm %v18 '(iald (bitrd (La1i (ax_mp fe_validProg fe_machRun)) hr)))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(refine '(iand (sem_orN (sem_orN (Lsyl notnot1 hh) (nexd (sylibr notan2 (syld (bi1d (Lsyl eal hm)) (La1i fgc_exitNotU))))) (Lsyl notnot1 (Lmpd (La1i (ax_mp (ax_mp mEqId orl) fgc_exitEx)) (eximd (bi2d (Lsyl eal hm)))))) (iald (syld (bi1d (Lsyl eal hm)) (exp (Lsyl orr (iand anr (anwl hS))))))))
								mm1-refine-value))))))
		# The entry heap holds the initial memory of a module whose data fits
		(theorem F fgk_hinitHr ((M class) (w set))
			#"ws_fits M -> fe_hinit M w -> fg_hr M (ws_image (ws_data M) (ws_memSize M)) w"
			(with-dummies (aux1)
				'(exp @ iand (Lsyl anl anr) @ !! iald i @ exp @ mpbid (Lsyl fem_hbCongB @ Lsyl ws_ifT anll) @
					Lmpd anr @ Lsyl (!! eal i) @ Lsyl anr anlr)))
		# The host entry: the root runs `call 0` on the arguments, or instantiation traps
		(theorem F pub fg_okEntry ((M B D Args class) (c w set) (bound o e set))
			#"fg_hyp M B D -> fg_stk (ws_params (fe_fn M mz)) Args -> fe_world word_V (fe_prog M) B w -> fe_mentry M Args c w -> ~ yBad (ir_machine word_V (fe_prog M)) (ir_dom (fe_prog M)) c /\ A. o (yRun (ir_machine word_V (fe_prog M)) c o -> E. e (yJc o e /\ fg_rel M B D (ws_boot M Args) e) \/ (fe_exit word_V c1 o /\ ws_boot M Args = ws_bounds mz))"
			(mm1-proof
				(let*
					((hy (irt-up 1 (irt-pj 4 1))) (hst (irt-up 1 (irt-pj 4 2))) (hw (irt-up 1 (irt-pj 4 3)))
						(hc '(Lsyl anl anr)) (e '(La1i mEqId)))
					(let* ((ss (list 'fgk_stackSeg hst '(Lsyl anr anr))))
						(let*
							((regs (irt-iands (list 'Lsyl 'anr ss) '(La1i fgk_w64z) '(La1i fgk_w64z) '(La1i fgk_w64z))))
							(let*
								((yhas (irt-app 'fgd_hasCfg '(La1i fgk_hasEntry) '(La1i fgk_aeSet) regs hc)) (blk (list 'Lsyl 'fg_blkEntry hy)))
								(let* ((segW (list 'mpbid '(Lsyl fgk_segW (Lsyl eqcom anr)) (irt-up 2 (list 'Lsyl 'anl (list 'Lsyl 'anl ss))))) (wW (list 'iand (list 'mpbid '(Lsyl fgk_worldW (Lsyl eqcom anr)) (irt-up 2 hw)) (list 'sylc 'fg_hrMs '(Lsyl fgk_msEq (Lsyl eqcom anr)) (list 'sylc 'fgk_hinitHr '(Lsyl anr anl) (irt-up 3 (list 'Lsyl 'anr (irt-pj 4 4)))))))) (let* ((rel0 (irt-app 'fgk_relRoot '(La1i fev_cInvS) (irt-up 2 (list 'Lsyl 'fg_stkSet hst)) (list 'sylc 'fgk_imgSet (irt-up 2 (list 'Lsyl (irt-pj 5 1) hy)) '(Lsyl anr anl)) '(La1i ws_setSet) '(Lsyl ws_ifT (Lsyl anr anl)) wW (irt-up 2 regs) (irt-iands e e e e e e (list 'Lsyl 'orl (list 'iand e segW)) (irt-up 2 (list 'Lsyl 'anr (list 'Lsyl 'anl ss))))))) (let* ((rel (list 'Lmpd '(La1i ax_6) (list 'sem_eexd (list 'exp (list 'mpbid '(Lsyl fgc_relCong (Lsyl fgk_cfgW (Lsyl (bi2i mSetEq) anr))) rel0)))))) (with-dummies (aux1 aux2) (irt-expn 4 (list 'Lmpd (list 'Lsyl 'anl (irt-pj 4 4)) (list 'sem_eexd (list 'exp (list 'fgc_casesd (list 'fgk_entGo (list 'anwl yhas) (irt-app 'fe_rInvoke (list 'mpbid '(Lsyl fgc_blkCong (Lsyl ws_ifT anr)) (list 'anwl blk)) '(La1i fgk_aeSet) (list 'anwl hc) (list 'anwl regs) '(La1i (ax_mp fg_subInvoke fg_hasSub))) (list 'sylc 'fgc_cfgSet '(La1i fev_cInvS) (list 'anwl regs)) rel) (list 'fgk_entTrap (list 'anwl yhas) (irt-app 'fg_rTrap (list 'mpbid '(Lsyl fgc_blkCong (Lsyl ws_ifF anr)) (list 'anwl blk)) '(La1i fgk_aeSet) (list 'anwl hc) (list 'anwl regs)) '(Lsyl ws_ifF anr)))))))))))))))))))
