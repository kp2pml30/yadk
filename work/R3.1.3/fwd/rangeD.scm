# Copied from R3.4b/rangeD.scm for the byte backend; this is the source
(define-library (R3.1.3 fwd rangeD)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 fwd rangeA) F) R3.1.3/fwd/rangeA:)
		(only (R3.1.3 stage R2.3.2b yair irSem) sem-app)
		(only (R3.1.3 stage R2.3.2b yair irTyping) irt-iands irt-pj)
		(only (R3.1.3 fwd rangeA) rgoFin)
		(only (R3.1.3 fwd rangeO) rgLastL)
		(only (R3.1.3 fwd rangeW) rgApp rgSetL))
	(export F rgdA rgdC0 rgdCT rgdS0 rgdS1 rgdL rgdR rgdH32 rgdH64 rgdHE64 rgdK1 rgdLeaves rgdRev rgdDisj rgdE5 rgdRt rgdR4 rgdRtHyp rgdRtBN rgdRoot rgdA8 rgdAR4 rgdAHyp rgdActC rgdAct)
	(begin
		(define F (unit "R3.1.3/fwd/rangeD"))
		(import-unit F R3.1.3/fwd/rangeA:F)
		# `br`: to the innermost label or frame (`br 0`), or further out
		(theorem F rgo_iBr
			((G wff) (M B D N class) (w s set) (Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K I R class)
				(hA #"G -> rgo_actC M B D N w Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K")
				(hc #"G -> C = ws_cons (ws_inst ws_tBr I) R"))
			#"G -> fer_c (fe_tmpl M C) (ir_pair Sp (ir_pair Fp (ir_pair Cp (ir_pair U (ir_l1 w))))) w s -> rg_all word_V (fe_prog M) N B s"
			'(casesda
				(rgo_iBr0 (anwl hA)
					(mEqTrd (anwl hc) (sylc ws_prEq (sylc ws_prEq (La1i mEqId) anr) (La1i mEqId))))
				(rgo_iBrUp (anwl hA) (anwl hc) anr)))
		# Case context `(G /\ (c = ws_cons (ws_inst o i) r /\ tags)) /\ o = T`, cases in the order of `fg_ctShape`
		(define rgdA '(Lsyl hA anll))
		(define rgdC0 '(Lsyl anl (Lsyl anr anl)))
		(define rgdCT (list 'mEqTrd rgdC0 '(sylc ws_prEq (sylc ws_prEq anr (La1i mEqId)) (La1i mEqId))))
		(define rgdS0 '(La1i (ws_natSet pZeroNat)))
		(define rgdS1 '(La1i (ws_natSet (pSuccNat pZeroNat))))
		(define rgdL '(Lsyl orl anr))
		(define rgdR '(Lsyl orr anr))
		(define (rgdH32 x)
			(list 'Lsyl 'orl (list 'Lsyl 'orl (list 'iand (list 'iand x '(La1i mEqId)) '(La1i mEqId)))))
		(define (rgdH64 x)
			(list 'Lsyl 'orl (list 'Lsyl 'orr (list 'iand (list 'iand x '(La1i mEqId)) '(La1i mEqId)))))
		(define rgdHE64 '(Lsyl orr (iand (iand anr (La1i mEqId)) (La1i mEqId))))
		(define (rgdK1 side) (list 'Lsyl side '(iand anr (La1i mEqId))))
		(define rgdLeaves
			(list (list 'rgo_iC32 rgdA rgdCT) (list 'rgo_iC64 rgdA rgdCT)
				(list 'rgo_iAdd rgdA rgdC0 rgdL (rgdH32 '(Lsyl orl (Lsyl orl anr))) rgdS0)
				(list 'rgo_iAdd rgdA rgdC0 rgdR (rgdH64 '(Lsyl orl anr)) rgdS1)
				(list 'rgo_iSub rgdA rgdC0 rgdL (rgdH32 '(Lsyl orl (Lsyl orr anr))) rgdS0)
				(list 'rgo_iSub rgdA rgdC0 rgdR (rgdH64 '(Lsyl orr anr)) rgdS1)
				(list 'rgo_iEq rgdA rgdC0 rgdL (rgdH32 '(Lsyl orr anr)) rgdS0)
				(list 'rgo_iEq rgdA rgdC0 rgdR rgdHE64 rgdS1)
				(list 'rgo_iEqz rgdA rgdC0 rgdL (rgdK1 'orl) rgdS0)
				(list 'rgo_iEqz rgdA rgdC0 rgdR (rgdK1 'orr) rgdS1) (list 'rgo_iGet rgdA rgdCT)
				(list 'rgo_iSet rgdA rgdCT) (list 'rgo_iBlock rgdA rgdC0 (rgdK1 'orl) rgdS0)
				(list 'rgo_iBlock rgdA rgdC0 (rgdK1 'orr) rgdS1) (list 'rgo_iBr rgdA rgdCT)
				(list 'rgo_iBrIf rgdA rgdCT) (list 'rgo_iCall rgdA rgdCT) (list 'rgo_iRet rgdA rgdCT)
				(list 'rgo_iLoad rgdA rgdCT) (list 'rgo_iStore rgdA rgdCT) (list 'rgo_iSize rgdA rgdCT)))
		(define (rgdRev l) (if (mm1-null? l) l (sem-app (rgdRev (cdr l)) (list (car l)))))
		(define (rgdDisj l)
			(if (mm1-null? (cdr l)) (list 'exp (car l)) (list 'eord (rgdDisj (cdr l)) (list 'exp (car l)))))
		# A running activation: one case per first instruction
		(theorem F rgo_act
			((bound c set) (G (wff c)) (M B D N class) (w s set)
				(Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt A P K class)
				(hA #"G -> rgo_actC M B D N w Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt c A P K"))
			#"G -> fer_c (fe_tmpl M c) (ir_pair Sp (ir_pair Fp (ir_pair Cp (ir_pair U (ir_l1 w))))) w s -> rg_all word_V (fe_prog M) N B s"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> fg_ct (ws_funcs M) (fg_lt Fn) (ws_results Fn) D Gl c A Z P")
								(lambda (%v1) (mm1-have 'ct %v1 (list 'Lsyl (irt-pj 14 10) 'hA))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(refine (list 'Lmpd '(Lsyl fg_ctShape ct) (list 'eord '(exp (rgo_iEnd (anwl hA) anr)) (list '!! 'sem_eexd 'o1 (list '!! 'sem_eexd 'i1 (list '!! 'sem_eexd 'r1 (list 'exp (list 'Lmpd '(Lsyl anr anr) (rgdDisj (rgdRev rgdLeaves))))))))))
								mm1-refine-value))))))
		# The root: `invoke` calls function 0 from an empty used region; its `end` exits
		(theorem F rgo_rootCall
			((G wff) (M B D N class) (w s set) (Sp Fp Cp U C K class) (hy #"G -> fg_hyp M B D")
				(hB #"G -> paLT B N") (hr #"G -> fe_regs Sp Fp Cp U")
				(hw #"G -> fe_world word_V (fe_prog M) B w") (hU #"G -> U = mz") (hCp #"G -> Cp = mz")
				(hsp #"G -> Sp = ws_len K") (hsg #"G -> fg_seg w (ws_params (fe_fn M mz)) K mz")
				(hc #"G -> C = fe_cInvoke"))
			#"G -> fer_c (fe_tmpl M C) (ir_pair Sp (ir_pair Fp (ir_pair Cp (ir_pair U (ir_l1 w))))) w s -> rg_all word_V (fe_prog M) N B s"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind (mm1-formula #"G -> pNat B")
								(lambda (%v2) (mm1-have 'nB %v2 (list 'Lsyl 'fgl_nRoomB (list 'Lsyl (irt-pj 5 4) 'hy)))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> fg_fnOf M (fe_fn M mz)") (lambda (%v3) (mm1-have 'f0 %v3 (list 'Lsyl 'fg_validF0 (list 'Lsyl (irt-pj 5 1) 'hy))))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ~ fe_fn M mz = mz /\ ws_sig (ws_params (fe_fn M mz)) /\ ws_sig (ws_results (fe_fn M mz)) /\ ws_tys (ws_locals (fe_fn M mz)) /\ pNat (ws_peak (fe_fn M mz))") (lambda (%v4) (mm1-have 'vf %v4 (list 'sylc 'fg_validFn (list 'Lsyl (irt-pj 5 1) 'hy) 'f0)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (ws_peak (fe_fn M mz))") (lambda (%v5) (mm1-have 'npk %v5 (list 'Lsyl (irt-pj 5 5) 'vf)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (ws_len (ws_params (fe_fn M mz)))") (lambda (%v6) (mm1-have 'nNp %v6 '(La1i fgl_nLenNat)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (ws_len (ws_locals (fe_fn M mz)))") (lambda (%v7) (mm1-have 'nNl %v7 '(La1i fgl_nLenNat)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (pAdd (ws_len (ws_params (fe_fn M mz))) (ws_len (ws_locals (fe_fn M mz))))") (lambda (%v8) (mm1-have 'nPL %v8 '(sylc pAddNat nNp nNl)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (pAdd (pAdd (ws_len (ws_params (fe_fn M mz))) (ws_len (ws_locals (fe_fn M mz)))) (ws_peak (fe_fn M mz)))") (lambda (%v9) (mm1-have 'nX %v9 '(sylc pAddNat nPL npk)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le (pAdd (pAdd (ws_len (ws_params (fe_fn M mz))) (ws_len (ws_locals (fe_fn M mz)))) (ws_peak (fe_fn M mz))) (ws_cost (fe_fn M mz))") (lambda (%v10) (mm1-have 'lX %v10 '(fgl_leAdd nX (La1i fgl_nTwoNat))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le (pAdd (ws_len (ws_params (fe_fn M mz))) (ws_len (ws_locals (fe_fn M mz)))) (ws_cost (fe_fn M mz))") (lambda (%v11) (mm1-have 'lPL %v11 '(fgl_leTr nPL nX (fgl_leAdd nPL npk) lX)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (ws_cost (fe_fn M mz))") (lambda (%v12) (mm1-have 'nCo %v12 '(La1i fgl_nCostNat)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_len K = ws_len (ws_params (fe_fn M mz))") (lambda (%v13) (mm1-have 'kP %v13 '(Lsyl fg_stkLen (Lsyl anl hsg))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pAdd Sp (ws_len (ws_locals (fe_fn M mz))) = pAdd (ws_len (ws_params (fe_fn M mz))) (ws_len (ws_locals (fe_fn M mz)))") (lambda (%v14) (mm1-have 'e1 %v14 '(Lsyl fgc_addL (mEqTrd hsp kP))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pAdd U (ws_cost (fe_fn M mz)) = ws_cost (fe_fn M mz)") (lambda (%v15) (mm1-have 'e2 %v15 '(mEqTrd (Lsyl fgc_addL hU) (mEqTrd (Daddcom (La1i pZeroNat) nCo) (Lsyl pAdd0 nCo)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le (pAdd Sp (ws_len (ws_locals (fe_fn M mz)))) (pAdd U (ws_cost (fe_fn M mz)))") (lambda (%v16) (mm1-have 'a3 %v16 '(mpbird (sylc ws_leCong e1 e2) lPL)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le U B") (lambda (%v17) (mm1-have 'uB %v17 '(mpbird (sylc ws_leCong hU (La1i mEqId)) (fgc_le0 nB))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> paLT Cp N") (lambda (%v18) (mm1-have 'cN %v18 '(mpbird (Lsyl fgc_ltCongL hCp) (fgl_nLeLt (La1i pZeroNat) nB (fgc_le0 nB) hB))))) mm1-refine-value) (lambda (%_) (tac-bind (with-dummies (aux1 aux2) '(rgo_callT hy hB hr hw cN hc (La1i fg_subInvoke) (iand f0 (La1i mEqId)) uB a3)) mm1-refine-value))))))))))))))))))))))))))))))))))))))
		(theorem F rgo_rootEnd
			((G wff) (M B N class) (w s set) (Sp Fp Cp U C class) (hr #"G -> fe_regs Sp Fp Cp U")
				(hCp #"G -> Cp = mz") (hc #"G -> C = mz"))
			#"G -> fer_c (fe_tmpl M C) (ir_pair Sp (ir_pair Fp (ir_pair Cp (ir_pair U (ir_l1 w))))) w s -> rg_all word_V (fe_prog M) N B s"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind (mm1-formula #"G -> fe_tmpl M C = fe_tEnd")
								(lambda (%v19) (mm1-have 'te %v19 '(mEqTrd (Lsyl fgr_tmplEq hc) (La1i fg_tmplEnd)))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind (refine (rgoFin 'rgt_endR 'hr '(mEqTrd hCp (opsSym (La1i fe_czMz)))))
								mm1-refine-value))))))
		# Every configuration the frontend simulation relates to a WASM state is `rgo_blk`
		(define rgdE5 (list 'La1i (car (rgSetL 5))))
		# Root context `((X /\ R4) /\ root) /\ case` with `X = (hyp /\ B < N) /\ (D + 1) B < N`
		(define (rgdRt i) (list 'Lsyl (irt-pj 8 i) '(Lsyl anr anl)))
		(define (rgdR4 i) (list 'Lsyl (irt-pj 4 i) '(Lsyl anlr anl)))
		(define rgdRtHyp '(Lsyl anll (Lsyl anll anl)))
		(define rgdRtBN '(Lsyl anlr (Lsyl anll anl)))
		(define rgdRoot
			(list 'rgo_blkOf
				(list 'Lsyl 'anr
					(list 'sylc 'fg_blkSub '(Lsyl anll anll)
						(list 'Lmpd (list 'Lsyl (irt-pj 8 7) 'anr)
							(list 'eord '(exp (mpbird (Lsyl ir_elCong (Lsyl anl anr)) (La1i fg_subInvoke)))
								'(exp (mpbird (Lsyl ir_elCong (Lsyl anl anr)) (La1i fg_subEnd)))))))
				(list 'Lsyl (irt-pj 4 2) 'anlr) '(La1i ir_setIsSet) rgdE5 (rgLastL 5)
				(list 'Lmpd (list 'Lsyl (irt-pj 8 7) 'anr)
					(list 'eord
						(list 'exp
							(list 'rgo_rootCall rgdRtHyp rgdRtBN (rgdR4 4) (list 'Lsyl 'anl (rgdR4 3)) (rgdRt 4) (rgdRt 6)
								(rgdRt 8) '(Lsyl anr anr) '(Lsyl anl anr)))
						(list 'exp (list 'rgo_rootEnd (rgdR4 4) (rgdRt 6) '(Lsyl anl anr)))))))
		# Activation context `((X /\ R4) /\ ~ fs = mz) /\ A8`
		(define (rgdA8 i) (list 'Lsyl (irt-pj 8 i) 'anr))
		(define (rgdAR4 i) (list 'Lsyl (irt-pj 4 i) 'anllr))
		(define rgdAHyp '(Lsyl anll an3l))
		(define rgdActC
			(irt-iands rgdAHyp '(Lsyl anlr an3l) '(Lsyl anr an3l) (rgdAR4 4) (list 'Lsyl 'anl (rgdAR4 3)) 'anlr (rgdA8 1)
				(rgdA8 2) (rgdA8 3) (rgdA8 4) (rgdA8 5) (rgdA8 6) (rgdA8 7) (rgdA8 8)))
		(define rgdAct
			(list 'rgo_blkOf (list 'Lsyl 'anr (list 'sylc 'fg_blkSub rgdAHyp (rgdA8 8))) (rgdAR4 2)
				'(La1i ir_setIsSet) rgdE5 (rgLastL 5) (list 'rgo_act rgdActC)))
		(theorem F rgo_rel ((M B D N S class) (a set))
			#"fg_hyp M B D -> paLT B N -> paLT (pMul (ms D) B) N -> fg_rel M B D S a -> rgo_blk word_V (fe_prog M) N B a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20) (list 'exp (list 'exp (list 'fgc_relE rgdRoot rgdAct)))))
		# The obligation of the windows invariant, for `N` above the operand and control rows
		(theorem F rgo_obl ((M B D Args N class) (c0 w set))
			#"paLT B N -> paLT (pMul (ms D) B) N -> rgg_obl word_V (fe_prog M) N B (fgo_inv M B D Args c0 w) (fgo_ctx M B D Args c0 w)"
			(begin (define HYP (list 'Lsyl (irt-pj 4 1) 'anr)) (define BN '(Lsyl anl an3l))
				(define DBN '(Lsyl anr an3l)) (define WIN '(Lmpd anr anlr))
				(define (cx x) (list 'Lsyl x 'anll))
				(define IN
					(list 'Lmpd '(Lsyl anr anr)
						(list 'eord
							(list 'eord (list 'eord (list 'exp (rgApp 'rgo_rel (cx HYP) (cx BN) (cx DBN) 'anr)) (list 'exp (rgApp 'rgo_zf (list 'Lsyl 'fg_blkZf (cx HYP)) (cx BN) 'anr (cx WIN)))) (list 'exp (rgApp 'rgo_cp (list 'Lsyl 'fg_blkCp (cx HYP)) (cx BN) 'anr (cx WIN))))
							(list 'exp (rgApp 'rgo_ar (cx HYP) (cx DBN) 'anr (cx WIN))))))
				(list 'exp
					(list '!! 'iald 'a
						(list 'exp
							(list 'exp (list 'exp (list 'Lmpd (list 'Lmpd 'anr '(mpbid (La1i fgo_invAt) anllr)) (list 'eord (list 'exp (rgApp 'rgo_entry (list 'Lsyl HYP 'anl) 'anr (list 'Lsyl 'anl (list 'Lsyl (irt-pj 4 4) '(Lsyl anr anl))))) (list '!! 'sem_eexd 's1 (list 'exp IN)))))))))))
		# The range (B1.C `r34b_range`): the source run of an accepted invocation applies only indices below `2^K`
		(theorem F pub r34b_range ((M Args B K class) (c0 w set))
			#"r34b_input M Args B K -> r34b_cap M B K -> p4c_init (r34_blocks M) (r34_data M Args B K) c0 w -> fe_world word_V (fe_prog M) B w -> fe_mentry M Args c0 w -> p4t_range (r34_blocks M) (r34_data M Args B K) c0"
			'(exp @ exp @ exp @ exp @ Lmpd (sylc rgo_obl (Lsyl anl an3lr) (Lsyl anr an3lr)) @ Lmpd anr @ Lmpd
				anlr @ Lmpd anllr @ Lmpd an3lr @ Lsyl r34b_rangeOf an4l))))
