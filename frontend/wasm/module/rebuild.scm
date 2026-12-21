# Transpiled once from R3.1.3/fg/rebuild.mm1 at 53d8059; this is the source
(define-library (frontend wasm module rebuild)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend wasm module defs) F) frontend/wasm/module/defs:)
		(prefix (only (frontend wasm module lay) F) frontend/wasm/module/lay:)
		(only (model wasm core cong) ws-cc ws-cw)
		(only (model yair irTyping) irt-iands irt-iexs irt-pj))
	(export F)
	(begin
		(define F (unit "frontend/wasm/module/rebuild"))
		(import-unit F frontend/wasm/module/defs:F)
		(import-unit F frontend/wasm/module/lay:F)
		# Congruences of the configuration and the activation in their class arguments
		(theorem F fgb_cfgC ((C C2 Sp Fp Cp U class) (w set))
			#"C = C2 -> fe_cfg C Sp Fp Cp U w = fe_cfg C2 Sp Fp Cp U w"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (ws-cc '(fe_cfg C Sp Fp Cp U w) 'C))))
		(theorem F fgb_cfgSp ((C Sp Sp2 Fp Cp U class) (w set))
			#"Sp = Sp2 -> fe_cfg C Sp Fp Cp U w = fe_cfg C Sp2 Fp Cp U w"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (ws-cc '(fe_cfg C Sp Fp Cp U w) 'Sp))))
		(theorem F fgb_regsCong ((A A2 B C D class)) #"A = A2 -> (fe_regs A B C D <-> fe_regs A2 B C D)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (ws-cw '(fe_regs A B C D) 'A))))
		(theorem F fgb_actC ((M B D C C2 K V Ls Fs U Sp Fp Cp class) (w set))
			#"C = C2 -> (fg_act M B D w C K V Ls Fs U Sp Fp Cp <-> fg_act M B D w C2 K V Ls Fs U Sp Fp Cp)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15) (ws-cw '(fg_act M B D w C K V Ls Fs U Sp Fp Cp) 'C))))
		(theorem F fgb_actK ((M B D C K K2 V Ls Fs U Sp Fp Cp class) (w set))
			#"K = K2 -> (fg_act M B D w C K V Ls Fs U Sp Fp Cp <-> fg_act M B D w C K2 V Ls Fs U Sp Fp Cp)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16) (ws-cw '(fg_act M B D w C K V Ls Fs U Sp Fp Cp) 'K))))
		(theorem F fgb_actSp ((M B D C K V Ls Fs U Sp Sp2 Fp Cp class) (w set))
			#"Sp = Sp2 -> (fg_act M B D w C K V Ls Fs U Sp Fp Cp <-> fg_act M B D w C K V Ls Fs U Sp2 Fp Cp)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (ws-cw '(fg_act M B D w C K V Ls Fs U Sp Fp Cp) 'Sp))))
		(theorem F fgb_ctA ((F L R D G C A A2 Z P class))
			#"A = A2 -> (fg_ct F L R D G C A Z P <-> fg_ct F L R D G C A2 Z P)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (ws-cw '(fg_ct F L R D G C A Z P) 'A))))
		(theorem F fgb_segA ((A A2 K Bs class) (w set)) #"A = A2 -> (fg_seg w A K Bs <-> fg_seg w A2 K Bs)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (ws-cw '(fg_seg w A K Bs) 'A))))
		# Introductions with set witnesses
		(theorem F fgb_relI0 ((bound c k v ls fs u m sp fp cp w set) (M B D S d class))
			#"S = ws_run c k v ls fs u m -> d = fe_cfg c sp fp cp u w -> fe_world word_V (fe_prog M) B w /\ fg_hr M m w -> fe_regs sp fp cp u -> fg_act M B D w c k v ls fs u sp fp cp -> fg_rel M B D S d"
			`(exp @ exp @ exp @ exp ,(irt-iexs 11 '(iand anl (Lsyl orr anr)))))
		(theorem F fgb_actI0 ((bound fn cb g z bt a p set) (M B D C K V Ls Fs U Sp Fp Cp class) (w set))
			#"~ Fs = mz -> fg_fctx M B D w Fs fn Fp cb U -> fg_locs w (fg_lt fn) V Fp -> fg_lctx M D fn (fg_tb fn Fp) (pAdd cb D) w cb (pAdd Fp (ws_len (fg_lt fn))) Ls g z Cp bt -> fg_ct (ws_funcs M) (fg_lt fn) (ws_results fn) D g C a z p -> ws_le (pAdd bt p) (fg_tb fn Fp) -> fg_seg w a K bt -> Sp = pAdd bt (ws_len K) -> C e. fe_sub M -> fg_act M B D w C K V Ls Fs U Sp Fp Cp"
			`(exp @ exp @ exp @ exp @ exp @ exp @ exp @ exp @ iand ,(irt-pj 9 1)
				,(irt-iexs 7
					(mm1-apply-variadic irt-iands (map (lambda (i) (irt-pj 9 i)) '(2 3 4 5 6 7 8 9))))))
		# Introductions with class witnesses (code, operands, stack top; operand types). The configuration `d` is named
		# apart: a world `w` occurring in `d` could not witness the relation's own world
		(theorem F fg_relI ((bound v ls fs u m fp cp w set) (M B D S d C K Sp class))
			#"ws_isSet C -> ws_isSet K -> ws_isSet Sp -> S = ws_run C K v ls fs u m -> d = fe_cfg C Sp fp cp u w -> fe_world word_V (fe_prog M) B w /\ fg_hr M m w -> fe_regs Sp fp cp u -> fg_act M B D w C K v ls fs u Sp fp cp -> fg_rel M B D S d"
			`(exp @ exp @ exp @ exp @ exp @ exp @ exp @ Lmpd ,(irt-pj 8 1) @ !! sem_eexd aux1 @ exp @ Lmpd
				(Lsyl ,(irt-pj 8 2) anl) @ !! sem_eexd aux2 @ exp @ Lmpd (Lsyl ,(irt-pj 8 3) anll) @ !! sem_eexd aux3 @
				exp @ Lmpd
				(mpbid (Lsyl fgb_actSp (Lsyl Teqcom anr)) @ mpbid (Lsyl fgb_actK (Lsyl Teqcom anlr)) @
					mpbid (Lsyl fgb_actC (Lsyl Teqcom anllr)) (Lsyl ,(irt-pj 8 8) an3l)) @ Lmpd
				(mpbid (Lsyl fgb_regsCong (Lsyl Teqcom anr)) (Lsyl ,(irt-pj 8 7) an3l)) @ Lmpd
				(Lsyl ,(irt-pj 8 6) an3l) @ Lmpd
				(mEqTrd (Lsyl ,(irt-pj 8 5) an3l) @ mEqTrd (Lsyl fgb_cfgC (Lsyl Teqcom anllr))
					(Lsyl fgb_cfgSp (Lsyl Teqcom anr))) @ Lsyl fgb_relI0 @ mEqTrd
				(Lsyl ,(irt-pj 8 4) an3l) @ ws_runEqd (Lsyl Teqcom anllr) (Lsyl Teqcom anlr) (La1i mEqId)
				(La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId)))
		(theorem F fg_actI ((bound fn cb g z bt p set) (M B D C K V Ls Fs U Sp Fp Cp A class) (w set))
			#"~ Fs = mz -> fg_fctx M B D w Fs fn Fp cb U -> fg_locs w (fg_lt fn) V Fp -> fg_lctx M D fn (fg_tb fn Fp) (pAdd cb D) w cb (pAdd Fp (ws_len (fg_lt fn))) Ls g z Cp bt -> fg_ct (ws_funcs M) (fg_lt fn) (ws_results fn) D g C A z p -> ws_le (pAdd bt p) (fg_tb fn Fp) -> fg_seg w A K bt -> Sp = pAdd bt (ws_len K) -> C e. fe_sub M -> ws_isSet A -> fg_act M B D w C K V Ls Fs U Sp Fp Cp"
			`(exp @ exp @ exp @ exp @ exp @ exp @ exp @ exp @ exp @ Lmpd ,(irt-pj 10 10) @ !! sem_eexd aux1 @ exp
				@ Lmpd (Lsyl ,(irt-pj 10 9) anl) @ Lmpd (Lsyl ,(irt-pj 10 8) anl) @ Lmpd
				(mpbid (Lsyl fgb_segA (Lsyl Teqcom anr)) (Lsyl ,(irt-pj 10 7) anl)) @ Lmpd
				(Lsyl ,(irt-pj 10 6) anl) @ Lmpd
				(mpbid (Lsyl fgb_ctA (Lsyl Teqcom anr)) (Lsyl ,(irt-pj 10 5) anl)) @ Lmpd
				(Lsyl ,(irt-pj 10 4) anl) @ Lmpd (Lsyl ,(irt-pj 10 3) anl) @ Lmpd
				(Lsyl ,(irt-pj 10 2) anl) @ Lsyl fgb_actI0 (Lsyl ,(irt-pj 10 1) anl)))
		# A write of the new top operand above the operands `K` keeps frames, locals and labels, and pushes the value
		(theorem F fgb_ltR ((A B C class)) #"B = C -> (paLT A B <-> paLT A C)"
			(mm1-proof (mm1-with-dummies (aux1) (ws-cw '(paLT A B) 'B))))
		(theorem F fgb_noCtl ((X wff)) #"fg_ctl fe_hOS -> X"
			'(Lsyl (ax_mp mEqId (Lcom12 absurd)) fgl_nCtlNe))
		(theorem F fgb_pushW
			((G wff) (M B D Fs Fn Fp Cpb U V Ls Gl Z Cp Bt A K T Y class) (w e set) (hB #"G -> pNat B")
				(hres #"G -> ws_tys (ws_results Fn)") (hfc #"G -> fg_fctx M B D w Fs Fn Fp Cpb U")
				(hlo #"G -> fg_locs w (fg_lt Fn) V Fp")
				(hlc
					#"G -> fg_lctx M D Fn (fg_tb Fn Fp) (pAdd Cpb D) w Cpb (pAdd Fp (ws_len (fg_lt Fn))) Ls Gl Z Cp Bt")
				(hsg #"G -> fg_seg w A K Bt") (hvt #"G -> fg_vt T Y")
				(hup #"G -> fe_up w fe_hOS (pAdd Bt (ws_len K)) (fg_word T Y) e"))
			#"G -> fg_fctx M B D e Fs Fn Fp Cpb U /\ fg_locs e (fg_lt Fn) V Fp /\ fg_lctx M D Fn (fg_tb Fn Fp) (pAdd Cpb D) e Cpb (pAdd Fp (ws_len (fg_lt Fn))) Ls Gl Z Cp Bt /\ fg_seg e (seq_cons T A) (seq_cons Y K) Bt /\ pNat Bt"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind (mm1-formula #"G -> pNat Fp /\ pNat Cpb /\ pNat U /\ ws_le U B")
								(lambda (%v10) (mm1-have 'nfn %v10 '(sylc fg_fctxNum hfc hB))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> pNat Fp") (lambda (%v11) (mm1-have 'nfp %v11 '(Lsyl an3l nfn)))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat Cpb") (lambda (%v12) (mm1-have 'ncb %v12 '(Lsyl anllr nfn)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (ws_len (fg_lt Fn))") (lambda (%v13) (mm1-have 'nL %v13 '(Lsyl fgl_isSeqLen (Lsyl fg_tysIsSeq (Lsyl fg_stkTys (Lsyl anl (Lsyl fg_locsLen hlo)))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (pAdd Fp (ws_len (fg_lt Fn)))") (lambda (%v14) (mm1-have 'nB0 %v14 '(sylc pAddNat nfp nL)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat Cp /\ pNat Bt /\ ws_le Cpb Cp /\ ws_le (pAdd Fp (ws_len (fg_lt Fn))) Bt /\ fg_isSeq Gl /\ ws_tys Z /\ pAdd Cp (ms mz) = pAdd Cpb (ws_len Gl) /\ (~ Ls = mz -> ws_le Cp (pAdd Cpb D))") (lambda (%v15) (mm1-have 'ln %v15 '(Lmpd hres (Lmpd nB0 (sylc fg_lctxNum hlc ncb)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat Cp") (lambda (%v16) (mm1-have 'ncp %v16 `(Lsyl ,(irt-pj 8 1) ln)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat Bt") (lambda (%v17) (mm1-have 'nbt %v17 `(Lsyl ,(irt-pj 8 2) ln)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le (pAdd Fp (ws_len (fg_lt Fn))) Bt") (lambda (%v18) (mm1-have 'lb0 %v18 `(Lsyl ,(irt-pj 8 4) ln)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (ws_len K)") (lambda (%v19) (mm1-have 'nK %v19 '(Lsyl fgl_stkLenNat (Lsyl anl (Lsyl fg_segLen hsg)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (pAdd Bt (ws_len K))") (lambda (%v20) (mm1-have 'nI %v20 '(sylc pAddNat nbt nK)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le Bt (pAdd Bt (ws_len K))") (lambda (%v21) (mm1-have 'lbI %v21 '(fgl_leAdd nbt nK)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le (pAdd Fp (ws_len (fg_lt Fn))) (pAdd Bt (ws_len K))") (lambda (%v22) (mm1-have 'l0I %v22 '(fgl_leTr nB0 nbt lb0 lbI)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le Fp (pAdd Bt (ws_len K))") (lambda (%v23) (mm1-have 'lfI %v23 '(fgl_leTr nfp nB0 (fgl_leAdd nfp nL) l0I)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (ws_len V)") (lambda (%v24) (mm1-have 'nV %v24 '(Lsyl fgl_stkLenNat (Lsyl anl (Lsyl fg_locsLen hlo)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le (pAdd Fp (ws_len V)) (pAdd Bt (ws_len K))") (lambda (%v25) (mm1-have 'lvI %v25 '(mpbird (sylc ws_leCong (sylc pAddEq (La1i mEqId) (Lsyl anr (Lsyl fg_locsLen hlo))) (La1i mEqId)) l0I)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fg_agr w e mz Fp mz Cpb") (lambda (%v26) (mm1-have 'af %v26 '(Lmpd (La1i fgb_noCtl) (Lmpd (a1d (Lsyl orr lfI)) (Lmpd ncb (Lmpd (La1i pZeroNat) (Lmpd nfp (Lmpd (La1i pZeroNat) (Lmpd nI (Lsyl fg_agrUp hup))))))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fg_agr w e Fp (pAdd Fp (ws_len V)) mz mz") (lambda (%v27) (mm1-have 'al %v27 '(Lmpd (La1i fgb_noCtl) (Lmpd (a1d (Lsyl orr lvI)) (Lmpd (La1i pZeroNat) (Lmpd (La1i pZeroNat) (Lmpd (sylc pAddNat nfp nV) (Lmpd nfp (Lmpd nI (Lsyl fg_agrUp hup))))))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fg_agr w e (pAdd Fp (ws_len (fg_lt Fn))) Bt Cpb Cp") (lambda (%v28) (mm1-have 'ac %v28 '(Lmpd (La1i fgb_noCtl) (Lmpd (a1d (Lsyl orr lbI)) (Lmpd ncp (Lmpd ncb (Lmpd nbt (Lmpd nB0 (Lmpd nI (Lsyl fg_agrUp hup))))))))))) mm1-refine-value) (lambda (%_) (tac-bind (mm1-refine '(iand (iand (iand (iand (sylc fg_fctxAgr hfc af) (Lmpd al (Lmpd nfp (Lsyl fg_locsAgr hlo)))) (Lmpd nB0 (Lmpd ncb (sylc fg_lctxAgr hlc ac)))) (Lmpd hup (Lmpd nbt (sylc fg_segPush hsg hvt)))) nbt)) mm1-refine-value))))))))))))))))))))))))))))))))))))))))))
		# Push one typed value `Y` of type `T` above the operands `K` (types `A`) and continue with code `R`, typed for the
		# new operands with peak `q` at most the old peak `P`: the successor state `S` runs at configuration `d`
		(theorem F fgb_push
			((bound v ls fs u m fp cp e fn cb g z bt q set) (G (wff v ls fs u m fp cp e fn cb g z bt q))
				(M B D S d R A K T Y P SP class) (w set) (hB #"G -> pNat B")
				(hres #"G -> ws_tys (ws_results fn)") (nfs #"G -> ~ fs = mz")
				(hfc #"G -> fg_fctx M B D w fs fn fp cb u") (hlo #"G -> fg_locs w (fg_lt fn) v fp")
				(hlc
					#"G -> fg_lctx M D fn (fg_tb fn fp) (pAdd cb D) w cb (pAdd fp (ws_len (fg_lt fn))) ls g z cp bt")
				(hsg #"G -> fg_seg w A K bt") (hvt #"G -> fg_vt T Y")
				(hup #"G -> fe_up w fe_hOS (pAdd bt (ws_len K)) (fg_word T Y) e")
				(hwe #"G -> fe_world word_V (fe_prog M) B e /\ fg_hr M m e")
				(hder #"G -> fg_der (ws_funcs M) (fg_lt fn) (ws_results fn) D (ws_jdg g R (seq_cons T A) z q)")
				(hq #"G -> ws_le q P") (hnP #"G -> pNat P") (hp #"G -> ws_le (pAdd bt P) (fg_tb fn fp)")
				(hR #"G -> R e. fe_sub M") (hS #"G -> S = ws_run R (seq_cons Y K) v ls fs u m")
				(hd #"G -> d = fe_cfg R SP fp cp u e") (hsp #"G -> SP = pAdd bt (ws_len (seq_cons Y K))")
				(hrg #"G -> fe_regs SP fp cp u"))
			#"G -> fg_rel M B D S d"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> fg_fctx M B D e fs fn fp cb u /\ fg_locs e (fg_lt fn) v fp /\ fg_lctx M D fn (fg_tb fn fp) (pAdd cb D) e cb (pAdd fp (ws_len (fg_lt fn))) ls g z cp bt /\ fg_seg e (seq_cons T A) (seq_cons Y K) bt /\ pNat bt")
								(lambda (%v29) (mm1-have 'pw %v29 '(fgb_pushW hB hres hfc hlo hlc hsg hvt hup))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> fg_seg e (seq_cons T A) (seq_cons Y K) bt") (lambda (%v30) (mm1-have 'sg2 %v30 `(Lsyl ,(irt-pj 5 4) pw)))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fg_stk (seq_cons T A) (seq_cons Y K)") (lambda (%v31) (mm1-have 'st2 %v31 '(Lsyl anl (Lsyl fg_segLen sg2))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat bt") (lambda (%v32) (mm1-have 'nbt %v32 '(Lsyl anr pw)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat q") (lambda (%v33) (mm1-have 'nq %v33 `(Lsyl ,(irt-pj 4 3) (Lsyl fg_derPeak hder))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le (pAdd bt q) (pAdd bt P)") (lambda (%v34) (mm1-have 'lq %v34 '(mpbid (Lsyl fgb_ltR (sylc pAddS nbt hnP)) (fgl_ltAdd nbt nq hq))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le (pAdd bt q) (fg_tb fn fp)") (lambda (%v35) (mm1-have 'hle %v35 '(fgl_leTr (sylc pAddNat nbt nq) (sylc pAddNat nbt hnP) lq hp)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fg_act M B D e R (seq_cons Y K) v ls fs u SP fp cp") (lambda (%v36) (mm1-have 'act %v36 `(Lmpd (Lsyl fg_tysSet (Lsyl fg_stkTys st2)) (Lmpd hR (Lmpd hsp (Lmpd sg2 (Lmpd hle (Lmpd (Lsyl fg_ctDer hder) (Lmpd (Lsyl ,(irt-pj 5 3) pw) (Lmpd (Lsyl ,(irt-pj 5 2) pw) (Lmpd (Lsyl ,(irt-pj 5 1) pw) (Lsyl fg_actI nfs))))))))))))) mm1-refine-value) (lambda (%_) (tac-bind (refine `(Lmpd act (Lmpd hrg (Lmpd hwe (Lmpd hd (Lmpd hS (Lmpd (Lsyl ws_natSet (Lsyl anl (Lsyl ,(irt-pj 4 1) hrg))) (Lmpd (Lsyl fg_stkSet st2) (Lsyl fg_relI (Lsyl fgt_tySet hR)))))))))) mm1-refine-value))))))))))))))))))))
		# `fg_relI` with the locals a class `V` (a set)
		(theorem F fgb_actV ((M B D C K V V2 Ls Fs U Sp Fp Cp class) (w set))
			#"V = V2 -> (fg_act M B D w C K V Ls Fs U Sp Fp Cp <-> fg_act M B D w C K V2 Ls Fs U Sp Fp Cp)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16) (ws-cw '(fg_act M B D w C K V Ls Fs U Sp Fp Cp) 'V))))
		(theorem F fg_relIV ((bound ls fs u m fp cp w set) (M B D S d C K Sp V class))
			#"ws_isSet C -> ws_isSet K -> ws_isSet Sp -> ws_isSet V -> S = ws_run C K V ls fs u m -> d = fe_cfg C Sp fp cp u w -> fe_world word_V (fe_prog M) B w /\ fg_hr M m w -> fe_regs Sp fp cp u -> fg_act M B D w C K V ls fs u Sp fp cp -> fg_rel M B D S d"
			`(exp @ exp @ exp @ exp @ exp @ exp @ exp @ exp @ Lmpd ,(irt-pj 9 1) @ !! sem_eexd aux1 @ exp @ Lmpd
				(Lsyl ,(irt-pj 9 2) anl) @ !! sem_eexd aux2 @ exp @ Lmpd (Lsyl ,(irt-pj 9 3) anll) @ !! sem_eexd aux4 @
				exp @ Lmpd (Lsyl ,(irt-pj 9 4) an3l) @ !! sem_eexd aux3 @ exp @ Lmpd
				(mpbid (Lsyl fgb_actV (Lsyl Teqcom anr)) @ mpbid (Lsyl fgb_actSp (Lsyl Teqcom anlr)) @
					mpbid (Lsyl fgb_actK (Lsyl Teqcom anllr)) @ mpbid (Lsyl fgb_actC (Lsyl Teqcom an3lr))
					(Lsyl ,(irt-pj 9 9) an4l)) @ Lmpd
				(mpbid (Lsyl fgb_regsCong (Lsyl Teqcom anlr)) (Lsyl ,(irt-pj 9 8) an4l)) @ Lmpd
				(Lsyl ,(irt-pj 9 7) an4l) @ Lmpd
				(mEqTrd (Lsyl ,(irt-pj 9 6) an4l) @ mEqTrd (Lsyl fgb_cfgC (Lsyl Teqcom an3lr))
					(Lsyl fgb_cfgSp (Lsyl Teqcom anlr))) @ Lsyl fgb_relI0 @ mEqTrd
				(Lsyl ,(irt-pj 9 5) an4l) @ ws_runEqd (Lsyl Teqcom an3lr) (Lsyl Teqcom anllr)
				(Lsyl Teqcom anr) (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId)))
		# Close a step: frames, locals `V`, labels and operands `K` (types `A`) laid out in the new world `e`, the code `R`
		# typed for `A` with peak `q` at most the old peak `P`: the state `S` runs at configuration `d`
		(theorem F fgb_close
			((bound ls fs u m fp cp e fn cb g z bt q set) (G (wff ls fs u m fp cp e fn cb g z bt q))
				(M B D S d R A K V P SP class) (nfs #"G -> ~ fs = mz")
				(hfc #"G -> fg_fctx M B D e fs fn fp cb u") (hlo #"G -> fg_locs e (fg_lt fn) V fp")
				(hlc
					#"G -> fg_lctx M D fn (fg_tb fn fp) (pAdd cb D) e cb (pAdd fp (ws_len (fg_lt fn))) ls g z cp bt")
				(hsg #"G -> fg_seg e A K bt") (nbt #"G -> pNat bt")
				(hwe #"G -> fe_world word_V (fe_prog M) B e /\ fg_hr M m e")
				(hder #"G -> fg_der (ws_funcs M) (fg_lt fn) (ws_results fn) D (ws_jdg g R A z q)")
				(hq #"G -> ws_le q P") (hnP #"G -> pNat P") (hp #"G -> ws_le (pAdd bt P) (fg_tb fn fp)")
				(hR #"G -> R e. fe_sub M") (hS #"G -> S = ws_run R K V ls fs u m") (hV #"G -> ws_isSet V")
				(hd #"G -> d = fe_cfg R SP fp cp u e") (hsp #"G -> SP = pAdd bt (ws_len K)")
				(hrg #"G -> fe_regs SP fp cp u"))
			#"G -> fg_rel M B D S d"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind (mm1-formula #"G -> fg_stk A K")
								(lambda (%v38) (mm1-have 'st %v38 '(Lsyl anl (Lsyl fg_segLen hsg)))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> pNat q") (lambda (%v39) (mm1-have 'nq %v39 `(Lsyl ,(irt-pj 4 3) (Lsyl fg_derPeak hder))))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le (pAdd bt q) (pAdd bt P)") (lambda (%v40) (mm1-have 'lq %v40 '(mpbid (Lsyl fgb_ltR (sylc pAddS nbt hnP)) (fgl_ltAdd nbt nq hq))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le (pAdd bt q) (fg_tb fn fp)") (lambda (%v41) (mm1-have 'hle %v41 '(fgl_leTr (sylc pAddNat nbt nq) (sylc pAddNat nbt hnP) lq hp)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fg_act M B D e R K V ls fs u SP fp cp") (lambda (%v42) (mm1-have 'act %v42 '(Lmpd (Lsyl fg_tysSet (Lsyl fg_stkTys st)) (Lmpd hR (Lmpd hsp (Lmpd hsg (Lmpd hle (Lmpd (Lsyl fg_ctDer hder) (Lmpd hlc (Lmpd hlo (Lmpd hfc (Lsyl fg_actI nfs))))))))))))) mm1-refine-value) (lambda (%_) (tac-bind (refine `(Lmpd act (Lmpd hrg (Lmpd hwe (Lmpd hd (Lmpd hS (Lmpd hV (Lmpd (Lsyl ws_natSet (Lsyl anl (Lsyl ,(irt-pj 4 1) hrg))) (Lmpd (Lsyl fg_stkSet st) (Lsyl fg_relIV (Lsyl fgt_tySet hR))))))))))) mm1-refine-value))))))))))))))
		# `fgb_close` with a stack top `SP` that may mention the activation's variables (it is a 64-bit word)
		(theorem F fgb_close2
			((bound ls fs u m fp cp e fn cb g z bt q set) (G (wff ls fs u m fp cp e fn cb g z bt q))
				(M B D S d R A K V P class) (SP (class ls fs u m fp cp e fn cb g z bt q))
				(nfs #"G -> ~ fs = mz") (hfc #"G -> fg_fctx M B D e fs fn fp cb u")
				(hlo #"G -> fg_locs e (fg_lt fn) V fp")
				(hlc
					#"G -> fg_lctx M D fn (fg_tb fn fp) (pAdd cb D) e cb (pAdd fp (ws_len (fg_lt fn))) ls g z cp bt")
				(hsg #"G -> fg_seg e A K bt") (nbt #"G -> pNat bt")
				(hwe #"G -> fe_world word_V (fe_prog M) B e /\ fg_hr M m e")
				(hder #"G -> fg_der (ws_funcs M) (fg_lt fn) (ws_results fn) D (ws_jdg g R A z q)")
				(hq #"G -> ws_le q P") (hnP #"G -> pNat P") (hp #"G -> ws_le (pAdd bt P) (fg_tb fn fp)")
				(hR #"G -> R e. fe_sub M") (hS #"G -> S = ws_run R K V ls fs u m") (hV #"G -> ws_isSet V")
				(hd #"G -> d = fe_cfg R SP fp cp u e") (hsp #"G -> SP = pAdd bt (ws_len K)")
				(hrg #"G -> fe_regs SP fp cp u"))
			#"G -> fg_rel M B D S d"
			`(Lmpd (Lsyl ws_natSet @ Lsyl anl @ Lsyl ,(irt-pj 4 1) hrg) @ !! sem_eexd aux1 @ exp @ fgb_close
				(anwl nfs) (anwl hfc) (anwl hlo) (anwl hlc) (anwl hsg) (anwl nbt) (anwl hwe) (anwl hder)
				(anwl hq) (anwl hnP) (anwl hp) (anwl hR) (anwl hS) (anwl hV)
				(mEqTrd (anwl hd) (Lsyl fgb_cfgSp (Lsyl Teqcom anr))) (mEqTrd anr (anwl hsp))
				(mpbid (Lsyl fgb_regsCong (Lsyl Teqcom anr)) (anwl hrg))))
		# `fgb_pushV` with a stack top `SP` that may mention the activation's variables
		(theorem F fgb_pushV2
			((bound ls fs u m fp cp e fn cb g z bt q set) (G (wff ls fs u m fp cp e fn cb g z bt q))
				(M B D S d R A K T Y P V class) (SP (class ls fs u m fp cp e fn cb g z bt q)) (w set)
				(hB #"G -> pNat B") (hres #"G -> ws_tys (ws_results fn)") (nfs #"G -> ~ fs = mz")
				(hfc #"G -> fg_fctx M B D w fs fn fp cb u") (hlo #"G -> fg_locs w (fg_lt fn) V fp")
				(hlc
					#"G -> fg_lctx M D fn (fg_tb fn fp) (pAdd cb D) w cb (pAdd fp (ws_len (fg_lt fn))) ls g z cp bt")
				(hsg #"G -> fg_seg w A K bt") (hvt #"G -> fg_vt T Y")
				(hup #"G -> fe_up w fe_hOS (pAdd bt (ws_len K)) (fg_word T Y) e")
				(hwe #"G -> fe_world word_V (fe_prog M) B e /\ fg_hr M m e")
				(hder #"G -> fg_der (ws_funcs M) (fg_lt fn) (ws_results fn) D (ws_jdg g R (seq_cons T A) z q)")
				(hq #"G -> ws_le q P") (hnP #"G -> pNat P") (hp #"G -> ws_le (pAdd bt P) (fg_tb fn fp)")
				(hR #"G -> R e. fe_sub M") (hS #"G -> S = ws_run R (seq_cons Y K) V ls fs u m")
				(hV #"G -> ws_isSet V") (hd #"G -> d = fe_cfg R SP fp cp u e")
				(hsp #"G -> SP = pAdd bt (ws_len (seq_cons Y K))") (hrg #"G -> fe_regs SP fp cp u"))
			#"G -> fg_rel M B D S d"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> fg_fctx M B D e fs fn fp cb u /\ fg_locs e (fg_lt fn) V fp /\ fg_lctx M D fn (fg_tb fn fp) (pAdd cb D) e cb (pAdd fp (ws_len (fg_lt fn))) ls g z cp bt /\ fg_seg e (seq_cons T A) (seq_cons Y K) bt /\ pNat bt")
								(lambda (%v43) (mm1-have 'pw %v43 '(fgb_pushW hB hres hfc hlo hlc hsg hvt hup))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(mm1-refine `(fgb_close2 nfs (Lsyl ,(irt-pj 5 1) pw) (Lsyl ,(irt-pj 5 2) pw) (Lsyl ,(irt-pj 5 3) pw) (Lsyl ,(irt-pj 5 4) pw) (Lsyl anr pw) hwe hder hq hnP hp hR hS hV hd hsp hrg))
								mm1-refine-value))))))
		# `fgb_push` with the locals a class `V`
		(theorem F fgb_pushV
			((bound ls fs u m fp cp e fn cb g z bt q set) (G (wff ls fs u m fp cp e fn cb g z bt q))
				(M B D S d R A K T Y P SP V class) (w set) (hB #"G -> pNat B")
				(hres #"G -> ws_tys (ws_results fn)") (nfs #"G -> ~ fs = mz")
				(hfc #"G -> fg_fctx M B D w fs fn fp cb u") (hlo #"G -> fg_locs w (fg_lt fn) V fp")
				(hlc
					#"G -> fg_lctx M D fn (fg_tb fn fp) (pAdd cb D) w cb (pAdd fp (ws_len (fg_lt fn))) ls g z cp bt")
				(hsg #"G -> fg_seg w A K bt") (hvt #"G -> fg_vt T Y")
				(hup #"G -> fe_up w fe_hOS (pAdd bt (ws_len K)) (fg_word T Y) e")
				(hwe #"G -> fe_world word_V (fe_prog M) B e /\ fg_hr M m e")
				(hder #"G -> fg_der (ws_funcs M) (fg_lt fn) (ws_results fn) D (ws_jdg g R (seq_cons T A) z q)")
				(hq #"G -> ws_le q P") (hnP #"G -> pNat P") (hp #"G -> ws_le (pAdd bt P) (fg_tb fn fp)")
				(hR #"G -> R e. fe_sub M") (hS #"G -> S = ws_run R (seq_cons Y K) V ls fs u m")
				(hV #"G -> ws_isSet V") (hd #"G -> d = fe_cfg R SP fp cp u e")
				(hsp #"G -> SP = pAdd bt (ws_len (seq_cons Y K))") (hrg #"G -> fe_regs SP fp cp u"))
			#"G -> fg_rel M B D S d"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> fg_fctx M B D e fs fn fp cb u /\ fg_locs e (fg_lt fn) V fp /\ fg_lctx M D fn (fg_tb fn fp) (pAdd cb D) e cb (pAdd fp (ws_len (fg_lt fn))) ls g z cp bt /\ fg_seg e (seq_cons T A) (seq_cons Y K) bt /\ pNat bt")
								(lambda (%v44) (mm1-have 'pw %v44 '(fgb_pushW hB hres hfc hlo hlc hsg hvt hup))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(mm1-refine `(fgb_close nfs (Lsyl ,(irt-pj 5 1) pw) (Lsyl ,(irt-pj 5 2) pw) (Lsyl ,(irt-pj 5 3) pw) (Lsyl ,(irt-pj 5 4) pw) (Lsyl anr pw) hwe hder hq hnP hp hR hS hV hd hsp hrg))
								mm1-refine-value))))))))
