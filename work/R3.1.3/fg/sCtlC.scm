# Transpiled once from R3.1.3/fg/sCtlC.mm1 at 53d8059; this is the source
(define-library (R3.1.3 fg sCtlC)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stage R3.1.2 fg termRk) F) R3.1.3/stage/R3.1.2/fg/termRk:)
		(only (R3.1.1 stage R2.2-zf.1b core cong) ws-cc ws-cw)
		(only (R3.1.3 fg sCtlA) fgc-base fgc-c0 fgc-cat fgc-in8 fgc-pset fgc-wrap)
		(only (R3.1.3 stage R2.3.2b yair irTyping) irt-app irt-expn irt-iands irt-iexs irt-pj)
		(only (R3.1.3 stage R2.3.2b yair sumDen) nth))
	(export F fgc-bl)
	(begin
		(define F (unit "R3.1.3/fg/sCtlC"))
		(import-unit F R3.1.3/stage/R3.1.2/fg/termRk:F)
		# Generic obligation of a block run that exits 0 with the results of a WASM return
		(theorem F fgc_exitNotU ((X class) (o set)) #"fe_exit word_V X o -> ~ yU o"
			'(!! eex r @ Lsyl (Lsyl anl (! yXGood y _ _ #"T.")) anr))
		(theorem F fgc_exitEx ((bound o set) (X class)) #"X = c1 \/ X = cz -> E. o fe_exit word_V X o"
			'(Lsyl (!! eex r @ mpi (!! fek_xEx o) @ !! eximd o @ exp (!! iex r)) fek_numEx))
		(theorem F fgc_okExit0
			((bound o k1 m1 set) (G wff) (M B D S class) (d set) (hh #"G -> yHas (ir_dom (fe_prog M)) d")
				(hr #"G -> (yRun (ir_den word_V (fe_prog M)) d o <-> fe_exit word_V cz o)")
				(hS #"G -> E. k1 E. m1 (ws_next M B S = ws_ok k1 m1 /\ fe_res M k1 d)"))
			#"G -> fg_ok M B D S d"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> A. o (yRun (ir_machine word_V (fe_prog M)) d o <-> fe_exit word_V cz o)")
								(lambda (%v1) (mm1-have 'hm %v1 '(iald (bitrd (La1i (ax_mp fe_validProg fe_machRun)) hr)))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(with-dummies (aux1) '(iand (sem_orN (sem_orN (Lsyl notnot1 hh) (nexd (sylibr notan2 (syld (bi1d (Lsyl eal hm)) (La1i fgc_exitNotU))))) (Lsyl notnot1 (Lmpd (La1i (ax_mp (ax_mp mEqId orr) fgc_exitEx)) (eximd (bi2d (Lsyl eal hm)))))) (iald (syld (bi1d (Lsyl eal hm)) (exp (Lsyl orr (iand anr (anwl hS))))))))
								mm1-refine-value))))))
		# Results of the root in the stack table, as the host reads them
		(theorem F fgc_consL ((X X2 A class)) #"X = X2 -> seq_cons X A = seq_cons X2 A"
			(mm1-proof (ws-cc '(seq_cons X A) 'X)))
		(theorem F fgc_consR ((X A A2 class)) #"A = A2 -> seq_cons X A = seq_cons X A2"
			(mm1-proof (ws-cc '(seq_cons X A) 'A)))
		(theorem F fgc_repT ((T T2 K X class)) #"T = T2 -> (fe_rep T K X <-> fe_rep T2 K X)"
			(mm1-proof (ws-cw '(fe_rep T K X) 'T)))
		(theorem F fgc_repX ((T K X X2 class)) #"X = X2 -> (fe_rep T K X <-> fe_rep T K X2)"
			(mm1-proof (ws-cw '(fe_rep T K X) 'X)))
		(theorem F fgc_stack0
			((G wff) (w sp set) (T K class) (hT #"G -> T = bytes_empty") (hseg #"G -> fg_seg w T K mz")
				(hsp #"G -> sp = ws_len K"))
			#"G -> fe_stack T K sp w"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(mm1-have 'hK
								'(Lsyl fg_stkNil (Lsyl anl (Lsyl fg_segLen (mpbid (Lsyl fgb_segA hT) hseg)))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(with-dummies (aux1 aux2 aux3) '(Lsyl orl (iand (iand hT hK) (mEqTrd hsp (mEqTrd (Lsyl ws_lenEq hK) (La1i ws_lenEmpty))))))
								mm1-refine-value))))))
		(theorem F fgc_stack1
			((G wff) (w sp set) (T K Y class) (hY #"G -> Y = mz \/ Y = ms mz")
				(hT #"G -> T = seq_cons Y bytes_empty") (hseg #"G -> fg_seg w T K mz")
				(hsp #"G -> sp = ws_len K"))
			#"G -> fe_stack T K sp w"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (mm1-have 'hs1 '(mpbid (Lsyl fgb_segA hT) hseg)) mm1-refine-value)
						(lambda (%_)
							(tac-bind (tac-bind (mm1-have 'hYs '(Lsyl fgl_sTySet hY)) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (mm1-have 'hp (irt-app 'fg_segPop 'hs1 'hYs '(La1i fgl_isSeqNil) '(La1i pZeroNat))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hpe (list 'Lsyl 'fg_stkNil (list 'Lsyl 'anl (list 'Lsyl 'fg_segLen (list 'Lsyl (irt-pj 5 5) 'hp))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_len (ws_pop K) = mz") (lambda (%v6) (mm1-have 'hl0 %v6 '(mEqTrd (Lsyl ws_lenEq hpe) (La1i ws_lenEmpty))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> K = seq_cons (ws_at K mz) bytes_empty") (lambda (%v7) (mm1-have 'hK %v7 (list 'mEqTrd (list 'Lsyl (irt-pj 5 1) 'hp) '(Lsyl fgc_consR hpe))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> sp = ms mz") (lambda (%v8) (mm1-have 'hsp1 %v8 (list 'mEqTrd 'hsp (list 'mEqTrd (list 'Lsyl (irt-pj 5 3) 'hp) '(Tsuceqd hl0)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fe_cl w fe_hOS mz (fg_word Y (ws_at K mz))") (lambda (%v9) (mm1-have 'hcl %v9 (irt-app 'fgl_sClEq (list 'Lsyl (irt-pj 5 4) 'hp) '(opsSym (mEqTrd (Taddeq2d hl0) (Dadd02 (La1i pZeroNat)))) '(La1i mEqId))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_at T mz = Y") (lambda (%v10) (mm1-have 'hat %v10 '(mEqTrd (sylc ws_atEq hT (La1i mEqId)) (sylc fg_nthAt (sylc fgl_isSeqCons hYs (La1i fgl_isSeqNil)) (sylc fg_nthCons0 hYs (La1i fgl_isSeqNil))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fe_rep Y (ws_at K mz) (fg_word Y (ws_at K mz))") (lambda (%v11) (mm1-have 'hrep %v11 '(Lmpd hY (eord (exp (Lsyl orl (iand anr (mEqTrd (Lsyl fgl_sWordT anr) (La1i fg_word32))))) (exp (Lsyl orr (iand anr (mEqTrd (Lsyl fgl_sWordT anr) (La1i fg_word64)))))))))) mm1-refine-value) (lambda (%_) (tac-bind (refine (list 'Lsyl 'orr (list 'Lmpd 'hcl (list '!! 'eximd 'aux1 (list '!! 'eximd 'aux2 (list '!! 'eximd 'aux3 (list 'exp (irt-iands (list 'Lsyl (irt-pj 4 1) 'anr) (list 'Lsyl (irt-pj 4 2) 'anr) '(mEqTrd (anwl hT) (Lsyl fgc_consL (opsSym (anwl hat)))) '(anwl hK) '(anwl hsp1) (list 'Lsyl (irt-pj 4 4) 'anr) (list 'mpbird (list 'bitrd '(Lsyl fgc_repT (anwl hat)) (list 'Lsyl 'fgc_repX (list 'Lsyl (irt-pj 4 3) 'anr))) '(anwl hrep)))))))))) mm1-refine-value))))))))))))))))))))))))
		(theorem F fgc_stackOf
			((G wff) (w sp set) (T K class) (hsig #"G -> ws_sig T") (hseg #"G -> fg_seg w T K mz")
				(hsp #"G -> sp = ws_len K"))
			#"G -> fe_stack T K sp w"
			'(Lmpd hsig @ eord
				(eord (exp @ fgc_stack0 anr (anwl hseg) (anwl hsp))
					(exp @ fgc_stack1 (La1i (ax_mp mEqId orl)) anr (anwl hseg) (anwl hsp)))
				(exp @ fgc_stack1 (La1i (ax_mp mEqId orr)) anr (anwl hseg) (anwl hsp))))
		(theorem F fgc_okK ((K K2 Mm class)) #"K = K2 -> ws_ok K Mm = ws_ok K2 Mm"
			(mm1-proof (ws-cc '(ws_ok K Mm) 'K)))
		(theorem F fgc_okM ((K Mm Mm2 class)) #"Mm = Mm2 -> ws_ok K Mm = ws_ok K Mm2"
			(mm1-proof (ws-cc '(ws_ok K Mm) 'Mm)))
		(theorem F fgc_resK ((M K K2 class) (d set)) #"K = K2 -> (fe_res M K d <-> fe_res M K2 d)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (ws-cw '(fe_res M K d) 'K))))
		# `end` at the root: exit 0 with the results
		(theorem F fgc_endRoot
			((bound c k v ls fs u m sp fp cp w set) (G (wff c k v ls fs u m sp fp cp w)) (M B D S class)
				(d set) (hH #"G -> fg_hyp M B D") (hS #"G -> S = ws_run c k v ls fs u m")
				(hd #"G -> d = fe_cfg c sp fp cp u w") (hrg #"G -> fe_regs sp fp cp u")
				(hcode #"G -> ws_code S = mz") (hroot #"G -> fg_root M w c k v ls fs u sp fp cp"))
			#"G -> fg_ok M B D S d"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind (mm1-formula #"G -> c = mz")
								(lambda (%v15) (mm1-have 'hc %v15 '(mEqTrd (opsSym (Lsyl fgc_codeOf hS)) hcode))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (mm1-have 'r1 (list 'Lsyl (irt-pj 8 1) 'hroot)) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (mm1-have 'r2 (list 'Lsyl (irt-pj 8 2) 'hroot)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'r6 (list 'Lsyl (irt-pj 8 6) 'hroot)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'r8 (list 'Lsyl (irt-pj 8 8) 'hroot)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hseg (list 'Lmpd (list 'Lsyl (irt-pj 8 7) 'hroot) '(eord (exp (Lsyl (ax_mp ws_prNe absurd) (mEqTrd (opsSym (Lsyl anl anr)) (anwl hc)))) (exp (Lsyl anr anr))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> d = fe_cfg mz sp fp mz u w") (lambda (%v16) (mm1-have 'hd2 %v16 '(mEqTrd hd (mEqTrd (Lsyl fgb_cfgC hc) (Lsyl fgc_cfgCp r6)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fe_regs sp fp mz u") (lambda (%v17) (mm1-have 'hrg2 %v17 '(mpbid (Lsyl fgc_regsCp r6) hrg)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hblk '(mpbid (Lsyl fgc_blkCong (La1i fg_tmplEnd)) (Lsyl anr (sylc fg_blkSub hH (La1i fg_subEnd))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hrun (irt-app 'fe_rEndRoot 'hblk '(La1i (ws_natSet pZeroNat)) 'hd2 'hrg2 '(La1i fg_hasRet))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hhas (irt-app 'fgc_hasCfg '(La1i (ax_mp fg_subEnd fg_hasSub)) '(La1i (ws_natSet pZeroNat)) 'hrg2 'hd2)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_next M B S = ws_ok k m") (lambda (%v18) (mm1-have 'hnx %v18 (list 'mEqTrd (list 'Lsyl 'fgc_nextCong (list 'mEqTrd 'hS (irt-app 'ws_runEq 'hc '(La1i mEqId) '(La1i mEqId) 'r1 'r2 '(La1i mEqId) '(La1i mEqId)))) '(La1i (mEqTr (ws_doEnd ws_runLive ws_getCode) ws_ruleEndRoot)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hval (list 'Lsyl (irt-pj 5 1) 'hH)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hsig (list 'Lsyl (irt-pj 5 3) '(sylc fg_validFn hval (Lsyl fg_validF0 hval)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hst '(fgc_stackOf hsig hseg r8)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hres (irt-iexs 6 '(iand hd hst))) mm1-refine-value) (lambda (%_) (tac-bind (refine '(!! fgc_okExit0 aux1 aux2 aux3 hhas hrun (fgl_fEx2 (La1i ws_setSet) (La1i ws_setSet) (iand (mEqTrd (anwl (anwl hnx)) (mEqTrd (Lsyl fgc_okK (opsSym (Lsyl anr anl))) (Lsyl fgc_okM (opsSym anr)))) (mpbird (Lsyl fgc_resK (Lsyl anr anl)) (anwl (anwl hres))))))) mm1-refine-value))))))))))))))))))))))))))))))))))))
		# `end` at a label: pop it, continue after it with the operands above the outer ones
		(theorem F fgc_eqR ((A B C class)) #"B = C -> (A = B <-> A = C)"
			'Teqeq2)
		(theorem F fgc_neSub ((O X Y class)) #"O = X -> ~ X = Y -> ~ O = Y"
			'(exp @ mtd anr @ exp @ sylc Teqtr3 anll anr))
		(theorem F fgc_kindOk ((K class)) #"K = mz \/ K = ms mz -> ws_w64 K /\ ~ K = c2"
			'(eori
				(iand (mpbird (Lsyl fgc_w64Cong Lid) (La1i (iani pZeroNat wasm_zeroLt64)))
					(sylc fgc_neSub Lid (La1i (mtbir (fgc_eqR fe_c2Ms) (ax_mp (pSuccNat pZeroNat) fgc_ne0)))))
				(iand
					(mpbird (Lsyl fgc_w64Cong Lid)
						(La1i
							(iani (pSuccNat pZeroNat)
								(ordTrans (pSuccNat pZeroNat) wasm_oneLt32 wasm_mod32Lt64))))
					(sylc fgc_neSub Lid
						(La1i
							(mtbir (fgc_eqR fe_c2Ms)
								(ax_mp (ax_mp pZeroNat fgc_ne0) (ax_mp (pSuccNat pZeroNat) (ax_mp pZeroNat fgc_succNe)))))))))
		(theorem F fgc_lNC ((A B class)) #"A = B -> ws_lN A = ws_lN B"
			(mm1-proof (ws-cc '(ws_lN A) 'A)))
		(theorem F fgc_lAfterC ((A B class)) #"A = B -> ws_lAfter A = ws_lAfter B"
			(mm1-proof (ws-cc '(ws_lAfter A) 'A)))
		(theorem F fgc_endLbl
			((bound c k v ls fs u m sp fp cp w fn cb g z bt a p g2 z2 cp2 bt2 t o h q set)
				(G (wff c k v ls fs u m sp fp cp w fn cb g z bt a p g2 z2 cp2 bt2 t o h q)) (M B D S class)
				(d set) (hH #"G -> fg_hyp M B D") (hS #"G -> S = ws_run c k v ls fs u m")
				(hd #"G -> d = fe_cfg c sp fp cp u w")
				(hw #"G -> fe_world word_V (fe_prog M) B w /\ fg_hr M m w") (hrg #"G -> fe_regs sp fp cp u")
				(hfs #"G -> ~ fs = mz") (hF #"G -> fg_fctx M B D w fs fn fp cb u")
				(hL #"G -> fg_locs w (fg_lt fn) v fp")
				(hct #"G -> fg_ct (ws_funcs M) (fg_lt fn) (ws_results fn) D g c a z p")
				(hsg #"G -> fg_seg w a k bt") (hsp #"G -> sp = pAdd bt (ws_len k)")
				(hcode #"G -> ws_code S = mz") (hls #"G -> ~ ls = mz") (hcpE #"G -> cp = ms cp2")
				(hbtE #"G -> bt = pAdd bt2 (ws_len (ws_lOuter (ws_fst ls)))")
				(hX2
					#"G -> fg_lctx M D fn (fg_tb fn fp) (pAdd cb D) w cb (pAdd fp (ws_len (fg_lt fn))) (ws_snd ls) g2 z2 cp2 bt2")
				(hlok #"G -> fg_lok M D fn (fg_tb fn fp) (pAdd cb D) w g2 z2 cp2 bt2 (ws_fst ls) t z o h q"))
			#"G -> fg_ok M B D S d"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind (mm1-formula #"G -> c = mz")
								(lambda (%v21) (mm1-have 'hc %v21 '(mEqTrd (opsSym (Lsyl fgc_codeOf hS)) hcode))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (mm1-have 'hn (irt-app 'fgc_num 'hH 'hF 'hfs 'hX2)) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (mm1-have 'pcp2 (list 'Lsyl (irt-pj 8 1) '(Lsyl anr hn))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'pbt2 (list 'Lsyl (irt-pj 8 2) '(Lsyl anr hn))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'l3 (list 'Lsyl (irt-pj 12 3) 'hlok)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'l5 (list 'Lsyl (irt-pj 12 5) 'hlok)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'l6 (list 'Lsyl (irt-pj 12 6) 'hlok)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'l7 (list 'Lsyl (irt-pj 12 7) 'hlok)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'l8 (list 'Lsyl (irt-pj 12 8) 'hlok)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'l9 (list 'Lsyl (irt-pj 12 9) 'hlok)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'l10 (list 'Lsyl (irt-pj 12 10) 'hlok)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'l11 (list 'Lsyl (irt-pj 12 11) 'hlok)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'ha '(Lsyl anl (Lsyl fg_ctEnd (mpbid (Lsyl fgc_ctC hc) hct)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hsgz '(mpbid (Lsyl fgb_segA ha) hsg)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hlenk '(mEqTrd (Lsyl anr (Lsyl fg_segLen hsgz)) (opsSym l5))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hko (list 'Lsyl 'fgc_kindOk (list 'Lmpd 'l6 (list 'eord '(exp (Lsyl orl (Lsyl anl anr))) (list 'exp (list 'Lsyl 'orr (list 'Lsyl (irt-pj 5 1) 'anr))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hcp1 '(mEqTrd (DaddS2 pcp2 (La1i pZeroNat)) (mEqTrd (Tsuceqd (Dadd02 pcp2)) (opsSym hcpE)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hw2 (list 'iand 'pcp2 (irt-app 'ordTrans 'pcp2 '(mpbid (Lsyl fgc_ltCongR (opsSym hcpE)) (Lsyl ordLtSuccSelf pcp2)) (list 'Lsyl 'anr (list 'Lsyl (irt-pj 4 3) 'hrg))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fe_regs sp fp cp2 u") (lambda (%v22) (mm1-have 'hrg2 %v22 (list 'iand (list 'iand (list 'iand (list 'Lsyl (irt-pj 4 1) 'hrg) (list 'Lsyl (irt-pj 4 2) 'hrg)) 'hw2) (list 'Lsyl (irt-pj 4 4) 'hrg))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hd2 '(mEqTrd hd (Lsyl fgb_cfgC hc))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hblk '(mpbid (Lsyl fgc_blkCong (La1i fg_tmplEnd)) (Lsyl anr (sylc fg_blkSub hH (La1i fg_subEnd))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hAfs '(Lsyl anl (sylc fg_blkSub hH l10))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hrun (irt-app 'fg_rEndLbl 'hblk '(La1i (ws_natSet pZeroNat)) 'hd2 'hrg '(Lsyl anl (Lsyl anl hw)) 'hcp1 'hw2 (list 'Lsyl (irt-pj 5 1) 'l11) '(Lsyl anl hko) '(Lsyl anr hko) (list 'Lsyl (irt-pj 5 5) 'l11) '(Lsyl fg_hasSub l10) '(La1i fg_hasRet))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hhas (irt-app 'fgc_hasCfg '(La1i (ax_mp fg_subEnd fg_hasSub)) '(La1i (ws_natSet pZeroNat)) 'hrg 'hd2)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hnx0 '(mEqTrd (Lsyl fgc_nextCong (mEqTrd hS (Lsyl fgc_runC hc))) (La1i (ws_doEnd ws_runLive ws_getCode)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ~ ws_labels (ws_run mz k v ls fs u m) = mz") (lambda (%v23) (mm1-have 'hlne %v23 '(mtd hls (exp (mEqTrd (La1i (ax_mp ws_getLabels Teqcom)) anr)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_len (ws_stack (ws_run mz k v ls fs u m)) = ws_lN (ws_fst (ws_labels (ws_run mz k v ls fs u m)))") (lambda (%v24) (mm1-have 'hlen %v24 '(mEqTrd (La1i (ws_lenEq ws_getStack)) (mEqTrd hlenk (La1i (fgc_lNC (ax_mp (ws_fstEq ws_getLabels) Teqcom)))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_next M B S = ws_run (ws_lAfter (ws_fst ls)) (ws_app k (ws_lOuter (ws_fst ls))) v (ws_snd ls) fs u m") (lambda (%v25) (mm1-have 'hnx %v25 '(mEqTrd hnx0 (mEqTrd (Lsyl ws_ifF hlne) (mEqTrd (Lsyl ws_ifT hlen) (La1i (ws_runEq (fgc_lAfterC (ws_fstEq ws_getLabels)) (ws_appEq ws_getStack (ws_lOuterEq (ws_fstEq ws_getLabels))) ws_getVars (ws_sndEq ws_getLabels) ws_getFrames ws_getUsed ws_getMem)))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hj (irt-app 'fg_segJoin 'l7 '(mpbid (Lsyl fgc_segB hbtE) hsgz) 'pbt2)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hsk '(Lsyl fgl_fSeqI (Lsyl fg_stkSeq (Lsyl anl (Lsyl fg_segLen hsgz))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hso '(Lsyl fgl_fSeqI (Lsyl fg_stkSeq (Lsyl anl (Lsyl fg_segLen l7))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> sp = pAdd bt2 (ws_len (ws_app k (ws_lOuter (ws_fst ls))))") (lambda (%v26) (mm1-have 'hspE %v26 '(mEqTrd hsp (mEqTrd (Lsyl fgc_addL hbtE) (mEqTrd (Daddass pbt2 (La1i fgl_nLenNat) (La1i fgl_nLenNat)) (Taddeq2d (mEqTrd (Daddcom (La1i fgl_nLenNat) (La1i fgl_nLenNat)) (opsSym (sylc fg_lenApp hsk hso)))))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hAs '(Lsyl fg_tysSet (sylc fg_tysApp l3 (Lsyl fg_stkTys (Lsyl anl (Lsyl fg_segLen l7)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hact (irt-app 'fg_actI 'hfs 'hF 'hL 'hX2 '(Lsyl fg_ctDer l8) 'l9 'hj 'hspE 'l10 'hAs)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hrel (irt-app 'fgc_relIL 'hAfs '(Lsyl fg_stkSet (Lsyl anl (Lsyl fg_segLen hj))) '(La1i ws_setSet) '(Lsyl fgr_sndSet (La1i ws_setSet)) 'hnx 'hw 'hrg2 'hact)) mm1-refine-value) (lambda (%_) (tac-bind (refine '(!! fgc_okGo aux1 hhas hrun (sylc fgc_cfgSet hAfs hrg2) (Lsyl orl (Lsyl orl (Lsyl orl hrel))))) mm1-refine-value))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
		# Generic obligation of a block run that jumps to one configuration tracked for the same state, one rank lower
		(theorem F fgc_okGoS
			((bound o set) (G wff) (M B D S C class) (d set) (hh #"G -> yHas (ir_dom (fe_prog M)) d")
				(hr #"G -> (yRun (ir_den word_V (fe_prog M)) d o <-> fe_go o C)") (hc #"G -> ws_isSet C")
				(hdn #"G -> fg_dn C d") (hS #"G -> fg_in M B D S C"))
			#"G -> fg_ok M B D S d"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> A. o (yRun (ir_machine word_V (fe_prog M)) d o <-> fe_go o C)")
								(lambda (%v27) (mm1-have 'hm %v27 '(iald (bitrd (La1i (ax_mp fe_validProg fe_machRun)) hr)))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(with-dummies (aux1 aux2 aux3) '(iand (sem_orN (sem_orN (Lsyl notnot1 hh) (nexd (sylibr notan2 (syld (bi1d (Lsyl eal hm)) (La1i fek_goNotU))))) (Lsyl notnot1 (Lmpd (Lsyl fgc_goEx hc) (eximd (bi2d (Lsyl eal hm)))))) (iald (syld (bi1d (Lsyl eal hm)) (syl6 (Lsyl orl orl) (fgc_goJ (exp (Lsyl orl (iand (mpbird (Lsyl fgc_inCong anr) (anwl hS)) (mpbird (Lsyl fgt_dnCong anr) (anwl hdn)))))))))))
								mm1-refine-value))))))
		# The frame record of the top frame sits right below the control base of its activation
		(theorem F fgc_predI ((X Cb class) (w set))
			#"pNat X -> Cb = ms X -> fe_cl w fe_hK X c2 -> pNat (ws_pred Cb) /\ Cb = ms (ws_pred Cb) /\ fe_cl w fe_hK (ws_pred Cb) c2"
			(mm1-proof
				(let*
					((e
							(list 'mEqTrd (list 'Lsyl 'ws_predEq (irt-pj 3 2))
								(list 'Lsyl 'ws_predS (irt-pj 3 1)))))
					(refine
						(irt-expn 3
							(irt-iands (list 'mpbird (list 'Lsyl 'bNatCong e) (irt-pj 3 1))
								(list 'mEqTrd (irt-pj 3 2) (list 'Tsuceqd (list 'opsSym e)))
								(irt-app 'fgl_sClEq (irt-pj 3 3) e '(La1i mEqId))))))))
		(theorem F fgc_frameTop ((M B D class) (w set) (Fs Fn Fp Cb U class))
			#"fg_hyp M B D -> fg_fctx M B D w Fs Fn Fp Cb U -> ~ Fs = mz -> pNat (ws_pred Cb) /\ Cb = ms (ws_pred Cb) /\ fe_cl w fe_hK (ws_pred Cb) c2"
			(mm1-proof
				(let* ((fok '(Lsyl anr anr)) (u3 '(Lsyl anl (Lsyl anl anl))) (pop '(Lsyl anr (Lsyl anl anl))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
						(irt-expn 3
							(list 'Lmpd (list 'sylc 'fg_fctxPop (irt-pj 3 2) (irt-pj 3 3))
								(list 'sem_eexd (list 'sem_eexd (list 'sem_eexd (list 'sem_eexd (list 'exp (list 'Lmpd (list 'Lsyl (irt-pj 8 8) fok) (list 'eord (list 'exp (irt-app 'fgc_predI '(La1i pZeroNat) (list 'Lsyl (irt-pj 10 8) 'anr) (list 'Lsyl (irt-pj 6 1) (list 'Lsyl (irt-pj 10 10) 'anr)))) (list 'impd (list 'exp (list 'sem_eexd (list 'sem_eexd (list 'sem_eexd (list 'sem_eexd (list 'sem_eexd (list 'sem_eexd (list 'exp (irt-app 'fgc_predI (list 'Lsyl (irt-pj 8 1) (list 'Lsyl 'anr (irt-app 'fgc_num (list 'Lsyl (irt-pj 3 1) u3) (list 'Lsyl (irt-pj 3 2) pop) '(Lsyl anr anl) (list 'Lsyl (irt-pj 9 2) 'anr)))) (list 'Lsyl (irt-pj 9 8) 'anr) (list 'Lsyl (irt-pj 6 1) (list 'Lsyl (irt-pj 9 9) 'anr)))))))))))))))))))))))))
		(theorem F fgc_fNOf ((M B D class) (w set) (Fs Fn Fp Cb U class))
			#"fg_fctx M B D w Fs Fn Fp Cb U -> ~ Fs = mz -> ws_fN (ws_fst Fs) = ws_len (ws_results Fn)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
				`(exp @ Lmpd (sylc fg_fctxPop anl anr) @ La1i @ eex @ eex @ eex @ eex @ Lsyl ,(irt-pj 8 2) anr)))
		# Return pending: the activation of a label-free state whose next step returns through its top frame
		(theorem F fgc_fNC ((A B class)) #"A = B -> ws_fN A = ws_fN B"
			(mm1-proof (ws-cc '(ws_fN A) 'A)))
		(theorem F fgc_tysC ((A B class)) #"A = B -> (ws_tys A <-> ws_tys B)"
			(mm1-proof (mm1-with-dummies (aux1) (ws-cw '(ws_tys A) 'A))))
		(theorem F fgc_fctxCb ((M B D class) (w set) (Fs Fn Fp Cb Cb2 U class))
			#"Cb = Cb2 -> (fg_fctx M B D w Fs Fn Fp Cb U <-> fg_fctx M B D w Fs Fn Fp Cb2 U)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (ws-cw '(fg_fctx M B D w Fs Fn Fp Cb U) 'Cb))))
		(theorem F fgc_arCong ((M B D S C E class)) #"C = E -> (fg_ar M B D S C <-> fg_ar M B D S E)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12) (ws-cw '(fg_ar M B D S C) 'C))))
		(theorem F fgc_aRetSet () #"ws_isSet fe_aRet"
			(fgc-pset 'ir_czIsSet 'ir_n3IsSet))
		(theorem F fgc_arI0 ((bound c k v fs u m sp fp cp w fn x set) (M B D S d class))
			#"S = ws_run c k v mz fs u m -> d = fe_cfg fe_aRet sp fp cp u w -> fe_world word_V (fe_prog M) B w /\ fg_hr M m w -> fe_regs sp fp cp u -> ~ fs = mz -> fg_fctx M B D w fs fn fp cp u -> fg_locs w (fg_lt fn) v fp -> fg_seg w (ws_app (ws_results fn) x) k (pAdd fp (ws_len (fg_lt fn))) -> ws_tys x -> sp = pAdd (pAdd fp (ws_len (fg_lt fn))) (ws_len k) -> ws_next M B S = ws_return k fs m -> fg_ar M B D S d"
			(irt-expn 11
				(irt-iexs 12
					(mm1-apply-variadic irt-iands
						(map (lambda (i) (irt-pj 11 i)) '(1 2 3 4 5 6 7 8 9 10 11))))))
		(theorem F fgc_arI
			((bound c k v ls fs u m sp fp cp w fn cb g z bt a x set)
				(G (wff c k v ls fs u m sp fp cp w fn cb g z bt a x)) (M B D S class)
				(hS #"G -> S = ws_run c k v ls fs u m") (hls #"G -> ls = mz")
				(hw #"G -> fe_world word_V (fe_prog M) B w /\ fg_hr M m w") (hrg #"G -> fe_regs sp fp cp u")
				(hfs #"G -> ~ fs = mz") (hF #"G -> fg_fctx M B D w fs fn fp cb u")
				(hL #"G -> fg_locs w (fg_lt fn) v fp")
				(hX
					#"G -> fg_lctx M D fn (fg_tb fn fp) (pAdd cb D) w cb (pAdd fp (ws_len (fg_lt fn))) ls g z cp bt")
				(hsg #"G -> fg_seg w a k bt") (hsp #"G -> sp = pAdd bt (ws_len k)")
				(ha #"G -> a = ws_app (ws_results fn) x") (hx #"G -> ws_tys x")
				(hnx #"G -> ws_next M B S = ws_return k fs m"))
			#"G -> fg_ar M B D S (fe_cfg fe_aRet sp fp cp u w)"
			(mm1-proof
				(let* ((r '(La1i mEqId)))
					(mm1-focus
						(tac-bind
							(tac-bind
								(mm1-have 'hnil (list 'Lsyl 'fg_lctxNil (list 'mpbid (irt-app 'fgl_fLctxCong r r r r r 'hls r r r r) 'hX)))
								mm1-refine-value)
							(lambda (%_)
								(tac-bind (tac-bind (mm1-have 'hcp (list 'Lsyl (irt-pj 4 3) 'hnil)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hbt (list 'Lsyl (irt-pj 4 4) 'hnil)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'c1 '(mEqTrd hS (Lsyl fgc_runLs hls))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'c6 '(mpbid (Lsyl fgc_fctxCb (opsSym hcp)) hF)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'c8 '(mpbid (bitrd (Lsyl fgb_segA ha) (Lsyl fgc_segB hbt)) hsg)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'c10 '(mEqTrd hsp (Lsyl fgc_addL hbt))) mm1-refine-value) (lambda (%_) (tac-bind (refine (list 'Lmpd '(sylc fgc_cfgSet (La1i fgc_aRetSet) hrg) (list '!! 'sem_eexd 'aux1 (list 'exp (list 'mpbid '(Lsyl fgc_arCong anr) (irt-app 'fgc_arI0 '(anwl c1) 'anr '(anwl hw) '(anwl hrg) '(anwl hfs) '(anwl c6) '(anwl hL) '(anwl c8) '(anwl hx) '(anwl c10) '(anwl hnx))))))) mm1-refine-value)))))))))))))))))))
		# `end` at a frame: its results are the whole operand stack; return through the frame
		(theorem F fgc_endFrm
			((bound c k v ls fs u m sp fp cp w fn cb g z bt a p set)
				(G (wff c k v ls fs u m sp fp cp w fn cb g z bt a p)) (M B D S class) (d set)
				(hH #"G -> fg_hyp M B D") (hS #"G -> S = ws_run c k v ls fs u m")
				(hd #"G -> d = fe_cfg c sp fp cp u w")
				(hw #"G -> fe_world word_V (fe_prog M) B w /\ fg_hr M m w") (hrg #"G -> fe_regs sp fp cp u")
				(hfs #"G -> ~ fs = mz") (hF #"G -> fg_fctx M B D w fs fn fp cb u")
				(hL #"G -> fg_locs w (fg_lt fn) v fp")
				(hX
					#"G -> fg_lctx M D fn (fg_tb fn fp) (pAdd cb D) w cb (pAdd fp (ws_len (fg_lt fn))) ls g z cp bt")
				(hct #"G -> fg_ct (ws_funcs M) (fg_lt fn) (ws_results fn) D g c a z p")
				(hsg #"G -> fg_seg w a k bt") (hsp #"G -> sp = pAdd bt (ws_len k)") (hc #"G -> c = mz")
				(hls #"G -> ls = mz"))
			#"G -> fg_ok M B D S d"
			(mm1-proof
				(let* ((r '(La1i mEqId)))
					(mm1-focus
						(tac-bind
							(tac-bind
								(mm1-have 'hnil (list 'Lsyl 'fg_lctxNil (list 'mpbid (irt-app 'fgl_fLctxCong r r r r r 'hls r r r r) 'hX)))
								mm1-refine-value)
							(lambda (%_)
								(tac-bind (tac-bind (mm1-have 'hz (list 'Lsyl (irt-pj 4 2) 'hnil)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hcp (list 'Lsyl (irt-pj 4 3) 'hnil)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'ha '(Lsyl anl (Lsyl fg_ctEnd (mpbid (Lsyl fgc_ctC hc) hct)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hn (irt-app 'fgc_num 'hH 'hF 'hfs 'hX)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hfo (list 'Lsyl (irt-pj 4 1) 'hn)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hval (list 'Lsyl (irt-pj 5 1) 'hH)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'htr (list 'Lsyl 'fg_tysSig (list 'Lsyl (irt-pj 5 3) '(sylc fg_validFn hval hfo)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hft (irt-app 'fgc_frameTop 'hH 'hF 'hfs)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'pj (list 'Lsyl (irt-pj 3 1) 'hft)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> cp = ms (ws_pred cb)") (lambda (%v32) (mm1-have 'hcpE %v32 (list 'mEqTrd 'hcp (list 'Lsyl (irt-pj 3 2) 'hft))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hcl (list 'Lsyl (irt-pj 3 3) 'hft)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hcp1 '(mEqTrd (DaddS2 pj (La1i pZeroNat)) (mEqTrd (Tsuceqd (Dadd02 pj)) (opsSym hcpE)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hjw (list 'iand 'pj (irt-app 'ordTrans 'pj '(mpbid (Lsyl fgc_ltCongR (opsSym hcpE)) (Lsyl ordLtSuccSelf pj)) (list 'Lsyl 'anr (list 'Lsyl (irt-pj 4 3) 'hrg))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hd2 '(mEqTrd hd (Lsyl fgb_cfgC hc))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hblk '(mpbid (Lsyl fgc_blkCong (La1i fg_tmplEnd)) (Lsyl anr (sylc fg_blkSub hH (La1i fg_subEnd))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hrun (irt-app 'fg_rEndFrm 'hblk '(La1i (ws_natSet pZeroNat)) 'hd2 'hrg '(Lsyl anl (Lsyl anl hw)) 'hcp1 'hjw 'hcl '(La1i fg_hasRet))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hhas (irt-app 'fgc_hasCfg '(La1i (ax_mp fg_subEnd fg_hasSub)) '(La1i (ws_natSet pZeroNat)) 'hrg 'hd2)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hnx0 '(mEqTrd (Lsyl fgc_nextCong (mEqTrd hS (Lsyl fgc_runC hc))) (La1i (ws_doEnd ws_runLive ws_getCode)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_labels (ws_run mz k v ls fs u m) = mz") (lambda (%v33) (mm1-have 'hl0 %v33 '(mEqTrd (La1i ws_getLabels) hls)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ~ ws_frames (ws_run mz k v ls fs u m) = mz") (lambda (%v34) (mm1-have 'hfne %v34 '(mtd hfs (exp (mEqTrd (La1i (ax_mp ws_getFrames Teqcom)) anr)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_len k = ws_len (ws_results fn)") (lambda (%v35) (mm1-have 'hlenk %v35 '(mEqTrd (Lsyl anr (Lsyl fg_segLen hsg)) (Lsyl ws_lenEq (mEqTrd ha hz)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_len (ws_stack (ws_run mz k v ls fs u m)) = ws_fN (ws_fst (ws_frames (ws_run mz k v ls fs u m)))") (lambda (%v36) (mm1-have 'hlen %v36 '(mEqTrd (La1i (ws_lenEq ws_getStack)) (mEqTrd hlenk (opsSym (mEqTrd (La1i (fgc_fNC (ws_fstEq ws_getFrames))) (sylc fgc_fNOf hF hfs)))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_next M B S = ws_return k fs m") (lambda (%v37) (mm1-have 'hnx %v37 '(mEqTrd hnx0 (mEqTrd (Lsyl ws_ifT hl0) (mEqTrd (Lsyl ws_ifF hfne) (mEqTrd (Lsyl ws_ifT hlen) (La1i (ws_returnEq ws_getStack ws_getFrames ws_getMem))))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'haz '(mEqTrd ha hz)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hre '(Lsyl ws_appEmptyR (Lsyl fg_tysSeq htr))) mm1-refine-value) (lambda (%_) (tac-bind (refine '(Lmpd (!! fgl_fEx1 aux2 (La1i (fg_tysSet fg_tysEmpty)) anr) (sem_eexd (exp (!! fgc_okGoS aux1 (anwl hhas) (anwl hrun) (anwl (sylc fgc_cfgSet (La1i fgc_aRetSet) hrg)) (anwl (Lmpd hrg (Lmpd hd2 (Lmpd (La1i fg_subEnd) (Lsyl fgt_dnRet hH))))) (Lsyl orr (fgc_arI (anwl hS) (anwl hls) (anwl hw) (anwl hrg) (anwl hfs) (anwl hF) (anwl hL) (anwl hX) (anwl hsg) (anwl hsp) (mEqTrd (anwl haz) (opsSym (mEqTrd (sylc ws_appEq (La1i mEqId) anr) (anwl hre)))) (mpbird (Lsyl fgc_tysC anr) (La1i fg_tysEmpty)) (anwl hnx)))))))) mm1-refine-value)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
		# `end`: the root exits, a frame returns, a label continues after it
		(define (fgc-bl u is) (map (lambda (i) (nth i (fgc-base u))) is))
		(theorem F pub fg_sEnd ((M B D S class) (d set))
			#"fg_hyp M B D -> fg_rel M B D S d -> ws_code S = mz -> fg_ok M B D S d"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26)
				(fgc-wrap
					(list 'fgc_endRoot (irt-pj 4 1) (list 'Lsyl (irt-pj 4 1) (irt-pj 4 3))
						(list 'Lsyl (irt-pj 4 2) (irt-pj 4 3)) (list 'Lsyl (irt-pj 4 4) (irt-pj 4 3))
						(irt-pj 4 2) (irt-pj 4 4))
					(list 'fgc_casesd
						(fgc-cat '(fgc_endFrm) (fgc-bl 'anl '(0 1 2 3 4 5 6 7 8 9 11 12 14)) '(anr))
						(list 'Lmpd (list 'sylc 'fg_lctxPop (list 'Lsyl (fgc-in8 3) 'anl) 'anr)
							(list 'sem_eexd
								(list 'sem_eexd (list 'sem_eexd (list 'sem_eexd (list 'sem_eexd (list 'sem_eexd (list 'sem_eexd (list 'sem_eexd (list 'exp (fgc-cat '(fgc_endLbl) (fgc-bl '(Lsyl anl anl) '(0 1 2 3 4 5 6 7 9 11 12)) (list (list 'Lsyl (fgc-c0 2) '(Lsyl anl anl)) '(Lsyl anr anl)) (map (lambda (i) (list 'Lsyl (irt-pj 6 i) 'anr)) '(3 4 5 6)))))))))))))))))))
