# Transpiled once from R3.1.3/fg/sMemFacts.mm1 at 53d8059; this is the source
(define-library (frontend wasm module sMemFacts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend wasm module ty) F) frontend/wasm/module/ty:)
		(prefix (only (frontend wasm instr valid) F) frontend/wasm/instr/valid:)
		(only (model wasm core cong) ws-cw)
		(only (frontend wasm instr mem) fem-app fem-up)
		(only (model yair irTyping) irt-pj)
		(only (frontend wasm module ty) fgt-bin-aeq fgt-closeQ fgt-core fgt-kk fgt-one-eq fgt-si fgt-simp-inv fgt-tk fgt-up))
	(export F fgm-inv)
	(begin
		(define F (unit "frontend/wasm/module/sMemFacts"))
		(import-unit F frontend/wasm/module/ty:F)
		(import-unit F frontend/wasm/instr/valid:F)
		(theorem F fgm_sLoad ((F L G V K A U Fl class))
			#"ws_simple F L G ws_tLoad V K A U Fl -> ws_tLoad = ws_tLoad /\ ws_fst V = mz /\ ws_w32 (ws_snd V) /\ A = seq_cons mz K /\ U = seq_cons mz K"
			(fgt-simp-inv 18))
		(theorem F fgm_sStore ((F L G V K A U Fl class))
			#"ws_simple F L G ws_tStore V K A U Fl -> ws_tStore = ws_tStore /\ ws_fst V = mz /\ ws_w32 (ws_snd V) /\ A = seq_cons mz (seq_cons mz K) /\ U = K"
			(fgt-simp-inv 19))
		(define (fgm-inv x si a u)
			(fgt-core x
				`(iand (Lsyl anllr ,(fgt-si x si))
					(Lmpd (Lsyl fg_tysSet ,(fgt-tk x))
						(!! eximd k
							(exp
								(iand (iand (mEqTrd ,(fgt-up 1 `(Lsyl anlr ,(fgt-si x si))) ,a) (mpbird (Lsyl fgt_tysCong anr) ,(fgt-up 1 (fgt-tk x)))) ,(fgt-closeQ 1 x `(mEqTrd ,(fgt-up 1 `(Lsyl anr ,(fgt-si x si))) ,u)))))))))
		(theorem F fg_ctLoad ((F L R D G I Rc A Z P class) (bound k q set))
			#"fg_ct F L R D G (ws_cons (ws_inst ws_tLoad I) Rc) A Z P -> ws_w32 (ws_snd I) /\ E. k (A = seq_cons mz k /\ ws_tys k /\ E. q (fg_der F L R D (ws_jdg G Rc (seq_cons mz k) Z q) /\ ws_le q P))"
			(with-dummies (aux1 aux2 aux3 aux4) (fgm-inv 18 'fgm_sLoad fgt-one-eq fgt-one-eq)))
		(theorem F fg_ctStore ((F L R D G I Rc A Z P class) (bound k q set))
			#"fg_ct F L R D G (ws_cons (ws_inst ws_tStore I) Rc) A Z P -> ws_w32 (ws_snd I) /\ E. k (A = seq_cons mz (seq_cons mz k) /\ ws_tys k /\ E. q (fg_der F L R D (ws_jdg G Rc k Z q) /\ ws_le q P))"
			(with-dummies (aux1 aux2 aux3 aux4) (fgm-inv 19 'fgm_sStore fgt-bin-aeq fgt-kk)))
		(theorem F fgd_goJ ((bound b set) (G wff) (C class) (o set) (Q (wff b)) (hS #"G -> b = C -> Q"))
			#"G -> fe_go o C -> E. b (yJc o b /\ Q)"
			'(eximd @ exp @ iand (Lsyl anr anr) (Lmpd (Lsyl anl anr) (Lsyl hS anl))))
		(theorem F fgd_goEx ((bound o set) (C class)) #"ws_isSet C -> E. o fe_go o C"
			'(!! eex aux1 @ Lmpd (La1i fek_jcEx) (eximd fek_goOf)))
		(theorem F fgm_exitNotU ((o set)) #"fe_exit word_V c1 o -> ~ yU o"
			'(!! eex r @ Lsyl (Lsyl anl (! yXGood y _ _ #"T.")) anr))
		(theorem F fgm_exitEx ((bound o set)) #"E. o fe_exit word_V c1 o"
			'(ax_mp (ax_mp (orl mEqId) fek_numEx)
				(!! eex r @ mpi (!! fek_xEx o) @ !! eximd o @ exp (!! iex r))))
		(theorem F fgm_okMiss
			((bound o m set) (G (wff m)) (M B D S class) (d set) (hh #"G -> yHas (ir_dom (fe_prog M)) d")
				(hr #"G -> (yRun (ir_den word_V (fe_prog M)) d o <-> fe_exit word_V c1 o)")
				(hS #"G -> ws_next M B S = ws_bounds m"))
			#"G -> fg_ok M B D S d"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> A. o (yRun (ir_machine word_V (fe_prog M)) d o <-> fe_exit word_V c1 o)")
								(lambda (%v1) (mm1-have 'hm %v1 '(iald (bitrd (La1i (ax_mp fe_validProg fe_machRun)) hr)))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(with-dummies (aux1 aux2) '(iand (sem_orN (sem_orN (Lsyl notnot1 hh) (nexd (sylibr notan2 (syld (bi1d (Lsyl eal hm)) (La1i fgm_exitNotU))))) (Lsyl notnot1 (Lmpd (La1i fgm_exitEx) (eximd (bi2d (Lsyl eal hm)))))) (iald (syld (bi1d (Lsyl eal hm)) (exp (Lsyl orl (Lsyl orr (iand anr (Lsyl iex (Lsyl orr (anwl hS)))))))))))
								mm1-refine-value))))))
		(theorem F fgm_in ((M B D E class)) #"fg_hyp M B D -> (paLT E (fe_hz M) <-> ws_in (ws_pages M) E)"
			`(Lsyl ordLtCongR ,(irt-pj 5 2)))
		(theorem F fgm_lit ((A class)) #"ws_w32 A -> fe_lit A = A"
			'(Lsyl ws_ifT (sylc fem_w32 anl anr)))
		(theorem F fgm_hbQ ((w set) (I J X class)) #"I = J -> (fe_hb w I X <-> fe_hb w J X)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (ws-cw '(fe_hb w I X) 'I))))
		(theorem F fgm_hbAt ((w set) (I J Mem class))
			#"I = J -> (fe_hb w I (ws_at Mem I) <-> fe_hb w J (ws_at Mem J))"
			'(bitrd fgm_hbQ (Lsyl fem_hbCongB (sylc ws_atEq (La1i mEqId) Lid))))
		(theorem F fgm_hrRead ((M Mem E class) (w set))
			#"fg_hr M Mem w -> pNat E -> paLT E (fe_hz M) -> fe_hb w E (ws_at Mem E)"
			'(exp @ exp @ Lmpd (Lsyl ws_natSet anlr) @ !! sem_eexd i @ exp @ mpbid (Lsyl fgm_hbAt anr) @
				Lmpd (mpbird (Lsyl fer_belowEq anr) (anwl (iand anlr anr))) @ Lsyl (!! eal i) @ Lsyl anr @
				Lsyl anll anl))
		(theorem F fgm_eaLoad ((O I R K V L F U Mem class))
			#"ws_ea (ws_v0 (ws_run (ws_cons (ws_inst O I) R) K V L F U Mem)) (ws_imm (ws_run (ws_cons (ws_inst O I) R) K V L F U Mem)) = ws_ea (ws_at K mz) I"
			'(ws_eaEq (ws_atEq ws_getStack mEqId) ws_getImmR))
		(theorem F fgm_loadHit ((M B I R K V L F U Mem class))
			#"ws_in (ws_pages M) (ws_ea (ws_at K mz) I) -> ws_next M B (ws_run (ws_cons (ws_inst ws_tLoad I) R) K V L F U Mem) = ws_run R (seq_cons (ws_at Mem (ws_ea (ws_at K mz) I)) (ws_pop K)) V L F U Mem"
			'(mEqTrd (La1i (ws_doLoad ws_runLive ws_getCode)) @ mEqTrd
				(Lsyl ws_ifT (bi2i (ws_inCong fgm_eaLoad)))
				(La1i
					(ws_runEq ws_getRestR (ws_consEq2 (ws_atEq ws_getMem fgm_eaLoad) (ws_popEq ws_getStack))
						ws_getVars ws_getLabels ws_getFrames ws_getUsed ws_getMem))))
		(theorem F fgm_loadMiss ((M B I R K V L F U Mem class))
			#"~ ws_in (ws_pages M) (ws_ea (ws_at K mz) I) -> ws_next M B (ws_run (ws_cons (ws_inst ws_tLoad I) R) K V L F U Mem) = ws_bounds Mem"
			'(mEqTrd (La1i (ws_doLoad ws_runLive ws_getCode)) @ mEqTrd
				(Lsyl ws_ifF (mtd Lid (La1i (bi1i (ws_inCong fgm_eaLoad))))) (La1i (ws_prEq mEqId ws_getMem))))
		(theorem F fgm_read32 ((w set) (E B class)) #"fe_hb w E B -> ws_w32 B"
			'(iand (Lsyl anl fem_hbOct) (cv_trD (Lsyl anl fem_hbOct) (Lsyl anr fem_hbOct) (La1i cv_m8K))))
		(theorem F fgm_hrStore ((M Mem E V class) (w d set))
			#"fg_hr M Mem w -> fe_st w E (ws_rem V word_mod8) d -> pNat E -> paLT E (fe_hz M) -> pNat V -> fg_hr M (ws_store1 Mem E V) d"
			(with-dummies (aux1)
				(begin (define n 'anllr) (define h 'anlr) (define st 'an3lr)
					(define b '(Lsyl anl (Lsyl anl (Lsyl fem_rem anr))))
					(define l '(Lsyl anr (Lsyl anl (Lsyl fem_rem anr))))
					(define lim (list 'cv_trD n h '(La1i (ax_mp fe_hzW anr))))
					(define read (fem-app 'fe_stHb (list st n lim b l)))
					(define wr (list 'sylc 'ws_atWrite (list 'Lsyl 'ws_natSet b) n))
					(define hit
						`(mpbird (Lsyl fgm_hbAt anr)
							(mpbird (Lsyl fem_hbCongB ,(fem-up wr 2)) ,(fem-up read 2))))
					(define away
						(fem-app 'fe_stAway
							(list (fem-up st 2) (fem-up n 2) (fem-up lim 2) (fem-up b 2) (fem-up l 2) 'anr)))
					(define other
						`(Lmpd anr (sylc fg_atWriteOther ,(fem-up n 2) (word_belowNat (Lsyl anr anl)))))
					`(exp
						(exp
							(exp
								(exp (iand ,(fem-app 'fe_stHeap (list st '(Lsyl anl an4l) n h '(La1i fe_hzW) b l)) (!! iald i (exp (casesd (exp ,hit) (exp (mpbird (Lsyl fem_hbCongB ,other) (mpbird ,away (Lmpd (Lsyl anr anl) (Lsyl (!! eal i) ,(fem-up '(Lsyl anr an4l) 2)))))))))))))))))))
