# Transpiled once from R3.1.3/fg/topC.mm1 at 53d8059; this is the source
(define-library (frontend wasm module topC)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend wasm module topB) F) frontend/wasm/module/topB:)
		(rename (only (frontend wasm tactic rules) top-cw) (top-cw ws-cw))
		(only (frontend wasm instr valid) fev-nat)
		(only (model yair irTyping) irt-app irt-expn irt-iands irt-pj))
	(export F fgo-h fgo-hyp fgo-ctx fgo-okE fgo-mem fgo-jcAbs)
	(begin
		(define F (unit "frontend/wasm/module/topC"))
		(import-unit F frontend/wasm/module/topB:F)
		# A step from the host entry reaches a configuration of the boot state
		(theorem F fgo_entryRel ((M B D Args class) (c w b set))
			#"fg_hyp M B D -> fg_stk (ws_params (fe_fn M mz)) Args -> fe_world word_V (fe_prog M) B w -> fe_mentry M Args c w -> yStep (ir_machine word_V (fe_prog M)) c b -> fg_rel M B D (ws_boot M Args) b"
			(mm1-proof
				(let*
					((okE (irt-app 'fg_okEntry (irt-pj 5 1) (irt-pj 5 2) (irt-pj 5 3) (irt-pj 5 4)))
						(jcb '(Lsyl anr (Lsyl anr anl))))
					(with-dummies (aux1)
						(irt-expn 5
							(list 'Lmpd (irt-pj 5 5)
								(list 'sem_eexd (list 'exp (list 'Lmpd (list 'Lmpd '(Lsyl anl anr) (list 'Lsyl '(!! eal o) (list 'Lsyl 'anr (list 'Lsyl okE 'anl)))) (list 'eord (list 'sem_eexd (list 'exp (list 'mpbid (list 'Lsyl 'fgc_relCong (list 'Lsyl '(bi2i mSetEq) (list 'sylc 'yJcInj '(Lsyl anl anr) jcb))) '(Lsyl anr anr)))) (list 'exp (list 'sylc 'absurd '(Lsyl fgo_exJ (Lsyl anl anr)) jcb))))))))))))
		# WASM outcomes reached one step after a reachable state
		(theorem F fgo_trap ((M B Args S class) (bound m set))
			#"ws_reach M B (ws_boot M Args) S -> ws_live S -> (ws_next M B S = ws_budget m \/ ws_next M B S = ws_bounds m) -> fe_wTrap M B Args"
			(mm1-proof
				(let*
					((st
							(lambda (n)
								(list 'ax_mp 'ws_setSet (list 'ax_mp (list 'ws_natSet (fev-nat n)) 'ws_prSet)))))
					(let*
						((br
								(lambda (n side) (list 'exp (list 'Lsyl (list 'eximi (list 'Lsyl 'iex side)) (list 'Lmpd (list 'La1i (st n)) (list 'Lmpd '(iand (Lsyl anlr anl) (Lsyl Teqcom anr)) '(Lsyl ws_reachNext (Lsyl anll anl)))))))))
						(with-dummies (aux1 aux2) (list 'exp (list 'exp (list 'Lmpd 'anr (list 'eord (br 2 'orl) (br 3 'orr))))))))))
		(theorem F fgo_ret ((M B Args S class) (k set) (bound m set))
			#"ws_reach M B (ws_boot M Args) S -> ws_live S -> ws_next M B S = ws_ok k m -> fe_wRet M B Args k"
			'(exp @ exp @ Lsyl (!! eximi n (!! iex m)) @ Lmpd
				(La1i
					(ax_mp (ax_mp ws_setSet (ax_mp ws_setSet ws_prSet))
						(ax_mp (ws_natSet (pSuccNat pZeroNat)) ws_prSet))) @ Lmpd
				(iand anlr (Lsyl Teqcom anr)) @ Lsyl ws_reachNext anll))
		(theorem F fgo_trapBoot ((M B Args class)) #"ws_boot M Args = ws_bounds mz -> fe_wTrap M B Args"
			(mm1-proof
				(let*
					((bset
							'(ax_mp (ws_natSet pZeroNat)
								(ax_mp (ws_natSet (pSuccNat (pSuccNat (pSuccNat pZeroNat)))) ws_prSet))))
					(refine
						(list 'Lmpd
							(list 'Lsyl 'ws_reachRefl (list 'sylc 'fgl_fSetEq '(opsSym Lid) (list 'La1i bset)))
							'(!! eximd aux1
								(exp (!! fgl_fEx1 aux2 (La1i (ws_natSet pZeroNat)) (Lsyl orr (mpbid (Lsyl fgo_stepsT (mEqTrd anll (Lsyl fgo_boundsC (opsSym anr)))) (Lsyl anr anl)))))))))))
		# Reach invariant: under the headline hypotheses, the entry, or a configuration tracked for a reachable state
		(def F fgo_ctx ((M B D Args class) (c w set)) wff
			#"fg_hyp M B D /\ fg_stk (ws_params (fe_fn M mz)) Args /\ fe_world word_V (fe_prog M) B w /\ fe_mentry M Args c w")
		(def F fgo_inv ((M B D Args class) (c w set) (dummy a s set)) class
			#"{a | fgo_ctx M B D Args c w -> a = c \/ E. s (ws_reach M B (ws_boot M Args) s /\ fg_in M B D s a)}")
		(theorem F fgo_invAt ((M B D Args class) (c w t set) (bound s set))
			#"t ec. fgo_inv M B D Args c w <-> (fgo_ctx M B D Args c w -> t = c \/ E. s (ws_reach M B (ws_boot M Args) s /\ fg_in M B D s t))"
			'(!! mBeta x @ imeqd biidd @ oreqd bEqSet1
				(!! exeqd s @ aneq2d @ Lsyl fgc_inCong (bi2i mSetEq))))
		(theorem F fgo_invCl ((M B D Args class) (c w set) (bound a b set))
			#"A. a A. b (a ec. fgo_inv M B D Args c w -> yStep (ir_machine word_V (fe_prog M)) a b -> b ec. fgo_inv M B D Args c w)"
			(mm1-proof
				(let* ((g4 (lambda (i) (list 'Lsyl (irt-pj 4 i) '(Lsyl anr anl)))))
					(refine
						(list '!! 'ax_gen 'a
							(list '!! 'ax_gen 'b
								(list 'exp (list 'mpbird '(La1i fgo_invAt) (list 'exp (list 'Lmpd (list 'Lmpd 'anr '(mpbid (La1i fgo_invAt) anll)) (list 'eord (list 'exp (list 'Lsyl 'orr (list 'fgl_fEx1 (list 'Lsyl 'anl (list 'Lsyl 'fgo_inLive (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orl (irt-app 'fgo_entryRel (g4 1) (g4 2) (g4 3) (g4 4) '(mpbid (Lsyl fgo_stepC (Lsyl (bi1i mSetEq) anr)) (Lsyl anr (Lsyl anl anl))))))))) (list 'iand '(mpbid (ws_reachCong anr (La1i mEqId)) (La1i (ax_mp ws_setSet ws_reachRefl))) (list 'mpbird '(Lsyl fgo_inS anr) (list 'anwl (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orl (irt-app 'fgo_entryRel (g4 1) (g4 2) (g4 3) (g4 4) '(mpbid (Lsyl fgo_stepC (Lsyl (bi1i mSetEq) anr)) (Lsyl anr (Lsyl anl anl))))))))))))) (list '!! 'sem_eexd 's0 (list 'exp (list 'Lmpd (irt-app 'fgo_stepIn (list 'Lsyl (irt-pj 4 1) '(Lsyl anr anl)) '(Lsyl anr anr) '(Lsyl anr (Lsyl anl anl))) (list 'eord '(exp (Lsyl orr (!! fgl_fEx1 aux1 (La1i ws_setSet) (iand (mpbird (ws_reachCong (La1i mEqId) anr) (Lsyl anl (Lsyl anr (Lsyl anl anl)))) (mpbird (Lsyl fgo_inS anr) (Lsyl anr anl)))))) '(exp (Lsyl orr (fgl_fEx1 (Lsyl anl (Lsyl fgo_inLive anr)) (iand (mpbird (ws_reachCong (La1i mEqId) anr) (anwl (Lmpd (Lsyl anl (Lsyl fgo_inLive anr)) (Lmpd (iand (Lsyl anr (Lsyl fgo_inLive (Lsyl anr (Lsyl anr anl)))) (La1i mEqId)) (Lsyl ws_reachNext (Lsyl anl (Lsyl anr anl))))))) (mpbird (Lsyl fgo_inS anr) (Lsyl anr anl)))))))))))))))))))))
		(theorem F fgo_wRetK ((M B Args K K2 class)) #"K = K2 -> (fe_wRet M B Args K <-> fe_wRet M B Args K2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (ws-cw '(fe_wRet M B Args K) 'K))))
		# Headline
		(define (fgo-h i) (irt-pj 7 i))
		(define fgo-hyp (irt-iands (fgo-h 1) (list 'Lsyl 'fg_hzMem (fgo-h 1)) (fgo-h 2) (fgo-h 3) (fgo-h 4)))
		(define fgo-ctx (irt-iands fgo-hyp (fgo-h 5) (fgo-h 6) (fgo-h 7)))
		(define fgo-okE (irt-app 'fg_okEntry fgo-hyp (fgo-h 5) (fgo-h 6) (fgo-h 7)))
		(define fgo-mem (list 'fe_reachInv '(mpbir fgo_invAt (La1i (ax_mp mEqId orl))) 'fgo_invCl))
		# Exit and jump of the same outcome: in context `(_ /\ exit) /\ (jc /\ _)`
		(define fgo-jcAbs '(sem_eexd (exp (sylc absurd (Lsyl fgo_exJ (Lsyl anr anl)) (Lsyl anl anr)))))
		(theorem F fgo_sim ((M B D Args class) (c w set))
			#"ws_valid M -> fg_deep M D -> fg_room M B D -> fg_bnd M -> fg_stk (ws_params (fe_fn M mz)) Args -> fe_world word_V (fe_prog M) B w -> fe_mentry M Args c w -> fe_simAll word_V M (fe_prog M) B Args c"
			(mm1-proof
				(let* ((u3 (lambda (p) (list 'Lsyl p '(Lsyl anl (Lsyl anl anl))))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21)
						(irt-expn 7
							(list 'iand
								(list '!! 'iald 'd (list 'exp (list 'Lmpd (list 'Lmpd (list 'Lsyl fgo-ctx 'anl) (list 'mpbid '(La1i fgo_invAt) (list 'Lsyl fgo-mem 'anr))) (list 'eord (list 'exp (list 'mpbird '(noteqd (Lsyl fgo_badC (Lsyl (bi1i mSetEq) anr))) (list 'Lsyl 'anl (list 'Lsyl fgo-okE 'anll)))) (list 'sem_eexd (list 'exp (list 'Lsyl 'anl (list 'sylc 'fgo_okIn (list 'Lsyl fgo-hyp 'anll) '(Lsyl anr anr)))))))))
								(list '!! 'iald 'd (list '!! 'iald 'o (list 'exp (list 'exp (list 'Lmpd (list 'Lmpd (list 'Lsyl fgo-ctx 'anll) (list 'mpbid '(La1i fgo_invAt) (list 'Lsyl fgo-mem '(Lsyl anr anl)))) (list 'eord (list 'exp (list 'iand (list 'exp (list 'Lmpd (list 'anwl (list 'Lmpd '(mpbid (Lsyl fgo_runC (Lsyl (bi1i mSetEq) anr)) (Lsyl anr anl)) (list 'Lsyl '(!! eal o) (list 'Lsyl 'anr (list 'Lsyl fgo-okE '(Lsyl anll anl)))))) (list 'eord fgo-jcAbs '(exp (Lsyl fgo_trapBoot (Lsyl anr anr)))))) (list 'exp (list 'Lmpd (list 'anwl (list 'Lmpd '(mpbid (Lsyl fgo_runC (Lsyl (bi1i mSetEq) anr)) (Lsyl anr anl)) (list 'Lsyl '(!! eal o) (list 'Lsyl 'anr (list 'Lsyl fgo-okE '(Lsyl anll anl)))))) (list 'eord fgo-jcAbs '(exp (sylc absurd (Lsyl fe_exitBits (Lsyl anl anr)) (Lsyl anr anl)))))))) (list 'sem_eexd (list 'exp (list 'iand (list 'exp (list 'Lmpd (list 'anwl (list 'Lmpd '(Lsyl anr anl) (list 'Lsyl '(!! eal o) (list 'Lsyl 'anr (list 'sylc 'fgo_okIn (list 'Lsyl fgo-hyp '(Lsyl anll anl)) '(Lsyl anr anr)))))) (list 'eord (list 'eord fgo-jcAbs (list 'impd (list 'exp (list 'sem_eexd (list 'exp (irt-app 'fgo_trap (u3 '(Lsyl anl anr)) (u3 '(Lsyl anr (Lsyl fgo_inLive (Lsyl anr anr)))) 'anr)))))) '(exp (sylc absurd (Lsyl fe_exitBits (Lsyl anr anl)) (Lsyl anl anr)))))) (list 'exp (list 'Lmpd (list 'anwl (list 'Lmpd '(Lsyl anr anl) (list 'Lsyl '(!! eal o) (list 'Lsyl 'anr (list 'sylc 'fgo_okIn (list 'Lsyl fgo-hyp '(Lsyl anll anl)) '(Lsyl anr anr)))))) (list 'eord (list 'eord fgo-jcAbs '(exp (sylc absurd (Lsyl fe_exitBits (Lsyl anl anr)) (Lsyl anr anl)))) (list 'impd (list 'exp (list '!! 'sem_eexd 'k0 (list '!! 'sem_eexd 'm0 (list 'exp (list 'fgl_fEx1 '(La1i ws_setSet) (list 'iand '(mpbird (Lsyl fgc_resK anr) (Lsyl anr (Lsyl anr anl))) (list 'mpbird '(Lsyl fgo_wRetK anr) (list 'anwl (irt-app 'fgo_ret (u3 '(Lsyl anl anr)) (u3 '(Lsyl anr (Lsyl fgo_inLive (Lsyl anr anr)))) '(Lsyl anl anr)))))))))))))))))))))))))))))))
