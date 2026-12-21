# Transpiled once from R3.1.3/stage/R3.1.2/fg/termA.mm1 at 53d8059; this is the source
(define-library (frontend wasm module termA)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend wasm module top) F) frontend/wasm/module/top:)
		(rename (only (frontend wasm tactic rules) top-cw) (top-cw ws-cw))
		(only (model wasm run step) ws-ne)
		(only (model yair irTyping) irt-app irt-pj))
	(export F)
	(begin
		(define F (unit "frontend/wasm/module/termA"))
		(import-unit F frontend/wasm/module/top:F)
		# Source progress, WASM side: exits, terminal states, the fixed point after a terminal state, exit leaves
		# A reachable configuration has an outcome exiting with `bit`, holding results `R` when the bit is 0
		(def F local fgt_goal ((M R class) (c0 bit set) (dummy c o set)) wff
			#"E. c E. o ((yReach (ir_machine word_V (fe_prog M)) c0 c /\ yRun (ir_machine word_V (fe_prog M)) c o /\ yExit word_V o bit) /\ (bit = mz -> fe_res M R c))")
		# `T` is the WASM outcome named by `bit`: a return of `R` for 0, a trap for 1
		(def F local fgt_end ((R T class) (bit set) (dummy m set)) wff
			#"(bit = mz /\ E. m T = ws_ok R m) \/ (bit = u1 /\ E. m (T = ws_budget m \/ T = ws_bounds m))")
		(theorem F fgt_upC ((a b u set)) #"a =s b -> (upair a a u <-> upair b b u)"
			'(!! aleqd z @ bieq2d @ oreqd eqeq2 eqeq2))
		(theorem F fgt_yXC ((o r s set)) #"r =s s -> (yX o r <-> yX o s)"
			'(!! exeqd w @ aneq2d @ !! exeqd t @ aneq1d fgt_upC))
		(theorem F fgt_u1c1 () #"u1 = c1"
			'(Teqtr Tb10 (Teqcom fe_c1Ms)))
		(theorem F fgt_u1Ne () #"~ u1 = mz"
			'(mt (Teqtr3 Tb10) (pPeano1 pZeroNat)))
		(theorem F fgt_exit1 ((o bit set)) #"bit = u1 -> fe_exit word_V c1 o -> yExit word_V o bit"
			(mm1-proof
				(let*
					((hb '(mEqTrd (Lsyl anl anl) (La1i fgt_u1c1)))
						(hr '(Lsyl (bi1i fer_num1u) (Lsyl anl anr))))
					(refine
						`(exp
							(Lmpd anr
								(!! sem_eexd aux1 (exp (Lsyl orl (Lsyl orl (iand (Lsyl (bi2i fer_num1u) ,hb) (mpbid (Lsyl fgt_yXC (Lsyl (bi1i mSetEq) (sylc Teqtr4 ,hr ,hb))) (Lsyl anr anr)))))))))))))
		(theorem F fgt_exit0 ((o bit set)) #"bit = mz -> fe_exit word_V cz o -> yExit word_V o bit"
			(mm1-proof
				(let*
					((hb '(mEqTrd (Lsyl anl anl) (La1i mEqId))) (hr '(Lsyl (bi1i fer_num1z) (Lsyl anl anr))))
					(refine
						`(exp
							(Lmpd anr
								(!! sem_eexd aux1 (exp (Lsyl orl (Lsyl orr (iand (Lsyl (bi2i fer_num1z) ,hb) (mpbid (Lsyl fgt_yXC (Lsyl (bi1i mSetEq) (sylc Teqtr4 ,hr ,hb))) (Lsyl anr anr)))))))))))))
		# Iterates of `ws_next` stay at a terminal state
		(theorem F fgt_iterK ((M B K K2 S T class)) #"K = K2 -> (ws_iter M B K S T <-> ws_iter M B K2 S T)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (ws-cw '(ws_iter M B K S T) 'K))))
		(theorem F fgt_iterT ((M B K S T T2 class)) #"T = T2 -> (ws_iter M B K S T <-> ws_iter M B K S T2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (ws-cw '(ws_iter M B K S T) 'T))))
		(theorem F fgt_iterAddK ((M B K N N2 S T class))
			#"N = N2 -> (ws_iter M B (pAdd K N) S T <-> ws_iter M B (pAdd K N2) S T)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (ws-cw '(ws_iter M B (pAdd K N) S T) 'N))))
		(theorem F fgt_liveC ((A B class)) #"A = B -> (ws_live A <-> ws_live B)"
			(mm1-proof (ws-cw '(ws_live A) 'A)))
		(theorem F fgt_setC ((A B class)) #"A = B -> (ws_isSet A <-> ws_isSet B)"
			(mm1-proof (mm1-with-dummies (aux1) (ws-cw '(ws_isSet A) 'A))))
		(theorem F fgt_iterSet ((M B K S T class)) #"ws_iter M B K S T -> ws_isSet T"
			`(!! eex aux1 @ eex @ !! eex aux2 @ Lsyl (!! iex t) ,(irt-pj 5 2)))
		(theorem F fgt_fix ((M B S X K J class))
			#"~ ws_live X -> pNat K -> ws_iter M B K S X -> pNat J -> ws_iter M B (pAdd K J) S X"
			(mm1-proof
				(let*
					((nl `(Lsyl ,(irt-pj 3 1) anll)) (pK `(Lsyl ,(irt-pj 3 2) anll))
						(it `(Lsyl ,(irt-pj 3 3) anll)))
					(let* ((hnx (list 'Lsyl 'ws_ifF nl)))
						(refine
							`(exp
								(exp (!! interpIndD aux1 aux2 fgt_iterAddK fgt_iterAddK fgt_iterAddK fgt_iterAddK (mpbird (Lsyl fgt_iterK (Dadd02 ,(irt-pj 3 2))) ,(irt-pj 3 3)) (exp (mpbird (bitrd (Lsyl fgt_iterK (DaddS2 ,pK (Lsyl anr anl))) (Lsyl fgt_iterT (opsSym ,hnx))) (sylc ws_iterSucc anr (mpbird (Lsyl fgt_setC ,hnx) (Lsyl fgt_iterSet ,it)))))))))))))
		(theorem F fgt_tEq ((M B S X T K J class))
			#"~ ws_live X -> pNat K -> ws_iter M B K S X -> pNat J -> ws_iter M B (pAdd K J) S T -> T = X"
			`(exp @ exp @ exp @ exp @ sylc ws_iterUnique ,(irt-pj 5 5)
				,(irt-app 'fgt_fix (irt-pj 5 1) (irt-pj 5 2) (irt-pj 5 3) (irt-pj 5 4))))
		# Terminal outcomes: none is live, a return is no trap, returns agree on their results
		(theorem F fgt_okBounds ((K Mem V class)) #"~ ws_ok K Mem = ws_bounds V"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(mm1-refine
							(list 'mt '(mEqTrd (mEqTrd (La1i (Teqcom ws_fstPr)) ws_fstEq) (La1i ws_fstPr))
								(list 'mt 'Teqcom (ws-ne 3 1)))) mm1-refine-value))))
		(theorem F fgt_okInj ((K Mem K2 Mem2 class)) #"ws_ok K Mem = ws_ok K2 Mem2 -> K = K2"
			'(Lsyl anl @ Lsyl ws_prInj @ Lsyl anr ws_prInj))
		(theorem F fgt_okTrap ((T K Mem class) (bound m set))
			#"T = ws_ok K Mem -> ~ E. m (T = ws_budget m \/ T = ws_bounds m)"
			'(nexd @ sem_orN (mtd (La1i ws_outcomesDistinct) @ exp @ sylc Teqtr3 anl anr)
				(mtd (La1i fgt_okBounds) @ exp @ sylc Teqtr3 anl anr)))
		(theorem F fgt_termNL ((X class) (bound m set))
			#"E. m (X = ws_budget m \/ X = ws_bounds m) -> ~ ws_live X"
			'(eex @ eori (mpbird (noteqd fgt_liveC) (La1i ws_budgetNotLive))
				(mpbird (noteqd fgt_liveC) (La1i ws_boundsNotLive))))
		(theorem F fgt_termSet ((X class) (bound m set))
			#"E. m (X = ws_budget m \/ X = ws_bounds m) -> ws_isSet X"
			'(eex @ eori
				(mpbird (Lsyl fgt_setC Lid)
					(La1i (ws_prSet (ws_natSet (pSuccNat (pSuccNat pZeroNat))) ws_setSet)))
				(mpbird (Lsyl fgt_setC Lid)
					(La1i (ws_prSet (ws_natSet (pSuccNat (pSuccNat (pSuccNat pZeroNat)))) ws_setSet)))))
		(theorem F fgt_endNL ((R T class) (bit set)) #"fgt_end R T bit -> ~ ws_live T"
			'(eori (Lsyl (!! eex aux1 @ mpbird (noteqd fgt_liveC) (La1i ws_okNotLive)) anr) (Lsyl fgt_termNL anr)))
		# The outcome after a state at index `K` ends the given run: it is `T`
		(theorem F fgt_atEnd ((M B Sb S K J N T class))
			#"~ ws_live (ws_next M B S) -> ws_isSet (ws_next M B S) -> pNat K -> ws_iter M B K Sb S -> pNat J -> pAdd K (ms J) = N -> ws_iter M B N Sb T -> T = ws_next M B S"
			(mm1-proof
				(let* ((p (lambda (i) (irt-pj 7 i))))
					(refine
						`(exp
							(exp
								(exp (exp (exp (exp ,(irt-app 'fgt_tEq (p 1) (list 'Lsyl 'pSuccNat (p 3)) (list 'sylc 'ws_iterSucc (p 4) (p 2)) (p 5) (list 'mpbird (list 'Lsyl 'fgt_iterK (list 'mEqTrd (list 'DaddS1 (p 3) (p 5)) (list 'mEqTrd (list 'opsSym (list 'DaddS2 (p 3) (p 5))) (p 6)))) (p 7)))))))))))))
		# Exit leaves: a trap exit when the successor traps, a return exit when it returns
		(theorem F fgt_leaf1 ((M B R Sb S K J N T class) (c0 bit set) (bound c o m set))
			#"pNat K -> ws_iter M B K Sb S -> pNat J -> pAdd K (ms J) = N -> ws_iter M B N Sb T -> fgt_end R T bit -> E. m (ws_next M B S = ws_budget m \/ ws_next M B S = ws_bounds m) -> yReach (ir_machine word_V (fe_prog M)) c0 c -> yRun (ir_machine word_V (fe_prog M)) c o -> fe_exit word_V c1 o -> fgt_goal M R c0 bit"
			(mm1-proof
				(let* ((p (lambda (i) (irt-pj 10 i))))
					(let*
						((tX
								(irt-app 'fgt_atEnd (list 'Lsyl 'fgt_termNL (p 7)) (list 'Lsyl 'fgt_termSet (p 7)) (p 1) (p 2) (p 3) (p 4) (p 5))))
						(refine
							`(exp
								(exp (exp (exp (exp (exp (exp (exp (exp (Lmpd ,(p 6) (eord (exp (Lmpd (Lsyl anr anr) (Lsyl (!! sem_eexd aux1 (exp (sylc absurd (Lsyl fgt_okTrap (sylc Teqtr3 (Lsyl ,tX anl) anr)) (Lsyl ,(p 7) anl)))) anl))) (exp (Lsyl (!! iex c) (Lsyl (!! iex o) (iand (iand (iand (Lsyl ,(p 8) anl) (Lsyl ,(p 9) anl)) (sylc fgt_exit1 (Lsyl anl anr) (Lsyl ,(p 10) anl))) (exp (sylc absurd (La1i fgt_u1Ne) (sylc Teqtr3 (Lsyl anl (Lsyl anr anl)) anr)))))))))))))))))))))))
		(theorem F fgt_leaf0 ((M B R Sb S K J N T class) (c0 bit set) (bound c o k m set))
			#"pNat K -> ws_iter M B K Sb S -> pNat J -> pAdd K (ms J) = N -> ws_iter M B N Sb T -> fgt_end R T bit -> ws_next M B S = ws_ok k m -> fe_res M k c -> yReach (ir_machine word_V (fe_prog M)) c0 c -> yRun (ir_machine word_V (fe_prog M)) c o -> fe_exit word_V cz o -> fgt_goal M R c0 bit"
			(mm1-proof
				(let* ((p (lambda (i) (irt-pj 11 i))))
					(let*
						((tX
								(irt-app 'fgt_atEnd (list 'mpbird (list 'noteqd (list 'Lsyl 'fgt_liveC (p 7))) '(La1i ws_okNotLive)) (list 'mpbird (list 'Lsyl 'fgt_setC (p 7)) '(La1i (ws_prSet (ws_natSet (pSuccNat pZeroNat)) (ws_prSet ws_setSet ws_setSet)))) (p 1) (p 2) (p 3) (p 4) (p 5))))
						(refine
							`(exp
								(exp (exp (exp (exp (exp (exp (exp (exp (exp (Lmpd ,(p 6) (eord (exp (Lmpd (Lsyl anr anr) (Lsyl (!! sem_eexd aux1 (exp (Lsyl (!! iex c) (Lsyl (!! iex o) (iand (iand (iand (Lsyl ,(p 9) (Lsyl anl anl)) (Lsyl ,(p 10) (Lsyl anl anl))) (sylc fgt_exit0 (Lsyl anr anl) (Lsyl ,(p 11) (Lsyl anl anl)))) (a1d (mpbird (Lsyl fgc_resK (Lsyl fgt_okInj (mEqTrd (sylc Teqtr3 anr (Lsyl ,tX (Lsyl anl anl))) (Lsyl ,(p 7) (Lsyl anl anl))))) (Lsyl ,(p 8) (Lsyl anl anl))))))))) (iand anl (Lsyl anl anr))))) (exp (sylc absurd (Lsyl fgt_okTrap (mEqTrd (Lsyl ,tX anl) (Lsyl ,(p 7) anl))) (Lsyl anr anr))))))))))))))))))))))
