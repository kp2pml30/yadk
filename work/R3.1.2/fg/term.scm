# Transpiled once from R3.1.2/fg/term.mm1 at 2b1af38; this is the source
(define-library (R3.1.2 fg term)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.2 fg termB) F) R3.1.2/fg/termB:)
		(prefix (only (R3.1.2 fg bnd) F) R3.1.2/fg/bnd:)
		(rename (only (R3.1.2 fg rules) top-cc) (top-cc ws-cc))
		(only (R3.2.2 stage R2.3.2b yair irTyping) irt-app irt-pj irt-up))
	(export F)
	(begin
		(define F (unit "R3.1.2/fg/term"))
		(import-unit F R3.1.2/fg/termB:F)
		(import-unit F R3.1.2/fg/bnd:F)
		(theorem F fgt_okMem ((K A A2 class)) #"A = A2 -> ws_ok K A = ws_ok K A2"
			(mm1-proof (tac-bind (ws-cc '(ws_ok K A) 'A) (lambda (%v1) (fresh %v1)))))
		(theorem F fgt_budMem ((A A2 class)) #"A = A2 -> ws_budget A = ws_budget A2"
			(mm1-proof (tac-bind (ws-cc '(ws_budget A) 'A) (lambda (%v2) (fresh %v2)))))
		(theorem F fgt_bndMem ((A A2 class)) #"A = A2 -> ws_bounds A = ws_bounds A2"
			(mm1-proof (tac-bind (ws-cc '(ws_bounds A) 'A) (lambda (%v3) (fresh %v3)))))
		(theorem F fgt_okEx ((K X class) (m set) (bound n set)) #"X = ws_ok K m -> E. n X = ws_ok K n"
			(fresh '(fgl_fEx1 (La1i ws_setSet) @ mEqTrd anl (Lsyl fgt_okMem (Lsyl Teqcom anr)))))
		(theorem F fgt_budEx ((X class) (m set) (bound n set))
			#"X = ws_budget m -> E. n (X = ws_budget n \/ X = ws_bounds n)"
			(fresh '(fgl_fEx1 (La1i ws_setSet) @ Lsyl orl @ mEqTrd anl (Lsyl fgt_budMem (Lsyl Teqcom anr)))))
		(theorem F fgt_bndEx ((X class) (m set) (bound n set))
			#"X = ws_bounds m -> E. n (X = ws_budget n \/ X = ws_bounds n)"
			(fresh '(fgl_fEx1 (La1i ws_setSet) @ Lsyl orr @ mEqTrd anl (Lsyl fgt_bndMem (Lsyl Teqcom anr)))))
		# Source progress (R3.4b B1.F): a valid memory-free module with typed arguments and budget room, started at the host
		# entry, whose WASM run returns `R` (bit 0) or traps (bit 1) under budget `B`, reaches a YAIR configuration `c` with an
		# outcome `o` exiting with that bit; on a return `c` holds `R`
		(theorem F pub fe_termGen ((M B H Args R class) (c0 w bit set) (bound c o set))
			#"ws_valid M -> fe_noMem M -> fg_deep M H -> fg_room M B H -> fg_stk (ws_params (fe_fn M mz)) Args -> fe_world word_V (fe_prog M) B w -> fe_entry M Args c0 w -> (bit = mz /\ fe_wRet M B Args R) \/ (bit = u1 /\ fe_wTrap M B Args) -> E. c E. o ((yReach (ir_machine word_V (fe_prog M)) c0 c /\ yRun (ir_machine word_V (fe_prog M)) c o /\ yExit word_V o bit) /\ (bit = mz -> fe_res M R c))"
			(mm1-proof
				(let*
					((hyp
							(lambda (k)
								(irt-up k (list 'iand (list 'iand (list 'iand (list 'iand (irt-pj 8 1) (irt-pj 8 2)) (irt-pj 8 3)) (irt-pj 8 4)) (list 'Lsyl 'fg_bndAll (irt-pj 8 1))))))
						(p (lambda (i k) (irt-up k (irt-pj 8 i)))))
					(let*
						((ent
								(lambda (k end) (irt-app 'fgt_entry (hyp k) (p 5 k) (p 6 k) (p 7 k) '(Lsyl ws_stepsIter anr) '(Lsyl ws_stepsNat anr) end))))
						(fresh
							`(exp
								(exp (exp (exp (exp (exp (exp (Lmpd ,(irt-pj 8 8) (eord (exp (Lmpd (Lsyl anr anr) (Lsyl (!! sem_eexd n (!! sem_eexd m (exp ,(ent 2 '(Lsyl orl (iand (Lsyl anr anl) (Lsyl fgt_okEx (La1i mEqId)))))))) (iand anl (Lsyl anl anr))))) (exp (Lmpd (Lsyl anr anr) (Lsyl (!! sem_eexd n (!! sem_eexd m (exp (Lmpd anr (eord (exp ,(ent 3 '(Lsyl orr (iand (Lsyl anr (Lsyl anl anl)) (Lsyl fgt_budEx (La1i mEqId)))))) (exp ,(ent 3 '(Lsyl orr (iand (Lsyl anr (Lsyl anl anl)) (Lsyl fgt_bndEx (La1i mEqId))))))))))) (iand anl (Lsyl anl anr)))))))))))))))))))))
