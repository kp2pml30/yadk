# Transpiled once from R3.1.3/fg/xre.mm1 at 53d8059; this is the source
(define-library (frontend wasm module xre)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend wasm module xreC) F) frontend/wasm/module/xreC:)
		(prefix (only (frontend wasm instr memWorld) F) frontend/wasm/instr/memWorld:)
		(only (frontend wasm module sCtlB) fgc-ne)
		(only (model yair irTyping) irt-app))
	(export F fgx-sim fgx-S)
	(begin
		(define F (unit "frontend/wasm/module/xre"))
		(import-unit F frontend/wasm/module/xreC:F)
		(import-unit F frontend/wasm/instr/memWorld:F)
		# Outcomes of the WASM runs of `f(1)` under budgets 8 and 7
		(theorem F fgx_prNe ((A B C D class)) #"~ A = B -> ~ ws_pr A C = ws_pr B D"
			'(con3 @ mEqTrd (La1i (ax_mp ws_fstPr Teqcom)) (mEqTrd (Lsyl ws_fstEq Lid) (La1i ws_fstPr))))
		(theorem F fgx_nlPr ((A B class)) #"pNat A -> ~ ws_live (ws_pr (ms A) B)"
			'(mtd (mtbird (La1i (ax_mp ws_fstPr Teqeq1)) pPeano1) (La1i anr)))
		(theorem F fgx_hi8 ()
			#"ws_steps ws_xMod ws_n8 ws_n15 (ws_boot ws_xMod ws_xArgs) (ws_ok ws_xSevenS ws_xMem)"
			'(mpbir (ax_mp ws_xBoot ws_stepsCongS) ws_xHighSteps))
		(theorem F fgx_lo7 () #"ws_steps ws_xMod ws_n7 ws_n7 (ws_boot ws_xMod ws_xArgs) (ws_budget ws_xMem)"
			'(mpbir (ax_mp ws_xBoot ws_stepsCongS) ws_xLowSteps))
		(theorem F fgx_ne21 () #"~ ms (ms mz) = ms mz"
			'(ax_mp (ax_mp (pSuccNat pZeroNat) fgc_neSuc) fgc_neSym))
		(theorem F fgx_ne31 () #"~ ms (ms (ms mz)) = ms mz"
			(list 'ax_mp (fgc-ne 1 3) 'fgc_neSym))
		(theorem F fgx_noTrap8 () #"~ fe_wTrap ws_xMod ws_n8 ws_xArgs"
			(mm1-proof
				(let*
					((tr
							(lambda (nl ne)
								(list 'mt (irt-app 'fgx_det 'Lid (list 'La1i nl) '(La1i fgx_hi8) '(La1i (ax_mp pZeroNat fgx_nlPr))) (list 'ax_mp ne 'fgx_prNe)))))
					(refine
						(list '!! 'nexi 'n
							(list '!! 'nexi 'm
								(list 'mpbir 'notor (list 'iani (tr '(ax_mp (pSuccNat pZeroNat) fgx_nlPr) 'fgx_ne21) (tr '(ax_mp (pSuccNat (pSuccNat pZeroNat)) fgx_nlPr) 'fgx_ne31)))))))))
		(theorem F fgx_ret8 ((k set)) #"fe_wRet ws_xMod ws_n8 ws_xArgs k -> k = ws_xSevenS"
			(mm1-proof
				(let*
					((e
							(irt-app 'fgx_det 'Lid '(La1i (ax_mp pZeroNat fgx_nlPr)) '(La1i fgx_hi8)
								'(La1i (ax_mp pZeroNat fgx_nlPr)))))
					(refine
						(list '!! 'eex 'n
							(list '!! 'eex 'm
								(list 'mEqTrd '(La1i (ax_mp (mEqTr (ws_fstEq ws_sndPr) ws_fstPr) Teqcom)) (list 'mEqTrd (list 'Lsyl 'ws_fstEq (list 'Lsyl 'ws_sndEq e)) '(La1i (mEqTr (ws_fstEq ws_sndPr) ws_fstPr))))))))))
		(theorem F fgx_noRet7 ((k set)) #"~ fe_wRet ws_xMod ws_n7 ws_xArgs k"
			(list '!! 'nexi 'n
				(list '!! 'nexi 'm
					(list 'mt
						(irt-app 'fgx_det 'Lid '(La1i (ax_mp pZeroNat fgx_nlPr)) '(La1i fgx_lo7)
							'(La1i (ax_mp (pSuccNat pZeroNat) fgx_nlPr)))
						'(ax_mp (ax_mp fgx_ne21 fgc_neSym) fgx_prNe)))))
		# The general simulation on `f(1)`, read in the program `fe_xProg`
		(define (fgx-sim room)
			(irt-app 'fe_simGen '(La1i ws_xValid) '(La1i fgx_deep) (list 'La1i room) '(La1i fgx_bnd)
				'(La1i fgx_stk) (list 'mpbird '(La1i (ax_mp fe_xProgEq fgx_worldP)) 'anl) 'anr))
		# In context `((f /\ reach) /\ run)`, `f` read in `fe_prog ws_xMod`: its conclusion
		(define fgx-S
			(let* ((meq '(ax_mp fe_xProgEq fgx_machP)))
				(list 'Lmpd (list 'mpbird (list 'La1i (list 'ax_mp meq 'fgx_runPc)) 'anr)
					(list 'Lmpd (list 'mpbird (list 'La1i (list 'ax_mp meq 'fgx_reachPc)) '(Lsyl anr anl))
						'(Lsyl anl anl)))))
		(theorem F fgx_resD ((M K class) (d d2 set)) #"d =s d2 -> (fe_res M K d <-> fe_res M K d2)"
			'(!! exeqd aux1 @ !! exeqd aux2 @ !! exeqd aux3 @ !! exeqd aux4 @ !! exeqd aux5 @ !! exeqd aux6 @ aneq1d bEqSet1))
		(theorem F fgx_all8 ((c w set) (bound d o set))
			#"fe_world word_V fe_xProg ws_n8 w -> fe_mentry ws_xMod ws_xArgs c w -> A. d A. o (yReach (ir_machine word_V fe_xProg) c d -> yRun (ir_machine word_V fe_xProg) d o -> ~ fe_exit word_V c1 o /\ (fe_exit word_V cz o -> fe_res ws_xMod ws_xSevenS d))"
			(list 'exp
				(list 'Lsyl
					(list 'alimi
						(list 'alimi
							(list 'exp (list 'exp (list 'iand (list 'mtd '(La1i fgx_noTrap8) (list 'Lsyl 'anl fgx-S)) (list 'syl6 '(!! eex k (mpbid (Lsyl fgc_resK (Lsyl fgx_ret8 anr)) anl)) (list 'Lsyl 'anr fgx-S)))))))
					(list 'Lsyl 'anr (fgx-sim 'fgx_room8)))))
		(theorem F fgx_all7 ((c w set) (bound d o set))
			#"fe_world word_V fe_xProg ws_n7 w -> fe_mentry ws_xMod ws_xArgs c w -> A. d A. o (yReach (ir_machine word_V fe_xProg) c d -> yRun (ir_machine word_V fe_xProg) d o -> ~ fe_exit word_V cz o)"
			(list 'exp
				(list 'Lsyl
					(list 'alimi
						(list 'alimi
							(list 'exp (list 'exp (list 'mtd '(La1i (!! nexi k (mt anr fgx_noRet7))) (list 'Lsyl 'anr fgx-S))))))
					(list 'Lsyl 'anr (fgx-sim 'fgx_room7)))))
		# The budget-eight replay is inhabited, including its initial heap
		(theorem F pub fe_xMemOut8Gen ((bound c w d o set))
			#"E. c E. w (fe_mworld word_V fe_xProg ws_n8 ws_xMod w /\ fe_mentry ws_xMod ws_xArgs c w /\ A. d A. o (yReach (ir_machine word_V fe_xProg) c d -> yRun (ir_machine word_V fe_xProg) d o -> ~ fe_exit word_V c1 o /\ (fe_exit word_V cz o -> fe_res ws_xMod ws_xSevenS d)))"
			'(ax_mp (fe_xMemWorld fes_w8) @ eximi @ eximi @ iand Lid @ sylc fgx_all8 anll anr))
		# Instances at given configurations and outcomes
		(theorem F fgx_specD8 ((bound d o set) (c d2 set))
			#"A. d A. o (yReach (ir_machine word_V fe_xProg) c d -> yRun (ir_machine word_V fe_xProg) d o -> ~ fe_exit word_V c1 o /\ (fe_exit word_V cz o -> fe_res ws_xMod ws_xSevenS d)) -> A. o (yReach (ir_machine word_V fe_xProg) c d2 -> yRun (ir_machine word_V fe_xProg) d2 o -> ~ fe_exit word_V c1 o /\ (fe_exit word_V cz o -> fe_res ws_xMod ws_xSevenS d2))"
			'(get @ bi1d @ aleqd @ imeqd reachCongR @ imeqd fgo_runC @ aneqd biidd @ imeqd biidd fgx_resD))
		(theorem F fgx_spec8 ((bound o set) (c a o2 set))
			#"A. o (yReach (ir_machine word_V fe_xProg) c a -> yRun (ir_machine word_V fe_xProg) a o -> ~ fe_exit word_V c1 o /\ (fe_exit word_V cz o -> fe_res ws_xMod ws_xSevenS a)) -> yReach (ir_machine word_V fe_xProg) c a -> yRun (ir_machine word_V fe_xProg) a o2 -> ~ fe_exit word_V c1 o2 /\ (fe_exit word_V cz o2 -> fe_res ws_xMod ws_xSevenS a)"
			'(get @ bi1d @ imeqd biidd @ imeqd runCongO @ aneqd (noteqd fes_exitCongO)
				(imeqd fes_exitCongO biidd)))
		(theorem F fgx_specD7 ((bound d o set) (c d2 set))
			#"A. d A. o (yReach (ir_machine word_V fe_xProg) c d -> yRun (ir_machine word_V fe_xProg) d o -> ~ fe_exit word_V cz o) -> A. o (yReach (ir_machine word_V fe_xProg) c d2 -> yRun (ir_machine word_V fe_xProg) d2 o -> ~ fe_exit word_V cz o)"
			'(get @ bi1d @ aleqd @ imeqd reachCongR @ imeqd fgo_runC biidd))
		(theorem F fgx_spec7 ((bound o set) (c a o2 set))
			#"A. o (yReach (ir_machine word_V fe_xProg) c a -> yRun (ir_machine word_V fe_xProg) a o -> ~ fe_exit word_V cz o) -> yReach (ir_machine word_V fe_xProg) c a -> yRun (ir_machine word_V fe_xProg) a o2 -> ~ fe_exit word_V cz o2"
			'(get @ bi1d @ imeqd biidd @ imeqd runCongO @ noteqd fes_exitCongO))
		# R3.1.1's `fe_xOut8` / `fe_xOut7`, now from the general simulation
		(theorem F pub fe_xOut8Gen ((c w d o set))
			#"fe_world word_V fe_xProg ws_n8 w -> fe_mentry ws_xMod ws_xArgs c w -> yReach (ir_machine word_V fe_xProg) c d -> yRun (ir_machine word_V fe_xProg) d o -> ~ fe_exit word_V c1 o /\ (fe_exit word_V cz o -> fe_res ws_xMod ws_xSevenS d)"
			'(syl6 (Lsyl (!! fgx_spec8 y) (!! fgx_specD8 x y)) (!! fgx_all8 x y)))
		(theorem F pub fe_xOut7Gen ((c w d o set))
			#"fe_world word_V fe_xProg ws_n7 w -> fe_mentry ws_xMod ws_xArgs c w -> yReach (ir_machine word_V fe_xProg) c d -> yRun (ir_machine word_V fe_xProg) d o -> ~ fe_exit word_V cz o"
			'(syl6 (Lsyl (!! fgx_spec7 y) (!! fgx_specD7 x y)) (!! fgx_all7 x y)))))
