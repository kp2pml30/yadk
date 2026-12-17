# Transpiled once from R3.4b/fxDeny.mm1 at d09142bf0df9; this is the source
(define-library (R3.4b fxDeny)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4b fxCall) F) R3.4b/fxCall:)
		(only (R3.1.1 stage R2.3.2b yair sumDen) nth)
		(only (R3.2.3 x xsLib) xs-ev xs-pf xs-pf-2)
		(only (R3.4b fxRet) r34x-path))
	(export F)
	(begin
		(define F (unit "R3.4b/fxDeny"))
		(import-unit F R3.4b/fxCall:F)
		# A call whose cost exceeds the budget left traps with the budget outcome
		(theorem F r34x_denyStep
			((M B I R V L F U Mem Bd class)
				(hf #"ws_at (ws_funcs M) I = ws_func bytes_empty bytes_empty bytes_empty Bd mz")
				(hb #"~ ws_le (pAdd U (ms (ms mz))) B"))
			#"ws_next M B (ws_run (ws_cons (ws_inst ws_tCall I) R) bytes_empty V L F U Mem) = ws_budget Mem"
			'(mEqTr (ws_doCall ws_runLive ws_getCode)
				(ws_ruleCallBudget hf (mpbir (ws_leCong ws_lenEmpty ws_lenEmpty) (ordLtSuccSelf pZeroNat))
					(mtbir (ws_leCong (pAddEq mEqId r34x_cost) mEqId) hb))))
		# A run of `N` steps from boot to the budget trap
		(theorem F r34x_trapOf
			((M B Args S Mem N class) (hb #"ws_boot M Args = S") (sm #"ws_isSet Mem") (sn #"pNat N")
				(h #"ws_steps M B N S (ws_budget Mem)"))
			#"fe_wTrap M B Args"
			'(ax_mp (xi_natSet sn) @ !! eximi n @ mpi sm @ !! eximd m @ exp @ Lsyl orl @ mpbird
				(bitrd (Lsyl r34x_stepsK anl) (Lsyl r34x_stepsT (sylc ws_prEq (La1i mEqId) anr)))
				(La1i (mpbir (ws_stepsCongS hb) h))))
		# Fixture 4: the module of fixture 3 under budget 2: the host call of function 0 uses 2, the call of function 1 would
		# need 4
		(theorem F r34x_dE2 () #"ws_next r34x_cMod u2 r34x_c1 = ws_budget r34x_cMem"
			(mm1-proof
				(tac-bind (xs-ev '(pAdd (ms (ms (mz))) (ms (ms (mz)))))
					(lambda (e4)
						(tac-bind (xs-ev '(ms (u2)))
							(lambda (e3)
								(xs-pf (list 'r34x_denyStep 'r34x_cF1 (list 'mtbir (list 'word_ltCongL (nth 1 e4)) (list 'mtbir (list 'ordLtCongR (nth 1 e3)) (list 'xs_asym '(CNAT (Tb1 (u1))) '(CLT (Tb1 (u1)) 4))))))))))))
		(theorem F r34x_dSteps () #"ws_steps r34x_cMod u2 (ms (ms mz)) r34x_c0 (ws_budget r34x_cMem)"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (xs-pf-2 '(CLT (pAdd (mz) (ms (ms (mz)))) 3)) (lambda (%u1) (tac-return `((r34x_cE1 ,%u1) r34x_dE2))))
								(lambda (%v2) (r34x-path '(r34x_cMem r34x_memS) '(r34x_c0) %v2 '((r34x_c1) (ws_budget (r34x_cMem))))))
							(lambda (%v3) (mm1-refine %v3))) mm1-refine-value))))
		# WASM traps on the budget under budget 2
		(theorem F pub r34x_dTrap () #"fe_wTrap r34x_cMod u2 bytes_empty"
			'(r34x_trapOf r34x_bootE r34x_memS (pSuccNat (pSuccNat pZeroNat)) r34x_dSteps))
		(theorem F pub r34x_denyInput () #"r34b_input r34x_cMod bytes_empty u2 (Tb1 u1)"
			(mm1-proof
				(xs-pf
					'(r34x_cInput (CNAT (u2)) (CLT (pMul (ms (mz)) (u2)) 18446744073709551616)
						(CLT (pAdd (u2) (ms (ms (mz)))) 18446744073709551616)))))
		(theorem F pub r34x_denyCap () #"r34b_cap r34x_cMod u2 (Tb1 u1)"
			(mm1-proof (xs-pf '(r34x_capOf r34x_cDepth r34x_pw3 (CLT (u2) 8) (CLT (pMul (ms (mz)) (u2)) 8)))))
		(theorem F r34x_denyG ((p r bit set))
			#"p = x_entry /\ r = mz /\ bit = u1 -> bkB_nativeExit (r34b_y r34x_cMod bytes_empty u2 (Tb1 u1)) p r bit"
			(with-dummies (aux1)
				'(Lmpd anl
					(Lmpd (Lsyl orr (iand anr (La1i r34x_dTrap)))
						(La1i (r34x_exitOf r34x_denyInput r34x_denyCap))))))
		# Fixture 4 (budget denial): from the loaded start the image of the calling module under a budget too small for the
		# inner call exits with status 1 and no event
		(theorem F pub r34x_deny ((bound p r bit set))
			#"E. p E. r E. bit ((p = x_entry /\ r = mz /\ bit = u1) /\ bkB_nativeExit (r34b_y r34x_cMod bytes_empty u2 (Tb1 u1)) p r bit)"
			'(r34x_closedOf (xi_natSet tu1) r34x_denyG))))
