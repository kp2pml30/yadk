# From the simulation to the traces of the file
(define-library (backend wasm proof sound)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth named same)
		(only (bootstrap sx lib context) tr)
		(only (backend wasm proof exports) export-sets)
		(only (backend wasm proof tac) set-of)
		(prefix (only (backend wasm proof layout) F) backend/wasm/proof/layout:)
		(prefix (only (backend wasm proof file) F) backend/wasm/proof/file:)
		(prefix (only (backend wasm proof one-module) F) backend/wasm/proof/one-module:)
		(prefix (only (backend amd64-baseline proof sound) F) backend/amd64-baseline/proof/sound:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/sound"))
		(import-unit F backend/wasm/proof/layout:F)
		(import-unit F backend/wasm/proof/file:F)
		(import-unit F backend/wasm/proof/one-module:F)
		(import-unit F backend/amd64-baseline/proof/sound:F)
		(define (s . xs) (string-concatenate xs))

		# -- The file is of 1 module, which is a set and has a start

		(theorem F bwd_setC ((A B class)) "A = B -> (ws_isSet A <-> ws_isSet B)" (proof (by congr)))
		(theorem F bwd_commandSet ((M class) (bound y f t m g e d x s k j i v set)) "wasip1_command M -> ws_isSet M"
			`(Lsyl ,(foldr (λ (v p) `(!! eex ,v ,p))
				`(mpbird (Lsyl bwd_setC ,(pth 'anl 'anl 'anl 'anl)) (La1i ,(fold (λ (p _) `(xSetP xSetS ,p)) 'xSetS (iota 0 1 8)))) '(y f t m g e d x s k j i v)) anr))
		(define boot-set `(xSetP ,(set-of 'u2) (xSetP (xSetP (xSetN pZeroNat) (xSetP ,(cadr (cadr export-sets)) (xSetN pZeroNat))) (xSetN pZeroNat))))
		(theorem F bwd_commandHas ((M class)) #"wasip1_command M -> (wasm32_valid M /\ w32_linked M wp1_offers) /\ w32_requestOk M wp1_request" (named 'anl))
		(theorem F bwd_startSome ((M class) (bound a t q v s set)) "wasip1_command M -> E. a a ec. wasip1_starts M"
			`(!! xPut a ,boot-set (Lsyl
				(bi2i (!! mBeta q (aneq1d (!! exeqd t (aneq1d (Lsyl Teqeq2 (bi2i mSetEq))))))) (iand
				(!! xPut t ,boot-set (iand (mEqTrd anr (opsSym anlr)) (Lsyl (bi2i (!! mBeta v (aneq1d (aneq1d (aneq1d (Lsyl Teqeq1 (bi2i mSetEq)))))))
					(iand (iand (iand anr ,(pth (up 2) 'bwd_commandHas 'anl 'anl)) ,(pth (up 2) 'bwd_commandHas 'anl 'anr)) ,(pth (up 2) 'bwd_commandHas 'anr)))))
				anl))))
		(theorem F bwd_moduleTraceC ((M N class) (h set)) "M = N -> (h ec. wasip1_traces M <-> h ec. wasip1_traces N)" (proof (by congr)))
		(theorem F bwd_moduleFileC ((O M N class)) "M = N -> (wb_module O M <-> wb_module O N)" (proof (by congr)))
		(theorem F bwd_fileAt ((O class) (h set) (bound i m set)) #"h ec. wasm_traces O <-> E. m (wb_module O m /\ h ec. wasip1_traces m)" '(!! mBeta i (!! exeqd m (aneq2d xClel))))
		(theorem F bwd_fileTraces ((O M class) (h set)) #"ws_isSet M /\ wb_module O M -> (h ec. wasm_traces O <-> h ec. wasip1_traces M)"
			(let ((the-file '(mpbird (Lsyl bwd_moduleFileC anr) (Lsyl anr anl))) (is (tr 'anr (pth (up 2) 'anr))))
				(named `(!! opsUse n anl (ibid
					(exp (Lmpd (Lsyl (bi1i (!! bwd_fileAt i m)) anr) (!! opsElim m (exp
						(mpbid (Lsyl bwd_moduleTraceC (mEqTrd (Lsyl wb_moduleOnce (iand (Lsyl anl anr) (Lsyl ,the-file ,(up 2)))) (Lsyl anr ,(up 2)))) (Lsyl anr anr))))))
					(exp (Lsyl (bi2i (!! bwd_fileAt i m)) (!! xPut m (! xSetS n)
						(iand (mpbird (Lsyl bwd_moduleFileC ,is) ,(pth (up 2) 'anl 'anr)) (mpbird (Lsyl bwd_moduleTraceC ,is) (Lsyl anr anl)))))))))))

		# -- The simulation

		(def F bwd_simOk ((M P F class) (dummy a b set)) wff
			#"A. a A. b (pr a b e. bwd_rel P F -> a = mz \/ bwd_stepOk M P F a b) /\ A. a (a ec. wasip1_starts (bwd_module M F) -> E. b (b ec. yb_start (sxd_prog P) /\ abp_simAhead (bwd_steps M F) (bwd_bottom P) (bwd_rel P F) a b))")
		(theorem F bwd_simStep ((M P F class) (bound a b set)) #"bwd_simOk M P F -> pr a b e. bwd_rel P F -> a = mz \/ bwd_stepOk M P F a b" (named '(Lsyl (!! eal b) (Lsyl (!! eal a) anl))))
		(theorem F bwd_simStart ((M P F class) (bound a b set))
			#"bwd_simOk M P F -> a ec. wasip1_starts (bwd_module M F) -> E. b (b ec. yb_start (sxd_prog P) /\ abp_simAhead (bwd_steps M F) (bwd_bottom P) (bwd_rel P F) a b)"
			(named '(Lsyl (!! eal a) anr)))
		(theorem F bwd_stepStuck ((M P F class) (a b set)) "bwd_stepOk M P F a b -> run_ub (bwd_steps M F) a -> run_ub (bwd_bottom P) b" (named 'anl))
		(theorem F bwd_stepDo ((M P F class) (a b set) (bound e c d set))
			(s "bwd_stepOk M P F a b -> pr a (pr e c) e. bwd_steps M F -> "
				#"(e = mz /\ pr c b e. bwd_rel P F \/ E. d (pr b (pr e d) e. bwd_bottom P /\ abp_simAhead (bwd_steps M F) (bwd_bottom P) (bwd_rel P F) c d)) \/ run_ub (bwd_bottom P) b")
			'(Lsyl (!! eal c) (Lsyl (!! eal e) anr)))
		(theorem F bwd_endStuck ((S class) (a set) (Q wff)) #"a = mz /\ run_ub S a -> Q" (named '(sylc absurd (Lsyl anl (Lsyl (bi1i (!! abj_ubIs p)) anr)) anl)))
		(theorem F bwd_endNo ((M F class) (a e c set) (Q wff)) #"a = mz /\ pr a (pr e c) e. bwd_steps M F -> Q" '(sylc absurd (Lsyl anl (Lsyl bwd_stepsE anr)) anl))
		(theorem F bwd_core ((M P F class))
			#"wasip1_command (bwd_module M F) /\ bwd_simOk M P F -> refines (wasip1_traces (bwd_module M F)) (traces (yb_start (sxd_prog P)) (bwd_bottom P))"
			(let ((by-step (λ (end step) `(exp (exp (Lmpd (Lmpd (Lsyl anr anl) (Lsyl (!! bwd_simStep a b) (Lsyl anr ,(up 2)))) (eord (exp (Lsyl ,end (iand anr (Lsyl anr anl)))) (exp (Lmpd (Lsyl anr anl) (Lsyl ,step anr))))))))))
				(named `(!! bwd_aheadRefines a b c d e (a1d (Lsyl (!! bwd_startSome a t q v s) anl)) (Lsyl (!! bwd_simStart a b) anr)
					,(by-step 'bwd_endStuck 'bwd_stepStuck) ,(by-step 'bwd_endNo '(!! bwd_stepDo e c d))))))

		# -- The file of a program

		(define given #"(bwd_ofImage M P F /\ bw_image P = sx_Some O)")
		(theorem F bwd_fileOf ((M P F O class)) (s given #" -> (sx_isNat M /\ sx_isList sxt_WFunc F) /\ bw_file M F = sx_Some O")
			(named `(iand (Lsyl (Lsyl anl bwd_imageTyped) anl) (mpbird (Lsyl bwd_fileC ,(pth 'anl 'anl 'anr)) (Lsyl (Lsyl anr bwd_imageTests) (iand ,(pth 'anl 'anl 'anl) anr))))))
		(theorem F bwd_moduleOf ((M P F O class)) (s given #" -> ws_isSet (bwd_module M F) /\ wb_module (sxd_bytes O) (bwd_module M F)")
			(named '(iand (Lsyl (Lsyl bwd_commandSet bwd_valid) bwd_fileOf) (Lsyl bwd_file bwd_fileOf))))
		(theorem F bwd_fileEmpty ((O M class)) #"(ws_isSet M /\ wb_module O M) /\ mz e. wasip1_traces M -> mz e. wasm_traces O"
			(named '(Lsyl (bi2i (!! df_clel x)) (Lmpd (Lsyl (bi1i (!! df_clel x)) anr) (!! eximd x (exp (iand (Lsyl anl anr)
				(mpbird (Lsyl bwd_fileTraces (Lsyl anl anl)) (Lsyl anr anr)))))))))
		(define world (s given #" /\ bwd_simOk M P F"))
		(theorem F bwd_soundHas ((M P F O class)) (s world " -> mz e. wasm_traces (sxd_bytes O)")
			(named '(Lsyl bwd_fileEmpty (iand (Lsyl bwd_moduleOf anl) (Lsyl (!! abj_startHas a x) (Lsyl (!! bwd_startSome a t q v s) (Lsyl (Lsyl bwd_valid bwd_fileOf) anl)))))))
		(theorem F bwd_soundLow ((M P F O class) (bound h set)) (s "(" world #") /\ h ec. wasm_traces (sxd_bytes O) -> h ec. yb_lowTraces u100000 (sxd_prog P)")
			(let ((lay `(Lsyl bwd_layout ,(pth 'anl 'anl 'anl))))
				(named `(Lsyl (!! abj_lowIn l) (iand (Lsyl anr ,lay) (iand (Lsyl anl ,lay) (Lmpd (mpbid (Lsyl bwd_fileTraces (Lsyl bwd_moduleOf ,(pth 'anl 'anl))) anr)
					(Lsyl (!! eal h) (Lsyl anr (Lsyl bwd_core (iand (Lsyl (Lsyl bwd_valid bwd_fileOf) ,(pth 'anl 'anl)) ,(pth 'anl 'anr))))))))))))
		(theorem F pub bwd_soundBy ((M P F O class))
			(s world #" -> refines (wasm_traces (sxd_bytes O)) (yb_lowTraces u100000 (sxd_prog P)) /\ refines (wasm_traces (sxd_bytes O)) (yb_traces (sxd_prog P))")
			(named '(iand (iand (a1d bwd_soundHas) (!! iald h (exp (!! bwd_soundLow h)))) (iand (a1d bwd_soundHas) (!! iald h (exp (Lsyl (!! abj_lowAny l) (!! bwd_soundLow h))))))))
	))
