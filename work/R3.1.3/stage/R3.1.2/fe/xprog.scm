# Transpiled once from R3.1.3/stage/R3.1.2/fe/xprog.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stage R3.1.2 fe xprog)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stage R3.1.2 fe sim) F) R3.1.3/stage/R3.1.2/fe/sim:))
	(export F)
	(begin
		(define F (unit "R3.1.3/stage/R3.1.2/fe/xprog"))
		(import-unit F R3.1.3/stage/R3.1.2/fe/sim:F)
		# The compiled slice-1 example `f` (R2.2-zf.1b `ws_xMod`): one block per reachable code list, then the helpers.
		# `f` has 1 parameter, no locals, 1 result, frame cost 4; `br_if 0` continues with `br 0` before `i32.const 7`
		(def F fe_xProg ((dummy b set)) class
			#"{b | b = ir_block fe_cInvoke fe_S0 (fe_tCall (ms mz) mz (ms mz) ws_n4 ws_xBody mz) \/ b = ir_block mz fe_S0 fe_tEnd \/ b = ir_block ws_xRet fe_S0 fe_tRet \/ b = ir_block ws_xBody fe_S0 (fe_tBlock cz mz ws_xArm ws_xTail) \/ b = ir_block ws_xTail fe_S0 (fe_tConst mz ws_xCall) \/ b = ir_block ws_xCall fe_S0 (fe_tCall (ms mz) mz (ms mz) ws_n4 ws_xBody ws_xRet) \/ b = ir_block ws_xArm fe_S0 (fe_tGet mz ws_xCond) \/ b = ir_block ws_xCond fe_S0 (fe_tBrIf ws_xSeven (fe_brCode mz ws_xSeven)) \/ b = ir_block ws_xSeven fe_S0 (fe_tConst (pMul ws_n7 u100000000) ws_xRet) \/ b = ir_block (fe_brCode mz ws_xSeven) fe_S0 fe_tBr0 \/ b = ir_block fe_aEntry fe_S0 fe_tInvoke \/ b = ir_block fe_aZf fe_sZf fe_tZf \/ b = ir_block fe_aCp fe_sCp fe_tCp \/ b = ir_block fe_aRet fe_S0 fe_tHRet}")))
