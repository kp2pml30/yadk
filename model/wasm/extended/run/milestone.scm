# Transpiled once from R2.2-zf.2a/run/milestone.mm1 at b4bcc39179ce; this is the source
(define-library (model wasm extended run milestone)
	(import (owl toplevel)
		(core file)
		(prefix (only (model wasm extended example trace) F) model/wasm/extended/example/trace:)
		(prefix (only (model wasm extended validation example) F) model/wasm/extended/validation/example:))
	(export F)
	(begin
		(define F (unit "model/wasm/extended/run/milestone"))
		(import-unit F model/wasm/extended/example/trace:F)
		(import-unit F model/wasm/extended/validation/example:F)
		# Closed milestone (R2.2-slice `sSliceMilestone`): the module validates; invoking export 0 on `[1]` from the same
		# initialized memory takes 15 genuine edges to `i32(7)` at budget 8 and 7 edges to the budget trap at budget 7
		(theorem F pub ws_sliceMilestone ()
			#"ws_valid ws_xMod /\ ws_steps ws_xMod ws_n8 ws_n15 (ws_boot ws_xMod ws_xArgs) (ws_ok ws_xSevenS ws_xMem) /\ ws_steps ws_xMod ws_n7 ws_n7 (ws_boot ws_xMod ws_xArgs) (ws_budget ws_xMem)"
			'(iani (iani ws_xValid (mpbir (ws_stepsCongS ws_xBoot) ws_xHighSteps))
				(mpbir (ws_stepsCongS ws_xBoot) ws_xLowSteps)))))
