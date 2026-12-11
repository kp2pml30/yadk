# Transpiled once from R3.1.1/stage/R2.2-zf.1b/run/milestone.mm1 at 2b1af38; this is the source
(define-library (R3.1.1 stage R2.2-zf.1b run milestone)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.1 stage R2.2-zf.1b example trace) F) R3.1.1/stage/R2.2-zf.1b/example/trace:)
		(prefix (only (R3.1.1 stage R2.2-zf.1b validation example) F) R3.1.1/stage/R2.2-zf.1b/validation/example:))
	(export F)
	(begin
		(define F (unit "R3.1.1/stage/R2.2-zf.1b/run/milestone"))
		(import-unit F R3.1.1/stage/R2.2-zf.1b/example/trace:F)
		(import-unit F R3.1.1/stage/R2.2-zf.1b/validation/example:F)
		# Closed milestone (R2.2-slice `sSliceMilestone`): the module validates; invoking export 0 on `[1]` from the same
		# initialized memory takes 15 genuine edges to `i32(7)` at budget 8 and 7 edges to the budget trap at budget 7
		(theorem F pub ws_sliceMilestone ()
			#"ws_valid ws_xMod /\ ws_steps ws_xMod ws_n8 ws_n15 (ws_boot ws_xMod ws_xArgs) (ws_ok ws_xSevenS ws_xMem) /\ ws_steps ws_xMod ws_n7 ws_n7 (ws_boot ws_xMod ws_xArgs) (ws_budget ws_xMem)"
			'(iani (iani ws_xValid (mpbir (ws_stepsCongS ws_xBoot) ws_xHighSteps))
				(mpbir (ws_stepsCongS ws_xBoot) ws_xLowSteps)))))
