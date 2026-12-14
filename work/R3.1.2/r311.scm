# Transpiled once from R3.1.2/r311.mm1 at 2b1af38; this is the source
(define-library (R3.1.2 r311)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.2 fe accept) F) R3.1.2/fe/accept:)
		(prefix (only (R3.1.2 fe xsim) F) R3.1.2/fe/xsim:)
		(prefix (only (R3.1.2 fe xworld) F) R3.1.2/fe/xworld:))
	(export F)
	(begin
		(define F (unit "R3.1.2/r311"))
		(import-unit F R3.1.2/fe/accept:F)
		(import-unit F R3.1.2/fe/xsim:F)
		(import-unit F R3.1.2/fe/xworld:F)
		# Slice 1 on `f(1)`: compiles to a valid program; in every instance world budget 8 returns and budget 7 traps as in WASM
		(theorem F pub fe_xMilestone ((bound c w set))
			#"fe_compile ws_xMod = fe_ok fe_xProg /\ ir_valid fe_xProg /\ A. c A. w (fe_world word_V fe_xProg ws_n8 w -> fe_entry ws_xMod ws_xArgs c w -> fe_sim word_V ws_xMod fe_xProg ws_n8 ws_xArgs c) /\ A. c A. w (fe_world word_V fe_xProg ws_n7 w -> fe_entry ws_xMod ws_xArgs c w -> fe_sim word_V ws_xMod fe_xProg ws_n7 ws_xArgs c)"
			'(iani (iani (iani fe_xCompile fe_xValid) (!! ax_gen c @ !! ax_gen w @ fe_xSim8))
				(!! ax_gen c @ !! ax_gen w @ fe_xSim7)))))
