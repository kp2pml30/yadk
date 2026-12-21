# Transpiled once from R3.1.3/p2.mm1 at 53d8059; this is the source
(define-library (frontend wasm gate-instr)
	(import (owl toplevel)
		(core file)
		(prefix (only (frontend wasm instr accept) F) frontend/wasm/instr/accept:)
		(prefix (only (frontend wasm instr valid) F) frontend/wasm/instr/valid:)
		(prefix (only (frontend wasm instr memWorld) F) frontend/wasm/instr/memWorld:)
		(prefix (only (frontend wasm instr xsim) F) frontend/wasm/instr/xsim:))
	(export F)
	(begin
		(define F (unit "frontend/wasm/gate-instr"))
		# R3.1.3-P2: the frontend on the R3.1.3 core compiles `i32.load8_u` / `i32.store8` (`fe_compile` accepts every valid
		# module), with typed bodies, per-template block runs and the heap world contract; R3.1.2's closed fixture replays
		(import-unit F frontend/wasm/instr/accept:F)
		(import-unit F frontend/wasm/instr/valid:F)
		(import-unit F frontend/wasm/instr/memWorld:F)
		(import-unit F frontend/wasm/instr/xsim:F)
		# Slice 1 on `f(1)`: compiles to a valid program; in every instance world budget 8 returns and budget 7 traps as in WASM
		(theorem F pub fe_xMilestone ((bound c w set))
			#"fe_compile ws_xMod = fe_ok fe_xProg /\ ir_valid fe_xProg /\ A. c A. w (fe_world word_V fe_xProg ws_n8 w -> fe_entry ws_xMod ws_xArgs c w -> fe_sim word_V ws_xMod fe_xProg ws_n8 ws_xArgs c) /\ A. c A. w (fe_world word_V fe_xProg ws_n7 w -> fe_entry ws_xMod ws_xArgs c w -> fe_sim word_V ws_xMod fe_xProg ws_n7 ws_xArgs c)"
			'(iani (iani (iani fe_xCompile fe_xValid) (!! ax_gen c @ !! ax_gen w @ fe_xSim8))
				(!! ax_gen c @ !! ax_gen w @ fe_xSim7)))))
