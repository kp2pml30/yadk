# Transpiled once from R3.1.3/stage/R3.1.2/fg/xreA.mm1 at 53d8059; this is the source
(define-library (frontend wasm module xreA)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend wasm module progCong) F) frontend/wasm/module/progCong:)
		(prefix (only (frontend wasm instr xsim) F) frontend/wasm/instr/xsim:)
		(only (model wasm core cong) ws-cw)
		(only (frontend wasm tactic rules) reach-cw xre-cw))
	(export F)
	(begin
		(define F (unit "frontend/wasm/module/xreA"))
		(import-unit F frontend/wasm/module/progCong:F)
		(import-unit F frontend/wasm/instr/xsim:F)
		# Congruences in the program, bottom-up through the YAIR semantics (each registered for the next)
		(theorem F fgx_reachPc ((Pc Pc2 class) (c d set)) #"Pc = Pc2 -> (yReach Pc c d <-> yReach Pc2 c d)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (ws-cw '(yReach Pc c d) 'Pc))))
		(theorem F fgx_runPc ((Pc Pc2 class) (c o set)) #"Pc = Pc2 -> (yRun Pc c o <-> yRun Pc2 c o)"
			(mm1-proof (mm1-with-dummies (aux1) (reach-cw '(yRun Pc c o) 'Pc))))
		(theorem F fgx_cellsP ((V P P2 H E class) (w set))
			#"P = P2 -> (fe_cells V P H E w <-> fe_cells V P2 H E w)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (ws-cw '(fe_cells V P H E w) 'P))))
		(theorem F fgx_worldP ((V P P2 B class) (w set)) #"P = P2 -> (fe_world V P B w <-> fe_world V P2 B w)"
			(mm1-proof (xre-cw '(fe_world V P B w) 'P)))
		(theorem F fgx_derF ((F F2 L R D J class)) #"F = F2 -> (fg_der F L R D J <-> fg_der F2 L R D J)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (xre-cw '(fg_der F L R D J) 'F))))))
