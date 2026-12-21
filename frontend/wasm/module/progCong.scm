# Transpiled once from R3.1.3/stage/R3.1.2/fg/progCong.mm1 at 53d8059; this is the source
(define-library (frontend wasm module progCong)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend wasm module top) F) frontend/wasm/module/top:)
		(rename (only (frontend wasm tactic rules) prog-cc prog-cw) (prog-cc ws-cc) (prog-cw ws-cw)))
	(export F)
	(begin
		(define F (unit "frontend/wasm/module/progCong"))
		(import-unit F frontend/wasm/module/top:F)
		# Program congruence through the YAIR semantics
		(theorem F fgx_opTyP ((P P2 class) (f q r set)) #"P = P2 -> (ir_opTy P f q r <-> ir_opTy P2 f q r)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (ws-cw '(ir_opTy P f q r) 'P))))
		(theorem F fgx_valP ((V P P2 class) (t x set)) #"P = P2 -> (ir_val V P t x <-> ir_val V P2 t x)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (ws-cw '(ir_val V P t x) 'P))))
		(theorem F fgx_gateP ((V P P2 class) (f x set)) #"P = P2 -> (ir_gate V P f x <-> ir_gate V P2 f x)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (ws-cw '(ir_gate V P f x) 'P))))
		(theorem F fgx_effGP ((V P P2 class) (f q set)) #"P = P2 -> (ir_effG V P f q <-> ir_effG V P2 f q)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (ws-cw '(ir_effG V P f q) 'P))))
		(theorem F fgx_tyStepP ((V P P2 class) (c d set))
			#"P = P2 -> (ir_tyStep V P c d <-> ir_tyStep V P2 c d)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (ws-cw '(ir_tyStep V P c d) 'P))))
		(theorem F fgx_tyWP ((V P P2 class)) #"P = P2 -> ir_tyW V P = ir_tyW V P2"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (ws-cc '(ir_tyW V P) 'P))))
		(theorem F fgx_typedP ((V P P2 class) (l L set)) #"P = P2 -> (ir_typed V P l L <-> ir_typed V P2 l L)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12) (ws-cw '(ir_typed V P l L) 'P))))
		(theorem F fgx_stepP ((V P P2 class) (s d set)) #"P = P2 -> (ir_step V P s d <-> ir_step V P2 s d)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18) (ws-cw '(ir_step V P s d) 'P))))
		(theorem F fgx_termP ((V P P2 class) (s o set)) #"P = P2 -> (ir_term V P s o <-> ir_term V P2 s o)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12) (ws-cw '(ir_term V P s o) 'P))))
		(theorem F fgx_intP ((V P P2 class)) #"P = P2 -> ir_int V P = ir_int V P2"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (ws-cc '(ir_int V P) 'P))))
		(theorem F fgx_outP ((V P P2 class) (s o set)) #"P = P2 -> (ir_out V P s o <-> ir_out V P2 s o)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (ws-cw '(ir_out V P s o) 'P))))
		(theorem F fgx_denP ((V P P2 class)) #"P = P2 -> ir_den V P = ir_den V P2"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (ws-cc '(ir_den V P) 'P))))
		(theorem F fgx_tstepP ((P P2 class) (s d set)) #"P = P2 -> (ir_tstep P s d <-> ir_tstep P2 s d)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15) (ws-cw '(ir_tstep P s d) 'P))))
		(theorem F fgx_tWP ((P P2 class)) #"P = P2 -> ir_tW P = ir_tW P2"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (ws-cc '(ir_tW P) 'P))))
		(theorem F fgx_validP ((P P2 class)) #"P = P2 -> (ir_valid P <-> ir_valid P2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15) (ws-cw '(ir_valid P) 'P))))
		(theorem F fgx_machP ((V P P2 class)) #"P = P2 -> ir_machine V P = ir_machine V P2"
			(mm1-proof (mm1-with-dummies (aux1) (ws-cc '(ir_machine V P) 'P))))))
