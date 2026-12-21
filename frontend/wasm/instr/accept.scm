# Transpiled once from R3.1.3/fe/accept.mm1 at 53d8059; this is the source
(define-library (frontend wasm instr accept)
	(import (owl toplevel)
		(core file)
		(prefix (only (frontend wasm instr defs) F) frontend/wasm/instr/defs:))
	(export F)
	(begin
		(define F (unit "frontend/wasm/instr/accept"))
		(import-unit F frontend/wasm/instr/defs:F)
		# `Ok` and `Error` differ
		(theorem F pub fe_okNe ((P class)) #"~ fe_ok P = fe_error"
			'(mt (Lsyl Teqcom (Lsyl anl ws_prInj)) (pPeano1 pZeroNat)))
		# Totality: every module compiles to `Error` or to `Ok` of its program
		(theorem F pub fe_total ((M class)) #"fe_compile M = fe_error \/ fe_compile M = fe_ok (fe_prog M)"
			'(cases (Lsyl orr ws_ifT) (Lsyl orl ws_ifF)))
		# Acceptance: `Ok` exactly on validated modules, memory access included, with the program `fe_prog M`
		(theorem F pub fe_okIff ((M P class)) #"fe_compile M = fe_ok P <-> ws_valid M /\ P = fe_prog M"
			'(ibii
				(iand (ax_3 (mtd (La1i fe_okNe) (Lsyl (Lcom12 Teqtr3) ws_ifF)))
					(Lsyl Teqcom @ Lsyl anr @ Lsyl ws_prInj @ sylc Teqtr3
						(Lsyl ws_ifT (ax_3 (mtd (La1i fe_okNe) (Lsyl (Lcom12 Teqtr3) ws_ifF)))) Lid))
				(sylc Teqtr (Lsyl ws_ifT anl) (Lsyl (ws_prEq mEqId) (Lsyl Teqcom anr)))))
		(theorem F pub fe_errorIff ((M class)) #"fe_compile M = fe_error <-> ~ ws_valid M"
			'(ibii (Lcon2 (mtd (La1i fe_okNe) (Lsyl Teqtr3 ws_ifT))) ws_ifF))))
