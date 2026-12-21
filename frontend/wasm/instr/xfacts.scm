# Transpiled once from R3.1.3/stage/R3.1.2/fe/xfacts.mm1 at 53d8059; this is the source
(define-library (frontend wasm instr xfacts)
	(import (owl toplevel)
		(core file)
		(prefix (only (frontend wasm instr valid) F) frontend/wasm/instr/valid:)
		(prefix (only (frontend wasm instr xcompile) F) frontend/wasm/instr/xcompile:)
		(prefix (only (frontend wasm instr xblocks) F) frontend/wasm/instr/xblocks:))
	(export F)
	(begin
		(define F (unit "frontend/wasm/instr/xfacts"))
		(import-unit F frontend/wasm/instr/valid:F)
		(import-unit F frontend/wasm/instr/xcompile:F)
		(import-unit F frontend/wasm/instr/xblocks:F)
		# The written-out example program passes validation
		(theorem F pub fe_xValid () #"ir_valid fe_xProg"
			'(fe_valid fe_xCompile))))
