# The compiler of the Lisp to WASM files is correct
(define-library (frontend lisp compiler wasmcollected)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend lisp compiler collectedwasm) F) frontend/lisp/compiler/collectedwasm:)
		(prefix (only (frontend lisp compiler loweredfd) F) frontend/lisp/compiler/loweredfd:)
		(prefix (only (backend wasm proof correct) F) backend/wasm/proof/correct:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/compiler/wasmcollected"))
		(import-unit F frontend/lisp/compiler/collectedwasm:F)
		(import-unit F frontend/lisp/compiler/loweredfd:F)
		(import-unit F backend/wasm/proof/correct:F)

		(def F lcc_wasmCollected () class "lcc_compiler lcc_lowerWasip1 lcc_collectedWasm")
		(theorem F pub lcc_wasmCollectedBy () "lcc_wasmLow -> lm_wasmCorrect lcc_wasmCollected"
			'(ax_mp lcc_lowerWasip1Correct lcc_collectedWasmBy))
		(theorem F lcvLow () "lcc_wasmLow" '(!! ax_gen b (!! ax_gen o bwd_lowSound)))
		(theorem F pub lm_wasmCollectedCorrect () "lm_wasmCorrect lcc_wasmCollected" '(ax_mp lcvLow lcc_wasmCollectedBy))
	))
