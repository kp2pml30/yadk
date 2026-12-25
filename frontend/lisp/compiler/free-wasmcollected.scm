# The compiler of the Lisp to WASM files with a collector is correct for the free meaning
(define-library (frontend lisp compiler free-wasmcollected)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend lisp compiler free) F) frontend/lisp/compiler/free:)
		(prefix (only (frontend lisp compiler wasmcollected) F) frontend/lisp/compiler/wasmcollected:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/compiler/free-wasmcollected"))
		(import-unit F frontend/lisp/compiler/free:F)
		(import-unit F frontend/lisp/compiler/wasmcollected:F)
		(theorem F pub lf_wasmCollectedCorrect () "lf_wasmCorrect lcc_wasmCollected" '(ax_mp lm_wasmCollectedCorrect lf_wasmCorrectOf))))
