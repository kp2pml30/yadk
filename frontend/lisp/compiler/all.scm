# The compilers of the Lisp to ELFs and to WASM files, and a text that the 1st compiles
(define-library (frontend lisp compiler all)
	(import (owl toplevel)
		(core file)
		(prefix (only (frontend lisp compiler example) F) frontend/lisp/compiler/example:)
		(prefix (only (frontend lisp compiler collected) F) frontend/lisp/compiler/collected:)
		(prefix (only (frontend lisp compiler wasmcollected) F) frontend/lisp/compiler/wasmcollected:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/compiler/all"))
		(import-unit F frontend/lisp/compiler/example:F)
		(import-unit F frontend/lisp/compiler/collected:F)
		(import-unit F frontend/lisp/compiler/wasmcollected:F)))
