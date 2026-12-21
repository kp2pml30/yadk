# The whole compiler's export: sx-fe-wasm
(define-library (bootstrap sx-compiler export fe wasm)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (bootstrap sx-compiler src fe wasm) sx-fe-wasm)
		(prefix (only (bootstrap sx-compiler export base) F) bootstrap/sx-compiler/export/base:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/export/fe/wasm"))
		(import-unit F bootstrap/sx-compiler/export/base:F)
		(generate F (sx-export sx-fe-wasm "c_" '()))))
