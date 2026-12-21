# The whole compiler's export: sx-fe-wasm
(define-library (SX cc full fe wasm)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (SX cc fe wasm) sx-fe-wasm)
		(prefix (only (SX cc full base) F) SX/cc/full/base:))
	(export F)
	(begin
		(define F (unit "SX/cc/full/fe/wasm"))
		(import-unit F SX/cc/full/base:F)
		(generate F (sx-export sx-fe-wasm "c_" '()))))
