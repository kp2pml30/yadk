# The export of sx-fe-wasm but its recursive functions, prefix c_
(define-library (SX cc export fe wasm)
	(import (owl toplevel)
		(core file)
		(only (SX export export) sx-export)
		(only (SX cc export slice) sx-cc-slice)
		(only (SX cc fe wasm) sx-fe-wasm)
		(prefix (only (SX cc export base) F) SX/cc/export/base:))
	(export F)
	(begin
		(define F (unit "SX/cc/export/fe/wasm"))
		(import-unit F SX/cc/export/base:F)
		(generate F (apply sx-export (sx-cc-slice sx-fe-wasm "c_")))))
