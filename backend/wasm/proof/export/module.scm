# The export of the octets of a WASM module: sx-bw-module
(define-library (backend wasm proof export module)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (backend wasm module) sx-bw-module)
		(prefix (only (backend wasm proof export code) F) backend/wasm/proof/export/code:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/export/module"))
		(import-unit F backend/wasm/proof/export/code:F)
		(generate F (sx-export sx-bw-module "" '()))))
