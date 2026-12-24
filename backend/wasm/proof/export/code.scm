# The export of the instructions of WASM as data, and of their check: sx-bw-code
(define-library (backend wasm proof export code)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (backend wasm code) sx-bw-code)
		(prefix (only (backend amd64-bootstrap proof export image) F) backend/amd64-bootstrap/proof/export/image:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/export/code"))
		(import-unit F backend/amd64-bootstrap/proof/export/image:F)
		(generate F (sx-export sx-bw-code "" '()))))
