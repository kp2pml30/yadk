(define-library (backend wasm proof exit7)
	(import (owl toplevel) (core file) (core mm1)
		(prefix (only (backend wasm proof reads) F) backend/wasm/proof/reads:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/exit7"))
		(import-unit F backend/wasm/proof/reads:F)))
