# The backend is correct, and the module that 1 of its files stands for
(define-library (backend wasm proof all)
	(import (owl toplevel)
		(core file)
		(prefix (only (backend wasm proof correct) F) backend/wasm/proof/correct:)
		(prefix (only (backend wasm proof exit7) F) backend/wasm/proof/exit7:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/all"))
		(import-unit F backend/wasm/proof/correct:F)
		(import-unit F backend/wasm/proof/exit7:F)))
