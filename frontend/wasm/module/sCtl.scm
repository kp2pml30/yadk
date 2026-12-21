# Transpiled once from R3.1.3/stage/R3.1.2/fg/sCtl.mm1 at 53d8059; this is the source
(define-library (frontend wasm module sCtl)
	(import (owl toplevel)
		(core file)
		(prefix (only (frontend wasm module sCtlE) F) frontend/wasm/module/sCtlE:))
	(export F)
	(begin
		(define F (unit "frontend/wasm/module/sCtl"))
		(import-unit F frontend/wasm/module/sCtlE:F)))
