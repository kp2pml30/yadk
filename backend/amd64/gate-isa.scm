# Transpiled once from R3.1.3/p4isa.mm1 at 53d8059; this is the source
(define-library (backend amd64 gate-isa)
	(import (owl toplevel)
		(core file)
		(prefix (only (backend amd64 layout isaRun) F) backend/amd64/layout/isaRun:))
	(export F)
	(begin
		(define F (unit "backend/amd64/gate-isa"))
		(import-unit F backend/amd64/layout/isaRun:F)))
