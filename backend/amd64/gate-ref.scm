# Transpiled once from R3.1.3/p4ref.mm1 at 53d8059; this is the source
(define-library (backend amd64 gate-ref)
	(import (owl toplevel)
		(core file)
		(prefix (only (backend amd64 layout refFrame) F) backend/amd64/layout/refFrame:))
	(export F)
	(begin
		(define F (unit "backend/amd64/gate-ref"))
		(import-unit F backend/amd64/layout/refFrame:F)))
