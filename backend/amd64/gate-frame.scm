# Transpiled once from R3.1.3/p4frame.mm1 at 53d8059; this is the source
(define-library (backend amd64 gate-frame)
	(import (owl toplevel)
		(core file)
		(prefix (only (backend amd64 layout frame) F) backend/amd64/layout/frame:))
	(export F)
	(begin
		(define F (unit "backend/amd64/gate-frame"))
		(import-unit F backend/amd64/layout/frame:F)))
