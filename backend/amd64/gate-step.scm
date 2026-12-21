(define-library (backend amd64 gate-step)
	(import (owl toplevel)
		(core file)
		(prefix (only (backend amd64 step main) F) backend/amd64/step/main:))
	(export F)
	(begin
		(define F (unit "backend/amd64/gate-step"))
		(import-unit F backend/amd64/step/main:F)))
