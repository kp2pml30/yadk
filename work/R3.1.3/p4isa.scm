# Transpiled once from R3.1.3/p4isa.mm1 at 53d8059; this is the source
(define-library (R3.1.3 p4isa)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 backend isaRun) F) R3.1.3/backend/isaRun:))
	(export F)
	(begin
		(define F (unit "R3.1.3/p4isa"))
		(import-unit F R3.1.3/backend/isaRun:F)))
