(define-library (e2e gate)
	(import (owl toplevel)
		(core file)
		(prefix (only (e2e witness) F) e2e/witness:))
	(export F)
	(begin
		(define F (unit "e2e/gate"))
		(import-unit F e2e/witness:F)))
