(define-library (R3.1.3 p6)
	(import (owl toplevel)
		(core file)
		(prefix (only (R3.1.3 fwd store8) F) R3.1.3/fwd/store8:))
	(export F)
	(begin
		(define F (unit "R3.1.3/p6"))
		(import-unit F R3.1.3/fwd/store8:F)))
