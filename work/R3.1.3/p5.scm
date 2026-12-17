(define-library (R3.1.3 p5)
	(import (owl toplevel)
		(core file)
		(prefix (only (R3.1.3 top witness) F) R3.1.3/top/witness:))
	(export F)
	(begin
		(define F (unit "R3.1.3/p5"))
		(import-unit F R3.1.3/top/witness:F)))
