(define-library (R3.1.3 p7)
	(import (owl toplevel)
		(core file)
		(prefix (only (R3.1.3 ex top) F) R3.1.3/ex/top:))
	(export F)
	(begin
		(define F (unit "R3.1.3/p7"))
		(import-unit F R3.1.3/ex/top:F)))
