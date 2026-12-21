(define-library (t v)
	(import (owl toplevel) (core file) (prefix (only (t base) F) base:))
	(export F)
	(begin
		(define F (unit "v.mm1"))
		(import-unit F base:F)
		(theorem F pub th1 () #"tt" (quote ax))))
