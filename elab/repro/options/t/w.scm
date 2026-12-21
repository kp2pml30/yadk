(define-library (t w)
	(import (owl toplevel) (core file) (prefix (only (t u) F) u:))
	(export F)
	(begin
		(define F (unit "w.mm1"))
		(import-unit F u:F)
		(theorem F pub th1 () #"tt" (quote ax))))
