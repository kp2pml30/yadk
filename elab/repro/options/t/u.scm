(define-library (t u)
	(import (owl toplevel) (core file) (prefix (only (t base) F) base:))
	(export F)
	(begin
		(define F (unit "u.mm1"))
		(import-unit F base:F)
		(set-option F fuel 0)))
