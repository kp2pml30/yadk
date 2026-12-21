(define-library (t base)
	(import (owl toplevel) (core file))
	(export F)
	(begin
		(define F (unit "base.mm1"))
		(sort F wff strict provable)
		(term F tt () wff)
		(axiom F ax () #"tt")))
