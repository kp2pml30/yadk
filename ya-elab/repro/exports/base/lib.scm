# lib.mm1's library, without its gone
(define-library (base lib)
	(import (owl toplevel) (core file))
	(export F kept)
	(begin
		(define F (unit "base/lib"))
		(define (kept x) x)
		(sort F wff provable)
		(term F t () wff)
		(axiom F ax () #"t")))
