# The pilot command of `ya-prove sx`: the square root of a Nat, ('Some y) or 'None
(define-library (SX cmd sqrt)
	(import (owl toplevel) (SX lisp sqrt))
	(export cmd)
	(begin
		(define cmd
			(list 'sx-command
				'(unit SX cmd pilot sqrt)
				(cons 'prefix "")
				(cons 'program sx-sqrt)
				(cons 'fn 'sqrt)
				(cons 'code sqrt)
				'(mode value)
				'(options)))))
