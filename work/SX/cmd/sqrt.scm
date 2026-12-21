# The pilot command of `ya-prove sx`: the square root of a Nat, ('Some y) or 'None
(define-library (SX cmd sqrt)
	(import (owl toplevel) (bootstrap sx lang sqrt) (only (bootstrap sx eval test pilot) pilot-options))
	(export cmd)
	(begin
		(define cmd
			(list 'sx-command
				'(unit bootstrap sx pilot sqrt)
				(cons 'prefix "")
				(cons 'program sx-sqrt)
				(cons 'fn 'sqrt)
				(cons 'code sqrt)
				'(mode value)
				(cons 'options pilot-options)))))
