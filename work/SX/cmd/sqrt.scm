# The pilot command of `ya-prove sx`: the square root of a Nat, ('Some y) or 'None
(define-library (SX cmd sqrt)
	(import (owl toplevel) (SX lisp sqrt))
	(export cmd)
	(begin
		(define cmd
			(list 'sx-command
				'(unit SX cc pilot sqrt)
				(cons 'prefix "")
				(cons 'program sx-sqrt)
				(cons 'fn 'sqrt)
				(cons 'code sqrt)
				'(mode value)
				'(options
					(intros sx_isNat_Z sx_isNat_B0 sx_isNat_B1 sx_isNat_el sx_isOption_None sx_isOption_Some sx_isOption_el
						sx_Z_set sx_B0_set sx_B1_set sx_None_set sx_Some_set)
					(rules isqrt__rc_app))))))
