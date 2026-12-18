# Evaluations through an equation H_eq with typing premises (tests/recax until track C)
(define-library (SX eval tests rec)
	(import (owl toplevel)
		(core file)
		(only (SX eval eval) sx-eval-goals)
		(prefix (only (SX eval tests recax) F) SX/eval/tests/recax:))
	(export F)
	(begin
		(define F (unit "SX/eval/tests/rec"))
		(import-unit F SX/eval/tests/recax:F)
		(generate F
			(λ (env mutation)
				(sx-eval-goals env 'sxr
					'((ev_inc3 (nat_inc (sx_B1 (sx_B1 (sx_Z)))))
						(ev_inc2 (nat_inc (sx_B0 (sx_B1 (sx_Z)))))
						(ev_inc2g (nat_inc2 (sx_B1 (sx_B1 (sx_B0 (sx_B1 (sx_Z))))))))
					(list (cons 'mutation mutation) '(intros sx_isNat_Z sx_isNat_B0 sx_isNat_B1) '(rules nat_inc2_app)))))))
