# Negative control of check.sh: a goal whose expected value is wrong, rejected
(define-library (bootstrap sx eval test bad-claim)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx eval eval) sx-eval-goals)
		(prefix (only (bootstrap sx eval test fns) F) bootstrap/sx/eval/test/fns:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx/eval/test/bad-claim"))
		(import-unit F bootstrap/sx/eval/test/fns:F)
		(generate F (λ (env mutation) (sx-eval-goals env 'sxb '((ev_dbl (nat_dbl (sx_B1 (sx_Z))) (sx_B1 (sx_Z)))) '())))))
