# Negative control of check.sh: the honest proof under a wrong claimed value, rejected
(define-library (SX eval tests bad-result)
	(import (owl toplevel)
		(core file)
		(only (SX eval eval) sx-eval-goals)
		(prefix (only (SX eval tests fns) F) SX/eval/tests/fns:))
	(export F)
	(begin
		(define F (unit "SX/eval/tests/bad-result"))
		(import-unit F SX/eval/tests/fns:F)
		(generate F (λ (env mutation) (sx-eval-goals env 'sxb '((ev_dbl (nat_dbl (sx_B1 (sx_Z))))) (list (cons 'mutation "result")))))))
