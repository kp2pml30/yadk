# Negative control of check.sh: the honest proof under a wrong claimed value, rejected
(define-library (bootstrap sx eval test bad-result)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx eval eval) sx-eval-goals)
		(prefix (only (bootstrap sx eval test fns) F) bootstrap/sx/eval/test/fns:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx/eval/test/bad-result"))
		(import-unit F bootstrap/sx/eval/test/fns:F)
		(generate F (λ (env mutation) (sx-eval-goals env 'sxb '((ev_dbl (nat_dbl (sx_B1 (sx_Z))))) (list (cons 'mutation "result")))))))
