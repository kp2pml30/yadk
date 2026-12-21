# A unit with the prefix of a unit it imports (test/basic): the helpers take other names
(define-library (bootstrap sx eval test reuse)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx eval eval) sx-eval-goals)
		(prefix (only (bootstrap sx eval test basic) F) bootstrap/sx/eval/test/basic:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx/eval/test/reuse"))
		(import-unit F bootstrap/sx/eval/test/basic:F)
		(generate F (λ (env mutation) (sx-eval-goals env 'evb '((ev_reuse (quad (sx_B1 (sx_Z))))))))))
