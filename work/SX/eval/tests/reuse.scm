# A unit with the prefix of a unit it imports (tests/basic): the helpers take other names
(define-library (SX eval tests reuse)
	(import (owl toplevel)
		(core file)
		(only (SX eval eval) sx-eval-goals)
		(prefix (only (SX eval tests basic) F) SX/eval/tests/basic:))
	(export F)
	(begin
		(define F (unit "SX/eval/tests/reuse"))
		(import-unit F SX/eval/tests/basic:F)
		(generate F (λ (env mutation) (sx-eval-goals env 'evb '((ev_reuse (quad (sx_B1 (sx_Z))))))))))
