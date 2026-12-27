# The compiler of `direct` is correct for the free meaning
(define-library (frontend lisp compiler free-direct)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend lisp compiler free) F) frontend/lisp/compiler/free:)
		(prefix (only (frontend lisp compiler top correct) F) frontend/lisp/compiler/top/correct:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/compiler/free-direct"))
		(import-unit F frontend/lisp/compiler/free:F)
		(import-unit F frontend/lisp/compiler/top/correct:F)
		(theorem F pub lf_directCorrect ((F N P class)) #"lct_front F N P /\ (lct_reader F /\ lct_baseline F) -> lf_correct (lcc_directFor F)"
			'(Lsyl lf_correctOf lm_directCorrect))))
