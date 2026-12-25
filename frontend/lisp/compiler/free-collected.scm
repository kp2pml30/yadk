# The compiler of the Lisp to ELFs with a collector is correct for the free meaning
(define-library (frontend lisp compiler free-collected)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend lisp compiler free) F) frontend/lisp/compiler/free:)
		(prefix (only (frontend lisp compiler collected) F) frontend/lisp/compiler/collected:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/compiler/free-collected"))
		(import-unit F frontend/lisp/compiler/free:F)
		(import-unit F frontend/lisp/compiler/collected:F)
		(theorem F pub lf_amd64CollectedCorrect () "lf_correct lcc_amd64Collected" '(ax_mp lm_amd64CollectedCorrect lf_correctOf))))
