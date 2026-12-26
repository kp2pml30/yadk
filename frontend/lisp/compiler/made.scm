# A program of the dialect that is good for an expression is what the passes behind the reader want
(define-library (frontend lisp compiler made)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(prefix (only (frontend lisp push simulates) F) frontend/lisp/push/simulates:)
		(prefix (only (frontend lisp compiler passes) F) frontend/lisp/compiler/passes:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/compiler/made"))
		(import-unit F frontend/lisp/push/simulates:F)
		(import-unit F frontend/lisp/compiler/passes:F)
		(theorem F lcmBegins ((P E class) (bound s set)) "lpg_program P E -> E. s s ec. ll_start P" '(!! lccGoodBegins m1 j1 s))
		(theorem F lcmOnly ((P E class)) "lpg_program P E -> lpg_only P" '(!! lccGoodOnly m1 j1))
		(theorem F pub lcc_programMade ((w e set)) "lpg_program w e -> lcc_wellMade w"
			'(Lsyl (!! lccWellMade s1) (iand (Lsyl lcc_definedOf lpg_refines) (iand (!! lcmBegins s1) lcmOnly))))
	))
