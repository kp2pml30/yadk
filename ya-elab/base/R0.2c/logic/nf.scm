# Transpiled from R0.2c/logic/nf.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2c logic nf)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2c binders base) F) R0.2c/binders/base:))
	(export F)
	(begin
		(define F (unit "R0.2c/logic/nf.mm1"))
		(import-unit F R0.2c/binders/base:F)
		(theorem F pushGuard ((bound x set) (G wff) (p (wff x))) #"(G -> A. x p) -> A. x (G -> p)"
			'(casesd (exp @ Lsyl (!! alimi x ax_1) @ Lmpd anr anl) (La1i @ !! iald x absurd)))
		(theorem F pullGuard ((bound x set) (G wff) (p (wff x))) #"A. x (G -> p) -> G -> A. x p"
			'(syl5 (!! ax_5 x) ax_4))))
