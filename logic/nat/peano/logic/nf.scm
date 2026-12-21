# Transpiled once from R0.2c/logic/nf.mm1 at 4f711e0a82fc; this is the source
(define-library (logic nat peano logic nf)
	(import (owl toplevel)
		(core file)
		(prefix (only (logic nat peano binders base) F) logic/nat/peano/binders/base:))
	(export F)
	(begin
		(define F (unit "logic/nat/peano/logic/nf"))
		(import-unit F logic/nat/peano/binders/base:F)
		(theorem F pushGuard ((bound x set) (G wff) (p (wff x))) #"(G -> A. x p) -> A. x (G -> p)"
			'(casesd (exp @ Lsyl (!! alimi x ax_1) @ Lmpd anr anl) (La1i @ !! iald x absurd)))
		(theorem F pullGuard ((bound x set) (G wff) (p (wff x))) #"A. x (G -> p) -> G -> A. x p"
			'(syl5 (!! ax_5 x) ax_4))))
