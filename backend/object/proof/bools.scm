# The lemmas that the proofs of eval.scm name
(define-library (backend object proof bools)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(prefix (only (bootstrap sx enc syms) F) bootstrap/sx/enc/syms:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/bools"))
		(import-unit F bootstrap/sx/enc/syms:F)
		(theorem F obq_neFT () #"~ sx_False = sx_True"
			`(ax_mp ,(sx-sym-ne 'False 'True) (ax_mp (Lsyl (bi1i (ax_mp tru (Teqeqd (La1i sx_headNode) (La1i sx_headNode)))) sx_headEq) con3)))
		(theorem F obq_norI ((a b wff)) #"~ a -> ~ b -> ~ (a \/ b)"
			'(exp (mtd anr (exp (Lmpd anr (eord (exp (sylc absurd (Lsyl anl anll) anr)) idd))))))))
