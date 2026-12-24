# The equation that a run of the SX evaluator takes in place of the exported one of `ab_quad_put`
(define-library (bootstrap sx-compiler fast code)
	(import (owl toplevel)
		(core file)
		(prefix (only (backend amd64-bootstrap proof export ins) F) backend/amd64-bootstrap/proof/export/ins:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/fast/code"))
		(import-unit F backend/amd64-bootstrap/proof/export/ins:F)
		(theorem F pub sxf_quadPut ((A B C D S class)) #"ab_quad_put (sx_quad A B C D) S = sx_Cons A (sx_Cons B (sx_Cons C (sx_Cons D S)))"
			(let ((c (λ (n t) `(ax_mp ,t (ax_mp ,n sx_Cons_eq))))) (c 'sx_arg1Node (c 'sx_arg2Node (c 'sx_arg3Node (c 'sx_arg4Node 'mEqId))))))))
