# The output of the pass with the runtime for WASIp1
(define-library (frontend lisp lower proof outputfd)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend lisp lower proof output) F) frontend/lisp/lower/proof/output:)
		(prefix (only (frontend lisp lower proof therefd) F) frontend/lisp/lower/proof/therefd:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/outputfd"))
		(import-unit F frontend/lisp/lower/proof/output:F)
		(import-unit F frontend/lisp/lower/proof/therefd:F)
		(theorem F pub lz_wasip1Runtime () "lz_isRuntime s_lz_run_wasip1" '(iani s_lz_run_wasip1Ty (iani lz_wasip1RunLen lz_wasip1RunKept)))
		(define (keeps side) `(Lsyl lz_outputKeeps (iand Lid (La1i (ax_mp lz_wasip1RunCalls ,side)))))
		(theorem F lzfKeeps ((Q R class)) "lz_makes s_lz_run_wasip1 Q R -> lz_hasWasip1 (yod_prog R)" `(iand ,(keeps 'anl) ,(keeps 'anr)))
		(theorem F pub lz_wasip1Output ((Q R class))
			#"sx_isList sxt_LBlock Q /\ s_lz_lower s_lz_run_wasip1 Q = sx_Some R -> lz_outputOf Q R /\ lz_hasWasip1 (yod_prog R)"
			'(Lsyl (iand lz_outputBy lzfKeeps) (iand (La1i lz_wasip1Runtime) Lid)))
))
