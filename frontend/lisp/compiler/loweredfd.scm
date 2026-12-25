# The second pass is correct on WASIp1
(define-library (frontend lisp compiler loweredfd)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(prefix (only (frontend lisp compiler lowered) F) frontend/lisp/compiler/lowered:)
		(prefix (only (frontend lisp compiler wasm) F) frontend/lisp/compiler/wasm:)
		(prefix (only (frontend lisp lower proof outputfd) F) frontend/lisp/lower/proof/outputfd:)
		(prefix (only (frontend lisp lower proof onwasip1) F) frontend/lisp/lower/proof/onwasip1:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/compiler/loweredfd"))
		(import-unit F frontend/lisp/compiler/lowered:F)
		(import-unit F frontend/lisp/compiler/wasm:F)
		(import-unit F frontend/lisp/lower/proof/outputfd:F)
		(import-unit F frontend/lisp/lower/proof/onwasip1:F)

		(define made #"(sx_isList sxt_LBlock Q /\ s_lz_lower s_lz_run_wasip1 Q = sx_Some R)")
		(define H "(ll_traces lp_table lp_operations (lpd_prog Q))")
		(theorem F lcdCallsC ((A B S class)) "A = B -> (refines S A <-> refines S B)" (proof (by congr)))
		(theorem F pub lz_wasip1Correct ((Q R class)) (str made #" /\ lcc_wellMade (lpd_prog Q) -> refines (yo_traces (yod_prog R)) (lm_wasip1 " H ")")
			(let ((output '(Lsyl lz_wasip1Output anl)))
				`(mpbid (La1i (ax_mp lz_wasip1Is lcdCallsC)) (Lsyl lz_hostCorrect (iand (iand ,(fst output) anr) (Lsyl lz_wasip1Hosts ,(snd output)))))))

		(def F lcc_lowerWasip1 ((dummy q p set)) class #"relationClass q p (sx_isList sxt_LBlock q /\ s_lz_lower s_lz_run_wasip1 q = sx_Some p)")
		(theorem F lcdLowerBy ((X Y class) (q p v w set))
			#"(q = v /\ X = Y) /\ p = w -> (sx_isList sxt_LBlock q /\ X = sx_Some p <-> sx_isList sxt_LBlock v /\ Y = sx_Some w)" (proof (by congr)))
		(theorem F lcdLowerC ((q p v w set))
			#"q = v /\ p = w -> (sx_isList sxt_LBlock q /\ s_lz_lower s_lz_run_wasip1 q = sx_Some p <-> sx_isList sxt_LBlock v /\ s_lz_lower s_lz_run_wasip1 v = sx_Some w)"
			`(Lsyl lcdLowerBy (iand (iand anl (sylc s_lz_lowerEq ,refl anl)) anr)))
		(theorem F lcdLowerAt ((q p set)) #"pr q p e. lcc_lowerWasip1 <-> sx_isList sxt_LBlock q /\ s_lz_lower s_lz_run_wasip1 q = sx_Some p"
			`(bitr (ax_mp xEdge bicom) (!! relationAt a1 b1 (exp (Lsyl lcdLowerC (iand ,(eqs 'anl) ,(eqs 'anr)))))))
		(theorem F lcdLowerOne ((q p set))
			#"pr q p e. lcc_lowerWasip1 -> sx_isList sxt_LBlock q -> lcc_wellMade (lpd_prog q) -> refines (yo_traces (yod_prog p)) (lm_wasip1 (ll_traces lp_table lp_operations (lpd_prog q)))"
			'(exp (exp (Lsyl lz_wasip1Correct (iand (Lsyl (bi1i lcdLowerAt) (Lsyl anl anl)) anr)))))
		(theorem F pub lcc_lowerWasip1Correct () "lcc_lowersWasip1 lcc_lowerWasip1" '(!! ax_gen q (!! ax_gen p lcdLowerOne)))
))
