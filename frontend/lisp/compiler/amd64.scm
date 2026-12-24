# The compiler of the Lisp to ELFs: its functions behind each other
(define-library (frontend lisp compiler amd64)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(prefix (only (frontend lisp compiler arena) F) frontend/lisp/compiler/arena:)
		(prefix (only (frontend lisp compiler lowered) F) frontend/lisp/compiler/lowered:)
		(prefix (only (frontend lisp lower export lower) F) frontend/lisp/lower/export/lower:)
		(prefix (only (frontend lisp lower export run) F) frontend/lisp/lower/export/run:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/compiler/amd64"))
		(import-unit F frontend/lisp/compiler/arena:F)
		(import-unit F frontend/lisp/compiler/lowered:F)
		(import-unit F frontend/lisp/lower/export/lower:F)
		(import-unit F frontend/lisp/lower/export/run:F)

		(def F lcc_lowerLinux ((dummy q p set)) class #"relationClass q p (sx_isList sxt_LBlock q /\ s_lz_lower s_lz_run q = sx_Some p)")
		(def F lcc_amd64 () class #"lcc_compiler lcc_lowerLinux lcc_arenaElf")
		(theorem F lccLowerBy ((X Y class) (q p v w set))
			#"(q = v /\ X = Y) /\ p = w -> (sx_isList sxt_LBlock q /\ X = sx_Some p <-> sx_isList sxt_LBlock v /\ Y = sx_Some w)" (proof (by congr)))
		(theorem F lccLowerC ((q p v w set))
			#"q = v /\ p = w -> (sx_isList sxt_LBlock q /\ s_lz_lower s_lz_run q = sx_Some p <-> sx_isList sxt_LBlock v /\ s_lz_lower s_lz_run v = sx_Some w)"
			`(Lsyl lccLowerBy (iand (iand anl (sylc s_lz_lowerEq ,refl anl)) anr)))
		(theorem F lccLowerAt ((q p set)) #"pr q p e. lcc_lowerLinux <-> sx_isList sxt_LBlock q /\ s_lz_lower s_lz_run q = sx_Some p"
			`(bitr (ax_mp xEdge bicom) (!! relationAt a1 b1 (exp (Lsyl lccLowerC (iand ,(eqs 'anl) ,(eqs 'anr)))))))
		(theorem F lccLowerOne ((q p set))
			#"pr q p e. lcc_lowerLinux -> sx_isList sxt_LBlock q -> lcc_wellMade (lpd_prog q) -> refines (yo_traces (yod_prog p)) (lm_linux (ll_traces lp_table lp_operations (lpd_prog q)))"
			'(exp (exp (Lsyl lz_correct (iand (Lsyl (bi1i lccLowerAt) (Lsyl anl anl)) anr)))))
		(theorem F pub lm_amd64Correct () #"lm_correct lcc_amd64"
			'(ax_mp lcc_arenaMakesElf (ax_mp (!! ax_gen q (!! ax_gen p lccLowerOne)) lm_linuxCorrect)))))
