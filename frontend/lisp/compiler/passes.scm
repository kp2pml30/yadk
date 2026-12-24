# The passes of the compiler behind each other, for any platform
(define-library (frontend lisp compiler passes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset ialds)
		(prefix (only (frontend lisp compiler defined) F) frontend/lisp/compiler/defined:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/compiler/passes"))
		(import-unit F frontend/lisp/compiler/defined:F)

		(def F local lccLine ((L B X Y class) (dummy i q p o set)) wff
			#"E. i E. q E. p E. o ((X = sxd_bytes i /\ Y = sxd_bytes o) /\ ((sx_isList abs_byte i /\ lps_text i = sx_Some q) /\ (pr q p e. L /\ pr p o e. B)))")
		(def F lcc_compiler ((L B class) (dummy x y i q p o set)) class
			#"relationClass x y (E. i E. q E. p E. o ((x = sxd_bytes i /\ y = sxd_bytes o) /\ ((sx_isList abs_byte i /\ lps_text i = sx_Some q) /\ (pr q p e. L /\ pr p o e. B))))")
		(theorem F lccLineC ((L B class) (x y v w set)) #"x = v /\ y = w -> (lccLine L B x y <-> lccLine L B v w)" (proof (by congr)))
		(theorem F lccCompilerAt ((L B class) (x y set)) #"pr x y e. lcc_compiler L B <-> lccLine L B x y"
			`(bitr (ax_mp xEdge bicom) (!! relationAt a1 b1 (exp (Lsyl lccLineC (iand ,(eqs 'anl) ,(eqs 'anr)))))))
		(def F lcc_means ((X H Q class)) wff
			#"(lm_text X H /\ sx_isList sxt_LBlock Q) /\ (refines (ll_traces lp_table lp_operations (lpd_prog Q)) (lm_limited lp_table lp_operations H) /\ lcc_defined (lpd_prog Q))")

		# -- The pushing
		(theorem F lccTyped ((I Q class)) #"sx_isList abs_byte I /\ lps_text I = sx_Some Q -> sx_isList sxt_LBlock Q"
			`(Lsyl lphTyped (iand ,(fst `(Lmpd ,(fst 'lphSplit) (Lmpd anl (La1i lph_read)))) ,(snd 'lphSplit))))
		(def F local lccMeant ((I Q class) (dummy p set)) wff #"E. p lcc_means (sxd_bytes I) p Q")
		(theorem F lccMeantBack ((I Q class) (bound p set)) #"E. p lcc_means (sxd_bytes I) p Q -> lccMeant I Q" 'Lid)
		(theorem F lccMeans ((I Q class)) #"sx_isList abs_byte I /\ lps_text I = sx_Some Q -> lccMeant I Q"
			(open 'lphText (list '(p1) `(Lsyl (!! lccMeantBack p1) ,(ex '(p1)
				`(iand (iand ,(fst 'anr) (Lsyl lccTyped anl)) (iand ,(snd 'anr) (Lsyl lcc_definedOf ,(snd 'anr)))))))))
		(theorem F pub lcc_pushed ((I Q class) (bound p set)) #"sx_isList abs_byte I /\ lps_text I = sx_Some Q -> E. p lcc_means (sxd_bytes I) p Q" 'lccMeans)
		(def F local lccStarts ((E S class)) wff #"S = lm_ev E mz (pr lm_kRun mz)")
		(theorem F lccStartsC ((E S T class)) #"S = T -> (lccStarts E S <-> lccStarts E T)" (proof (by congr)))
		(theorem F lccStartsAt ((E class) (s set)) #"s ec. lm_start E <-> lccStarts E s" '(ax_mp mEqId (!! indBeta t1 lccStartsC)))
		(theorem F pub lcc_mayStop ((P O class) (e set)) #"mz e. lm_limited P O e"
			`(ax_mp tru (!! opsUse s (La1i ,(tset '(0 e 0 (6 . 0) . 0))) (!! opsUse h (La1i ,(num-set 0))
				(sylc xElL anr (Lsyl sx_elOf (Lsyl xTrace0 (iand (Lsyl (bi2i lccStartsAt) ,(at 2 1)) anr))))))))
		(def F local lccWithin ((S Q class) (dummy h set)) wff #"A. h (h ec. S -> h ec. Q)")
		(theorem F lccFewer ((E T S Q class)) #"(refines E T /\ refines E S) /\ ((mz e. Q -> mz e. T) /\ lccWithin S Q) -> refines E Q"
			`(iand
				(exp (Lmpd (Lmpd anr ,(fst (snd 'anl))) (Lsyl refines_start ,(fst (fst 'anl)))))
				(!! iald h1 (exp (Lmpd (Lmpd anr (Lsyl refines_at ,(snd (fst 'anl)))) (Lsyl (!! eal h1) ,(snd (snd 'anl))))))))
		(theorem F pub lcc_fewer ((E T S Q class) (bound h set))
			#"refines E T /\ refines E S -> (mz e. Q -> mz e. T) /\ A. h (h ec. S -> h ec. Q) -> refines E Q" '(exp lccFewer))))
