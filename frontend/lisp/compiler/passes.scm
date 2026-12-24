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
		(def F lcc_wellMade ((P class) (dummy s set)) wff #"(E. s s ec. ll_start P /\ lcc_defined P) /\ lpg_only P")
		(def F lcc_means ((X H Q class)) wff
			#"(lm_text X H /\ sx_isList sxt_LBlock Q) /\ (refines (ll_traces lp_table lp_operations (lpd_prog Q)) (lm_limited lp_table lp_operations H) /\ lcc_wellMade (lpd_prog Q))")

		# -- The pushing
		(theorem F lccTyped ((I Q class)) #"sx_isList abs_byte I /\ lps_text I = sx_Some Q -> sx_isList sxt_LBlock Q"
			`(Lsyl lphTyped (iand ,(fst `(Lmpd ,(fst 'lphSplit) (Lmpd anl (La1i lph_read)))) ,(snd 'lphSplit))))
		(define good #"lpg_only P /\ E. m (lpg_lambdas P m /\ E. j (lpg_block P mz lpd_body j /\ lpg_expr P m E mz mz u1 u2 j))")
		(theorem F lccGoodOnly ((P E class) (bound m j set)) (string-append good " -> lpg_only P") 'anl)
		(theorem F lccGoodBegins ((P E class) (bound m j s set)) (string-append good " -> E. s s ec. ll_start P")
			`(Lsyl (!! eex m (Lsyl (!! eex j
				(!! xPut s (xSetP ,(tset 0) (xSetP (smSetSet (smSetSet ,(tset 0) ,(tset '(0 (4 . 0) 0 . 0))) ,(tset '(1 (5 . 0) (6 . 0) . 0))) xSetS)) (Lsyl (bi2i lrwBegunAt) ,(ex '(j)
					`(iand (Lsyl (lrwEntersMain ,(tset '(0 . 0)),(tset '((6 . 0) . 0))) ,(fst 'anl)) anr))))) anr)) anr))
		(theorem F lccMade ((I Q class) (bound s set)) #"sx_isList abs_byte I /\ lps_text I = sx_Some Q -> E. s s ec. ll_start (lpd_prog Q) /\ lpg_only (lpd_prog Q)"
			(open `(Lsyl (imp (!! lpc_program e1)) (iand ,(fst `(Lmpd ,(fst 'lphSplit) (Lmpd anl (La1i lph_read)))) ,(snd 'lphSplit)))
				(list '(e1) `(iand (Lsyl (!! lccGoodBegins m1 j1 s) ,(snd 'anr)) (Lsyl (!! lccGoodOnly m1 j1) ,(snd 'anr))))))
		(theorem F lccWellMade ((P class) (bound s set)) #"lcc_defined P /\ (E. s s ec. ll_start P /\ lpg_only P) -> lcc_wellMade P" '(iand (iand (Lsyl anl anr) anl) (Lsyl anr anr)))
		(def F local lccMeant ((I Q class) (dummy p set)) wff #"E. p lcc_means (sxd_bytes I) p Q")
		(theorem F lccMeantBack ((I Q class) (bound p set)) #"E. p lcc_means (sxd_bytes I) p Q -> lccMeant I Q" 'Lid)
		(theorem F lccMeans ((I Q class)) #"sx_isList abs_byte I /\ lps_text I = sx_Some Q -> lccMeant I Q"
			(open 'lphText (list '(p1) `(Lsyl (!! lccMeantBack p1) ,(ex '(p1)
				`(iand (iand ,(fst 'anr) (Lsyl lccTyped anl)) (iand ,(snd 'anr) (Lsyl (!! lccWellMade s1) (iand (Lsyl lcc_definedOf ,(snd 'anr)) (Lsyl (!! lccMade s1) anl))))))))))
		(theorem F pub lcc_pushed ((I Q class) (bound p set)) #"sx_isList abs_byte I /\ lps_text I = sx_Some Q -> E. p lcc_means (sxd_bytes I) p Q" 'lccMeans)
		(def F local lccStarts ((E S class)) wff #"S = lm_ev E mz (pr lm_kRun mz)")
		(theorem F lccStartsC ((E S T class)) #"S = T -> (lccStarts E S <-> lccStarts E T)" (proof (by congr)))
		(theorem F lccStartsAt ((E class) (s set)) #"s ec. lm_start E <-> lccStarts E s" '(ax_mp mEqId (!! indBeta t1 lccStartsC)))
		(theorem F pub lcc_mayStop ((P O class) (e set)) #"mz e. lm_limited P O e"
			`(ax_mp tru (!! opsUse s (La1i ,(tset '(0 e 0 (6 . 0) . 0))) (!! opsUse h (La1i ,(num-set 0))
				(sylc xElL anr (Lsyl sx_elOf (Lsyl xTrace0 (iand (Lsyl (bi2i lccStartsAt) ,(at 2 1)) anr))))))))))
