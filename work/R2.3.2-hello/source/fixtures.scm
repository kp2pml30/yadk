# Transpiled once from R2.3.2-hello/source/fixtures.mm1 at ef2e09789300; this is the source
(define-library (R2.3.2-hello source fixtures)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2-hello source fixtureRules) F) R2.3.2-hello/source/fixtureRules:)
		(prefix (only (R2.3.2-hello source images) F) R2.3.2-hello/source/images:)
		(prefix (only (R2.3.2-hello source fixtureTraces) F) R2.3.2-hello/source/fixtureTraces:))
	(export F)
	(begin
		(define F (unit "R2.3.2-hello/source/fixtures"))
		(import-unit F R2.3.2-hello/source/fixtureRules:F)
		(import-unit F R2.3.2-hello/source/images:F)
		(import-unit F R2.3.2-hello/source/fixtureTraces:F)
		(def F fix_helloRun ((s h z n o tr set) (R D class) (dummy t x set)) wff
			#"src_write s h z n tr img_hello R D x t (src_exit o z t)")
		(def F fix_twoRun ((s h z f u o tr set) (R D S F class) (dummy q t x y set)) wff
			#"src_write s h f f tr img_head R D x t (src_write s h z f t img_tail S F y q (src_exit o u q))")
		(def F local fix_last ((s h z n b o tr set) (B R D class) (dummy t x set)) wff
			#"src_write s h z n tr B R D x t (src_exit o b t)")
		(theorem F fix_lastProgress
			((G wff) (s h z n b set) (B R D class) (bound o tr set) (q #"G -> sys_request s h z n B")
				(r #"G -> sys_response B n R D"))
			#"G -> E. o E. tr fix_last s h z n b o tr B R D"
			(fresh
				'(!! fix_push o t (La1i (!! src_exitProgress o t)) (sylc (!! src_ignoreProgress tr x t) q r))))
		(theorem F pub fix_helloProgress ((s h z n set) (R D class) (bound o tr set))
			#"sys_request s h z n img_hello -> sys_response img_hello n R D -> E. o E. tr fix_helloRun s h z n o tr R D"
			(fresh '(exp @ ! fix_lastProgress _ s h z n z img_hello R D o tr anl anr)))
		(theorem F pub fix_twoProgress ((s h z f u set) (R D S F class) (bound o tr set))
			#"(sys_request s h f f img_head /\ sys_request s h z f img_tail) -> (sys_response img_head f R D /\ sys_response img_tail f S F) -> E. o E. tr fix_twoRun s h z f u o tr R D S F"
			(fresh
				'(exp @ !! fix_push o t (! fix_lastProgress _ s h z f u img_tail S F o t anlr anrr)
					(sylc (!! src_ignoreProgress tr x t) anll anrl))))
		(theorem F pub fix_helloInv ((s h z n o tr set) (R D class))
			#"z = mz -> fix_helloRun s h z n o tr R D -> (yX o z /\ fix_oneTrace tr img_hello R D)"
			(fresh
				'(exp @ iand
					(sylc fix_goodExit (Lsyl orr (Lsyl (fix_bit word_tag0Nat word_bound0w1) anl))
						(Lsyl (!! fix_cont x t anr) anr)) (Lsyl (!! fix_cons e x t anl) anr))))
		(theorem F pub fix_twoInv ((s h z f u o tr set) (R D S F class))
			#"u = c1 -> fix_twoRun s h z f u o tr R D S F -> (yX o u /\ fix_twoTrace tr img_head R D img_tail S F)"
			(fresh
				'(exp @ iand
					(sylc fix_goodExit (Lsyl orl (Lsyl (fix_bit word_tag1Nat word_bound1w1) anl))
						(Lsyl (!! fix_cont x t @ !! fix_cont y q anr) anr))
					(Lsyl (!! fix_cons e x t @ !! fix_cons j y q anl) anr))))
		(theorem F pub fix_helloWorldRun ((h z n set) (R D class) (bound s o tr set))
			#"(z = mz /\ n = img_12) -> sys_response img_hello n R D -> E. s E. o E. tr fix_helloRun s h z n o tr R D"
			'(exp @ Lmpd (sylc (!! img_helloWorld s) anll anlr) @ !! eximd s @ exp @ sylc
				(!! fix_helloProgress o tr) anr anlr))
		(theorem F pub fix_twoWorldRun ((h z f u set) (R D S F class) (bound s o tr set))
			#"(z = mz /\ f = img_5 /\ u = c1) -> (sys_response img_head f R D /\ sys_response img_tail f S F) -> E. s E. o E. tr fix_twoRun s h z f u o tr R D S F"
			'(exp @ Lmpd (sylc (!! img_twoWorld s) an3l anllr) @ !! eximd s @ exp @ sylc
				(!! fix_twoProgress o tr) anr anlr))))
