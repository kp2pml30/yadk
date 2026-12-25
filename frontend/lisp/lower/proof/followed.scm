# What the proof of a program asks of the machine of the calls
(define-library (frontend lisp lower proof followed)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(prefix (only (frontend lisp compiler defined) F) frontend/lisp/compiler/defined:)
		(prefix (only (frontend lisp lower proof exits) F) frontend/lisp/lower/proof/exits:)
		(prefix (only (frontend lisp lower proof entered) F) frontend/lisp/lower/proof/entered:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/followed"))
		(import-unit F frontend/lisp/compiler/defined:F)
		(import-unit F frontend/lisp/lower/proof/exits:F)
		(import-unit F frontend/lisp/lower/proof/entered:F)
		(define V 'xSetS)

		(define M "(ll_step lp_table lp_operations W)")
		(define I "(lz_callStart (ll_start W))")
		(define T (str "(lz_callStep E0 " M ")"))
		(theorem F lzwfStuck ((M class) (s set) (bound y set)) #"~ run_ub M s -> s = mz \/ E. y pr s y e. M"
			'(casesd (exp (orld anr)) (exp (orrd (casesd (exp anr) (exp (sylc absurd (Lsyl anl anl) (iand (Lsyl anr anl) anr))))))))
		(theorem F lzwfDefined ((W class) (bound h b set)) (str "lcc_defined W -> skr_reach (ll_start W) " M " b h -> ~ run_ub " M " b") (all-of '(h b) 'Lid))
		(theorem F lzwfReachC ((I T B D class) (h set)) #"B = D -> (skr_reach I T B h <-> skr_reach I T D h)" (proof (by congr)))
		(theorem F lzwfReachP ((E I S class) (s g h set) (bound p j set)) #"skr_reach (lz_callStart I) (lz_callStep E S) (pr s (pr g g)) h -> E. j skr_reach I S s j"
			`(!! opsUse p (La1i ,(pS V V)) (Lmpd (mpbird (Lsyl lzwfReachC (Lsyl xEq2 anr)) anl) (La1i (!! lz_callsReach j)))))
		(theorem F lzwfStep ((W E0 class) (bound s g h j p y set)) (str "lcc_defined W /\\ skr_reach " I " " T " (pr s (pr g g)) h -> s = mz \\/ E. y pr s y e. " M)
			`(Lsyl (!! lzwfStuck y) ,(uses '(j) '(Lsyl (!! lzwfReachP p j) anr) '(Lmpd anr (Lsyl (!! lzwfDefined j s) (Lsyl anl anl))))))
		(theorem F lzwfFollowsI ((I T M class) (bound s g h y set))
			#"lz_quiet T M /\ A. s A. g A. h (skr_reach I T (pr s (pr g g)) h -> s = mz \/ E. y pr s y e. M) -> lz_follows I T M" 'Lid)
		(theorem F lzwfFollows ((W E0 class) (bound s g h j p y set)) (str "lcc_defined W -> lz_follows " I " " T " " M)
			'(Lsyl (!! lzwfFollowsI s g h y) (iand (La1i lz_quietCalls) (!! iald s (!! iald g (!! iald h (exp (!! lzwfStep s g h j p y))))))))
		(theorem F pub lz_callsFollow ((W E0 class)) (str "lcc_defined W -> lz_follows " I " " T " " M) '(!! lzwfFollows s g h j p y))

		(theorem F lzwfStopsI ((U I T P Y C L S class) (bound h m e set)) #"A. h A. m A. e lz_goes U I T P Y C L h m e lzb_1 S -> lz_stops U I T P Y C L S" 'Lid)
		(theorem F lzwfStopsAllI ((U I T P Y C L M class) (bound s set)) #"A. s (lz_mayStop M s -> lz_stops U I T P Y C L s) -> lz_stopsAll U I T P Y C L M" 'Lid)
		(theorem F lzwfStops ((U I P Y C L W E0 class) (bound s h m e set)) #"lz_hasEnds E0 -> lz_stopsAll U I (lz_callStep E0 W) P Y C L W"
			'(Lsyl (!! lzwfStopsAllI s) (!! iald s (exp (Lsyl (!! lzwfStopsI h m e) (!! iald h (!! iald m (!! iald e lz_stopGoes))))))))
		(theorem F pub lz_hostStops ((U I P Y C L W E0 class)) #"lz_hasEnds E0 -> lz_stopsAll U I (lz_callStep E0 W) P Y C L W" '(!! lzwfStops s h m e))

		(theorem F lzwfSomeC ((A B class)) #"A = B -> sx_Some A = sx_Some B" (proof (by congr)))
		(theorem F pub lz_outputEntry ((Q R class) (bound e set)) #"sx_isList sxt_LBlock Q /\ s_lz_lower s_lz_run Q = sx_Some R -> E. e s_lz_place sx_Z (lz_places Q) = sx_Some e"
			(map-ex '(e) `(Lsyl sx_elSet (Lsyl sx_isNat_el ,(pth 'lznParts 'anl 'anl 'anr 'anr)))
				`(mEqTrd (Lsyl (mEqTrd (opsSym ,(pth 'lznParts 'anl 'anl 'anl 'anr)) ,(pth 'lznParts 'anl 'anl 'anr 'anl)) anl) (opsSym (Lsyl lzwfSomeC anr)))))
))
