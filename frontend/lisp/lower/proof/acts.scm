# What the dialect does with the action that the runner gets
(define-library (frontend lisp lower proof acts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(prefix (only (frontend lisp push steps) F) frontend/lisp/push/steps:)
		(prefix (only (frontend lisp lower proof linked) F) frontend/lisp/lower/proof/linked:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/acts"))
		(import-unit F frontend/lisp/push/steps:F)
		(import-unit F frontend/lisp/lower/proof/linked:F)
		(define V 'xSetS)
		(def F lz_running ((S V C class)) wff #"S = lm_rt (lm_one V) (pr lm_kRun C)")
		(define tactic '(:steps (by decide ln_pure ln_bind ln_op)))

		# -- The steps, for sets

		(theorem F lzHandsRun ((s v c set)) #"lz_running s v c -> ll_hands s" '(:steps (by decide)))
		(theorem F lzPureIn ((O class) (s v c w e t set)) #"(lz_running s v c /\ v = la_pure w) /\ (e = mz /\ t = lm_rt (lm_one w) c) -> lm_runStep O s e t" tactic)
		(theorem F lzBindIn ((O class) (s v c m f e t set))
			#"(lz_running s v c /\ v = la_bind m f) /\ (e = mz /\ t = lm_rt (lm_one m) (pr lm_kRun (pr (lm_kThen f) c))) -> lm_runStep O s e t" tactic)
		(theorem F lzOpEndIn ((O class) (s v c n a e w t set))
			#"((lz_running s v c /\ v = la_op n a) /\ pr n (pr a (pr e w)) e. O) /\ (w = mz /\ t = mz) -> lm_runStep O s e t" tactic)
		(theorem F lzOpGiveIn ((O class) (s v c n a e w t set))
			#"((lz_running s v c /\ v = la_op n a) /\ (pr n (pr a (pr e w)) e. O /\ ~ w = mz)) /\ t = lm_rt w c -> lm_runStep O s e t" tactic)
		(theorem F lzRunElC ((M E T class) (s e t set)) #"e = E /\ t = T -> (pr s (pr e t) e. M <-> pr s (pr E T) e. M)" (proof (by congr)))
		(define (in p) `(Lsyl lzStepIn (Lsyl lptRunIn ,p)))
		(define RT (λ (v k) (pS (num 1) (pS (num 2) v (num 0) (num 0)) k)))
		(define KRUN (pS (num 6) (num 0)))
		# to the step with E and T, the sets of these by E-SET and T-SET, from the lemma RULE
		(define (step-to e-set t-set rule)
			(wits `((e ,e-set) (t ,t-set)) `(mpbid (Lsyl lzRunElC (iand ,(at 2 1) ,(at 2 2))) ,(in `(Lsyl ,rule (iand ,(up 2) (iand ,(at 2 1) ,(at 2 2))))))))
		(theorem F lzRunPureB ((Q O P class) (s v c w set) (bound e t set))
			#"lz_running s v c /\ v = la_pure w -> pr s (pr mz (lm_rt (lm_one w) c)) e. ll_step Q O P" (step-to (num 0) (RT V V) 'lzPureIn))
		(theorem F lzRunBindB ((Q O P class) (s v c m f set) (bound e t set))
			#"lz_running s v c /\ v = la_bind m f -> pr s (pr mz (lm_rt (lm_one m) (pr lm_kRun (pr (lm_kThen f) c)))) e. ll_step Q O P"
			(step-to (num 0) (RT V (pS KRUN (pS (num 7) V) V)) 'lzBindIn))
		(theorem F lzRunEndC ((M T class) (s e t set)) #"t = T -> (pr s (pr e t) e. M <-> pr s (pr e T) e. M)" (proof (by congr)))
		(theorem F lzRowEndC ((O W class) (n a e w set)) #"w = W -> (pr n (pr a (pr e w)) e. O <-> pr n (pr a (pr e W)) e. O)" (proof (by congr)))
		(theorem F lzRunOpEndsB ((Q O P class) (s v c n a e set) (bound w t set))
			#"(lz_running s v c /\ v = la_op n a) /\ pr n (pr a (pr e mz)) e. O -> pr s (pr e mz) e. ll_step Q O P"
			(wits `((w ,(num 0)) (t ,(num 0))) `(mpbid (Lsyl lzRunEndC ,(at 2 2)) ,(in `(Lsyl lzOpEndIn
				(iand (iand ,(fst (up 2)) (mpbird (Lsyl lzRowEndC ,(at 2 1)) ,(snd (up 2)))) (iand ,(at 2 1) ,(at 2 2))))))))
		(theorem F lzRunOpGivesB ((Q O P class) (s v c n a e w set) (bound t set))
			#"(lz_running s v c /\ v = la_op n a) /\ (pr n (pr a (pr e w)) e. O /\ ~ w = mz) -> pr s (pr e (lm_rt w c)) e. ll_step Q O P"
			(wits `((t ,(pS (num 1) V V))) `(mpbid (Lsyl lzRunEndC anr) ,(in '(Lsyl lzOpGiveIn Lid)))))
		(theorem F pub lz_runStops ((Q O P class) (s v c set)) #"lz_running s v c -> lz_mayStop (ll_step Q O P) s" '(Lsyl lz_mayStopAt (orrd lzHandsRun)))
		(theorem F pub lz_runPure ((Q O P class) (s v c w set)) #"lz_running s v c /\ v = la_pure w -> pr s (pr mz (lm_rt (lm_one w) c)) e. ll_step Q O P"
			'(!! lzRunPureB e t))
		(theorem F pub lz_runBind ((Q O P class) (s v c m f set))
			#"lz_running s v c /\ v = la_bind m f -> pr s (pr mz (lm_rt (lm_one m) (pr lm_kRun (pr (lm_kThen f) c)))) e. ll_step Q O P" '(!! lzRunBindB e t))
		(theorem F pub lz_runOpEnds ((Q O P class) (s v c n a e set))
			#"(lz_running s v c /\ v = la_op n a) /\ pr n (pr a (pr e mz)) e. O -> pr s (pr e mz) e. ll_step Q O P" '(!! lzRunOpEndsB w t))
		(theorem F pub lz_runOpGives ((Q O P class) (s v c n a e w set))
			#"(lz_running s v c /\ v = la_op n a) /\ (pr n (pr a (pr e w)) e. O /\ ~ w = mz) -> pr s (pr e (lm_rt w c)) e. ll_step Q O P" '(!! lzRunOpGivesB t))

		# -- No step

		(theorem F lzRunTyped ((O class) (s v c e t set)) #"lz_running s v c /\ lm_runStep O s e t -> lz_aTyped v" tactic)
		(theorem F lzRunName ((O class) (s v c n x e t set))
			#"(lz_running s v c /\ v = lp_typed n x) /\ lm_runStep O s e t -> n = ln_pure \/ (lz_aPair x /\ (n = ln_bind \/ n = ln_op))" tactic)
		(def F local lzHasRow ((O N A class) (dummy e w set)) wff #"E. e E. w pr N (pr A (pr e w)) e. O")
		(theorem F lzRunOpRow ((O class) (s v c n a e t set))
			#"(lz_running s v c /\ v = la_op n a) /\ lm_runStep O s e t -> lzHasRow O n a" tactic)
		(theorem F lzHasRowE ((O N A class) (bound e w set)) #"lzHasRow O N A -> E. e E. w pr N (pr A (pr e w)) e. O" 'Lid)
		(theorem F lzGoesE ((Q O P S class) (bound e t set)) #"ll_goes Q O P S -> E. e E. t ll_go Q O P S e t" 'Lid)
		(theorem F lzRunGo ((Q O P class) (s v c e t set)) #"lz_running s v c /\ ll_go Q O P s e t -> lm_runStep O s e t" 'lptRunOut)
		# no step in the state of the context, as RULE says of the context BEFORE and a step that A holds, and NOT that it doesn't
		(define (no-step running a not)
			`(Lsyl lz_mayFailAt (iand (Lsyl lzHandsRun ,running)
				(Lsyl inot (exp ,(uses '(e t) '(Lsyl (!! lzGoesE e t) anr)
					`(sylc absurd (Lsyl ,not ,(up 2)) ,(a `(Lsyl lzRunGo (iand (Lsyl ,running ,(up 2)) anr))))))))))
		(theorem F lzFailUntypedB ((Q O P class) (s v c set) (bound e t set)) #"lz_running s v c /\ ~ lz_aTyped v -> lz_mayFail (ll_step Q O P) s"
			(no-step 'anl (λ (step) `(Lsyl lzRunTyped (iand (Lsyl anl ,(up 2)) ,step))) 'anr))
		(theorem F lzFailNamedB ((Q O P class) (s v c n x set) (bound e t set))
			#"(lz_running s v c /\ v = lp_typed n x) /\ (~ n = ln_pure /\ (~ lz_aPair x \/ (~ n = ln_bind /\ ~ n = ln_op))) -> lz_mayFail (ll_step Q O P) s"
			`(Lsyl lz_mayFailAt (iand (Lsyl lzHandsRun ,(fst 'anl))
				(Lsyl inot (exp ,(uses '(e t) '(Lsyl (!! lzGoesE e t) anr)
					(let ((of (λ (d . steps) (apply pth (cons `(Lsyl anr ,(up d)) steps)))))
						(split `(Lsyl lzRunName (iand (Lsyl anl ,(up 2)) (Lsyl lzRunGo (iand ,(pth (up 2) 'anl 'anl) anr))))
							`(sylc absurd ,(of 3 'anl) anr)
							(split (of 3 'anr)
								`(sylc absurd anr ,(fst 'anlr))
								(split (snd 'anlr) `(sylc absurd ,(fst 'anlr) anr) `(sylc absurd ,(snd 'anlr) anr)))))))))))
		(theorem F lzFailOpB ((Q O P class) (s v c n a set) (bound e w x t set))
			#"(lz_running s v c /\ v = la_op n a) /\ ~ E. e E. w pr n (pr a (pr e w)) e. O -> lz_mayFail (ll_step Q O P) s"
			`(Lsyl lz_mayFailAt (iand (Lsyl lzHandsRun ,(fst 'anl))
				(Lsyl inot (exp ,(uses '(x t) '(Lsyl (!! lzGoesE x t) anr)
					`(sylc absurd (Lsyl anr ,(up 2)) (Lsyl (!! lzHasRowE e w) (Lsyl lzRunOpRow (iand (Lsyl anl ,(up 2)) (Lsyl lzRunGo (iand ,(pth (up 2) 'anl 'anl) anr))))))))))))
		(theorem F pub lz_failUntyped ((Q O P class) (s v c set)) #"lz_running s v c /\ ~ lz_aTyped v -> lz_mayFail (ll_step Q O P) s" '(!! lzFailUntypedB e t))
		(theorem F pub lz_failNamed ((Q O P class) (s v c n x set))
			#"(lz_running s v c /\ v = lp_typed n x) /\ (~ n = ln_pure /\ (~ lz_aPair x \/ (~ n = ln_bind /\ ~ n = ln_op))) -> lz_mayFail (ll_step Q O P) s"
			'(!! lzFailNamedB e t))
		(theorem F pub lz_failOp ((Q O P class) (s v c n a set) (bound e w set))
			#"(lz_running s v c /\ v = la_op n a) /\ ~ E. e E. w pr n (pr a (pr e w)) e. O -> lz_mayFail (ll_step Q O P) s" '(!! lzFailOpB e w x t))
		))
