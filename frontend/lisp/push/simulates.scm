# The simulation: each run of a good program of the dialect is one of the expression that it is good for
(define-library (frontend lisp push simulates)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset the)
		(prefix (only (frontend lisp push errors) F) frontend/lisp/push/errors:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/simulates"))
		(import-unit F frontend/lisp/push/errors:F)
		(define forms (fold cons 1 (iota 2 1 9)))

		# -- Every state but the end has a step, and the meaning is not at its end
		(def F local lrwLives ((X Y class)) wff #"X = mz /\ Y = mz \/ ~ Y = mz")
		(theorem F lrwNever ((G A wff) (h #"G /\ A -> mz = u1")) #"G -> ~ A" `(Lsyl inot (exp (sylc absurd (La1i ,(ne 0 1)) h))))
		(theorem F lrwEvNo ((y e h a k set)) #"y = lm_ev e h (pr a k) /\ y = mz -> mz = u1" (proof (by decide)))
		(theorem F lrwEv ((y e h b m c set)) #"y = lm_ev e h (pr (lm_kArg b m) c) -> ~ y = mz"
			`(!! opsUse a1 (La1i ,(tset '(2 b . m))) (lrwNever (Lsyl lrwEvNo (iand
				,(tr (fst 'anl) `(sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,(sym (snd 'anl)) ,refl))))) anr)))))
		(theorem F lrwRtNo ((y v k set)) #"y = lm_rt (lm_one v) k /\ y = mz -> mz = u1" (proof (by decide)))
		(theorem F lrwRt ((y v k set)) #"y = lm_rt (lm_one v) k -> ~ y = mz" '(lrwNever lrwRtNo))
		(theorem F lrwApNo ((y f a k set)) #"y = lm_ap f a k /\ y = mz -> mz = u1" (proof (by decide)))
		(theorem F lrwAp ((y f a k set)) #"y = lm_ap f a k -> ~ y = mz" '(lrwNever lrwApNo))
		(theorem F lrwDoesNo ((P M D J class) (y set)) #"lpm_does P M D J y /\ y = mz -> mz = u1"
			(proof (by decide lpm_names lpm_cont lpm_waits lpg_spine lpg_expr)))
		(theorem F lrwDoes ((P M D J class) (y set)) #"lpm_does P M D J y -> ~ y = mz" '(lrwNever lrwDoesNo))
		(theorem F lrwChosen ((P M D V J K class) (y set)) #"lpm_chosen P M D V J K y -> ~ y = mz"
			(cases* 'Lid '(Lsyl lrwDoes (Lsyl anr anr)) '(Lsyl lrwDoes (Lsyl anr anr))))
		(theorem F lrwOn ((P M class) (x y set)) #"pr x y e. lpm_states P M -> x = mz /\ y = mz \/ ~ y = mz"
			(with-dummies (b1 b2 b3 b4 b5 b6 b7) (split forms '(Lsyl lpjCases Lid)
				(λ (i p d)
					(case i
						((1) (open p (list '(d0 j0) '(orrd (Lsyl lrwDoes (Lsyl anr anr))))))
						((2) (open p (list '(d0 k0 f0 u0 v0 w0 c0) `(orrd (Lsyl lrwRt ,(fst (snd (snd 'anr))))))))
						((3) (open p (list '(d0 z0 f0 j0 k0 v0) `(orrd (Lsyl lrwChosen (Lsyl (! lpxArmsAt _ _ _ _ _ _ _ _ x) ,(snd (snd 'anr))))))))
						((4) (open p (list '(d0 z0 j0 k0 v0) `(orrd ,(cases* (snd (snd 'anr)) '(Lsyl lrwDoes (Lsyl anr anr)) '(Lsyl lrwDoes (Lsyl anr anr)))))))
						((5) (open p (list '(d0 f0 o0 j0 e0 s0 g0 a0 h0 b0 m0 c0) `(orrd (Lsyl lrwEv ,(fst (snd (snd (snd 'anr)))))))))
						((6) (open p (list '(v0 w0 u0 k0) `(orrd (Lsyl lrwRt ,(fst (snd 'anr)))))))
						((7) (open p (list '(v0 w0 a0 b0 u0 k0) `(orrd (Lsyl lrwAp ,(fst (snd 'anr)))))))
						(else `(orld ,p)))))))

		# -- The steps of the dialect
		(def F local lrwSteps ((Q P S E T class) (dummy m n set)) wff
			(str "(ll_go Q P S E T \\/ ((ll_hands S /\\ ~ ll_goes Q P S) /\\ (E. m E. n (bytes_seq m n /\\ E = lm_err m) /\\ T = mz))) \\/ "
				"(ll_goes Q P S \\/ ll_hands S) /\\ (E = lm_gaveUp /\\ T = mz)"))
		(def F local lrwStep ((Q P S Y class) (dummy e t set)) wff #"E. e E. t (Y = pr e t /\ lrwSteps Q P S e t)")
		(theorem F lrwStepC ((Q P S Y T Z class)) #"S = T /\ Y = Z -> (lrwStep Q P S Y <-> lrwStep Q P T Z)" (proof (by congr)))
		(theorem F lrwStepsC ((Q P S E T F U class)) #"E = F /\ T = U -> (lrwSteps Q P S E T <-> lrwSteps Q P S F U)" (proof (by congr)))
		(theorem F lrwEdge ((Q P class) (s y set)) #"iterEdge s y (ll_step Q P) <-> lrwStep Q P s y"
			(with-dummies (d1 d2 d3 d4) `(!! relationAt a1 b1 (exp (Lsyl lrwStepC (iand ,(eqs 'anl) ,(eqs 'anr)))))))
		(define named `(sylc xPairEq ,refl anr))
		(theorem F lrwOut ((Q P class) (s e t set)) #"pr s (pr e t) e. ll_step Q P -> lrwSteps Q P s e t"
			`(!! opsUse y1 (La1i ,(tset '(e . t)))
				,(open `(Lsyl (bi1i lrwEdge) (Lsyl (bi2i xEdge) (sylc xElL (opsSym ,named) anl)))
					(list '(e1 t1)
						`(mpbird (Lsyl lrwStepsC (xInjD xSetS xSetS xSetS xSetS ,(tr (sym (at 2 1)) (fst 'anr)))) ,(snd 'anr))))))
		(theorem F lrwIn ((Q P class) (s e t set)) #"lrwSteps Q P s e t -> pr s (pr e t) e. ll_step Q P"
			`(!! opsUse y1 (La1i ,(tset '(e . t))) (!! opsUse e1 (La1i xSetS) (!! opsUse t1 (La1i xSetS)
				(sylc xElL (sylc xPairEq ,refl ,(at 3 1)) (Lsyl (bi1i xEdge) (Lsyl (bi2i lrwEdge)
					,(ex '(e1 t1)
						`(iand ,(tr (at 3 1) `(sylc xPairEq ,(sym (at 3 2)) ,(sym (at 3 3))))
							(mpbird (Lsyl lrwStepsC (iand ,(at 3 2) ,(at 3 3))) ,(up 3)))))))))))

		# -- 1 step
		(def F local lrwSim ((Q P M class) (y set) (E T class) (dummy u p q set)) wff
			(str "E. u (abp_simSilentRun (lm_stepLimited Q) y u /\\ (E = mz /\\ pr T u e. lpm_states P M \\/ run_ub (lm_stepLimited Q) u)) \\/ "
				"E. u E. p E. q (((abp_simSilentRun (lm_stepLimited Q) y u /\\ pr u (pr E p) e. lm_stepLimited Q) /\\ abp_simSilentRun (lm_stepLimited Q) p q) /\\ "
				"(pr T q e. lpm_states P M \\/ run_ub (lm_stepLimited Q) q))"))
		(theorem F lrwSilent ((Q P M class) (y e t set)) #"e = mz /\ lpkMeets Q P M y t -> lrwSim Q P M y e t"
			(with-dummies (p1 q1) (open (snd 'Lid)
				(list '(z1)
					(open (fst 'anr)
						(list '(b1 d1)
							`(!! opsUse u1 (La1i xSetS)
								(orld ,(ex '(u1) `(iand
									(mpbid (Lsyl lpuRunC (iand ,(fst (fst (at 2 1))) ,(tr (snd (fst (at 2 1))) (sym (at 2 2))))) ,(snd (at 2 1)))
									(orld (iand ,(fst (up 3)) (sylc xElL (sylc xPairEq ,refl ,(sym (at 2 2))) ,(snd (at 3 1)))))))))))))))
		(theorem F lrwOne ((Q P M class) (y e t z set)) #"pr y (pr e z) e. lm_stepLimited Q /\ pr t z e. lpm_states P M -> lrwSim Q P M y e t"
			`(!! opsUse u1 (La1i xSetS) (!! opsUse p1 (La1i xSetS) (!! opsUse q1 (La1i xSetS)
				(orrd ,(ex '(u1 p1 q1)
					`(iand
						(iand (iand (Lsyl abp_simSilent0 ,(at 3 1))
							(sylc xElL (sylc xPairEq ,(sym (at 3 1)) (sylc xPairEq ,refl ,(sym (at 3 2)))) ,(fst (up 3))))
							(Lsyl abp_simSilent0 ,(tr (at 3 3) (sym (at 3 2)))))
						(orld (sylc xElL (sylc xPairEq ,refl ,(sym (at 3 3))) ,(snd (up 3)))))))))))
		(def F local lrwMoves ((Q Y class) (dummy f u set)) wff #"E. f E. u lm_go Q Y f u")
		(theorem F lrwStuck ((P M class) (x y set))
			#"(lpg_lambdas P M /\ pr x y e. lpm_states P M) /\ ~ ll_goes lp_table P x -> ~ lrwMoves lp_table y"
			`(Lsyl inot (exp ,(open 'anr (list '(f1 u1)`(sylc absurd ,(snd (fst (up 1))) (Lsyl lqeGoes (iand ,(fst (fst (up 1))) anr))))))))
		(theorem F lrwNoHands ((x set)) #"x = mz /\ ll_hands x -> mz = u1" (proof (by decide)))
		(theorem F lrwNotEnd ((Q P class) (x y set)) #"(x = mz /\ y = mz \/ ~ y = mz) /\ (ll_goes Q P x \/ ll_hands x) -> ~ y = mz"
			(cases* 'anl
				`(sylc absurd (La1i ,(ne 0 1)) ,(cases* (snd 'anl)
					(open 'anr (list '(e1 t1) `(Lsyl lptEnd (iand ,(fst (at 3 1)) anr))))
					`(Lsyl lrwNoHands (iand ,(fst (at 2 1)) anr))))
				'anr))
		(theorem F lrwMatch ((P M class) (x y e t set))
			#"((lpg_only P /\ lpg_lambdas P M) /\ pr x y e. lpm_states P M) /\ pr x (pr e t) e. ll_step lp_table P -> lrwSim lp_table P M y e t"
			(let ((not-end (λ (d how) `(Lsyl (! lrwNotEnd lp_table P x _) (iand (Lsyl lrwOn ,(snd (fst (up d)))) ,how)))))
				(with-dummies (m1 n1 m2 n2) (split '((1 . 2) . 3) '(Lsyl lrwOut anr)
					(λ (i p d)
						(case i
							((1)
								(cases* `(Lsyl lqtStep (iand ,(fst (up d)) ,p))
									'(Lsyl lrwSilent anr)
									(open 'anr (list '(z1) `(Lsyl lrwOne (iand (Lsyl lpuGoes ,(fst 'anr)) ,(snd 'anr)))))))
							((2)
								`(!! opsUse z1 (La1i ,(tset 0)) (Lsyl lrwOne (iand
									(sylc xElL (sylc xPairEq ,refl (sylc xPairEq ,refl ,(tr (snd (snd (down p))) (sym 'anr))))
										(Lsyl lpuStep (mpbird (Lsyl (lmStepAt xSetS) ,refl) (orrd (iand
											(iand ,(not-end (+ d 1) `(orrd ,(fst (fst (down p)))))
												(Lsyl lrwStuck (iand (iand ,(snd (fst (fst (up (+ d 1))))) ,(snd (fst (up (+ d 1))))) ,(snd (fst (down p))))))
											,(snd (down p)))))))
									(Lsyl lpjOfEnd (iand ,(snd (snd (down p))) anr))))))
							(else
								`(!! opsUse z1 (La1i ,(tset 0)) (Lsyl lrwOne (iand
									(sylc xElL (sylc xPairEq ,refl (sylc xPairEq ,(sym (fst (snd (down p)))) ,(sym 'anr)))
										(Lsyl lpuGivesUp ,(not-end (+ d 1) (fst (down p)))))
									(Lsyl lpjOfEnd (iand ,(snd (snd (down p))) anr))))))))))))
		(theorem F lrwHandsRt ((x v u set)) #"x = lm_rt (lm_one v) u -> ll_hands x" (proof (by decide)))
		(theorem F lrwHandsAp ((x v a u set)) #"x = lm_ap v a u -> ll_hands x" (proof (by decide)))
		(theorem F lrwAlive ((P M class) (x y set))
			#"lpg_lambdas P M /\ pr x y e. lpm_states P M -> x = mz \/ (ll_goes lp_table P x \/ ll_hands x)"
			(let ((goes (λ (p) `(orrd (orld ,p)))) (hands (λ (p) `(orrd (orrd ,p)))))
				(split forms '(Lsyl lpjCases anr)
					(λ (i p d)
						(case i
							((1) (goes `(Lsyl lqwRun (iand ,(fst (up d)) ,p))))
							((2) (goes `(Lsyl lqwReturn ,p)))
							((3) (goes `(Lsyl lqwChoose ,p)))
							((4) (goes `(Lsyl lqwBranch ,p)))
							((5) (goes `(Lsyl lqwLetState (iand ,(fst (up d)) ,p))))
							((6) (open p (list '(v0 w0 u0 k0) (hands `(Lsyl lrwHandsRt ,(fst 'anr))))))
							((7) (open p (list '(v0 w0 a0 c0 u0 k0) (hands `(Lsyl lrwHandsAp ,(fst 'anr))))))
							(else `(orld ,(fst p))))))))
		(def F local lrwUb ((S class) (s set) (dummy p set)) wff #"~ s = mz /\ ~ E. p pr s p e. S")
		(def F local lrwHas ((S class) (s set) (dummy p set)) wff #"E. p pr s p e. S")
		(theorem F lrwGives ((P class) (x set)) #"ll_goes lp_table P x \/ ll_hands x -> lrwHas (ll_step lp_table P) x"
			(with-dummies (m1 n1) `(!! opsUse p1 (La1i ,(tset '((4 . 0) . 0))) (!! opsUse e1 (La1i ,(tset '(4 . 0))) (!! opsUse t1 (La1i ,(tset 0))
				,(ex '(p1) `(sylc xElL (sylc xPairEq ,refl ,(tr `(sylc xPairEq ,(at 3 2) ,(at 3 3)) (sym (at 3 1))))
					(Lsyl lrwIn (orrd (iand ,(up 3) (iand ,(at 3 2) ,(at 3 3))))))))))))
		(theorem F lrwDefined ((P M class) (x y set) (A wff))
			#"(lpg_lambdas P M /\ pr x y e. lpm_states P M) /\ run_ub (ll_step lp_table P) x -> A"
			(with-dummies (p1 p2) `(sylc absurd ,(snd 'anr) (Lsyl lrwGives ,(cases* '(Lsyl lrwAlive anl) `(sylc absurd ,(fst (snd (up 1))) anr) 'anr)))))

		# -- The start
		(def F local lrwMeant ((A E S class) (dummy a set)) wff #"E. a (a ec. A /\ S = lm_ev E (yb_set mz mz a) mz)")
		(theorem F lrwMeantC ((A E S T class)) #"S = T -> (lrwMeant A E S <-> lrwMeant A E T)" (proof (by congr)))
		(theorem F lrwMeantAt ((A E class) (s set)) #"s ec. lm_start A E <-> lrwMeant A E s" (with-dummies (a1) '(ax_mp mEqId (!! indBeta t1 lrwMeantC))))
		(def F local lrwBegun ((A P S class) (dummy a k set)) wff
			#"E. a E. k (a ec. A /\ (ll_enters P mz (ll_entry (lm_one (ll_args (lm_one a))) mz) k /\ S = ll_run (ll_entry (lm_one (ll_args (lm_one a))) mz) k))")
		(theorem F lrwBegunC ((A P S T class)) #"S = T -> (lrwBegun A P S <-> lrwBegun A P T)" (proof (by congr)))
		(theorem F lrwBegunAt ((A P class) (s set)) #"s ec. ll_start A P <-> lrwBegun A P s" (with-dummies (a1 k1) '(ax_mp mEqId (!! indBeta t1 lrwBegunC))))
		(theorem F lrwWorldC ((A B class)) #"A = B -> (A = lp_sys <-> B = lp_sys)" (proof (by congr)))
		(theorem F lrwWorld ((a set)) #"a ec. lm_world -> a = lp_sys" '(bi1i (ax_mp mEqId (!! indBeta t1 lrwWorldC))))
		(theorem F lrwEnv ((M class) (a c g h set))
			#"a = lp_sys /\ ((c = lm_one a /\ g = lm_nil) /\ h = yb_set mz mz a) -> lpr_env M (lpr_args (lm_qArg mz lm_qEnd) mz) (lm_pair (ll_args c) g) h"
			`(!! opsUse q1 (La1i ,(tset '(2 0 0 . 0))) (!! opsUse s1 (La1i ,(tset 0)) (!! opsUse z1 (La1i ,(tset 0)) (!! opsUse n1 (La1i ,(tset '(0 . 0)))
				,(let ((a-is (fst (up 4))) (c-is (fst (fst (snd (up 4))))) (g-is (snd (fst (snd (up 4))))) (h-is (snd (snd (up 4)))))
					`(mpbid (Lsyl lpoEnvC (iand ,refl (iand (sylc xPairEq (sylc xPairEq ,refl ,(at 4 1)) ,(at 4 2)) (iand ,refl ,refl))))
						(Lsyl lpiArgs (iand
							(iand
								(mpbird (Lsyl lpoValueC (iand ,refl (iand
										,(tr c-is `(sylc xPairEq ,refl (sylc xPairEq ,refl ,(sym (at 4 4)))))
										,(tr c-is `(sylc xPairEq ,refl (sylc xPairEq ,refl ,(sym (at 4 4))))))))
									(Lsyl lpiPair (iand (Lsyl lpiPlain (Lsyl lqkSys ,a-is)) (Lsyl lpiPlain (Lsyl lpyNilPlain ,(at 4 4))))))
								(mpbird (Lsyl lpoEnvC (iand ,refl (iand ,(at 4 2) (iand ,g-is ,(at 4 3))))) (La1i lpiNil)))
							(mpbird (Lsyl lpiBindsC (iand ,(at 4 1) (iand ,c-is (iand ,(at 4 3) ,refl))))
								(Lsyl (bi2i (lmBind1 ,(tset 0) xSetS ,(tset 0))) ,h-is)))))))))))
		(theorem F lrwEntryC ((G H J K class)) #"G = H /\ J = K -> ll_entry G J = ll_entry H K" (proof (by congr)))
		(def F local lrwMain ((P M E J class)) wff
			#"pr mz (pr lpd_body J) e. P /\ lpg_expr P M E (lpr_args (lm_qArg mz lm_qEnd) mz) mz u1 u2 J")
		(theorem F lrwEntersMain ((P G K class) (j set) (hg #"xSet G") (hk #"xSet K")) #"pr mz (pr lpd_body j) e. P -> ll_enters P mz (ll_entry G K) j"
			`(sylc xElL (sylc xPairEq ,refl (sylc xPairEq ,(sym '(La1i (lpoEntryTypes hg hk))) ,refl)) Lid))
		(theorem F lrwStarts ((P M class) (e j a k t g n h set))
			(str #"((lpg_only P /\ lrwMain P M e j) /\ (a = lp_sys /\ (g = lm_one (ll_args (lm_one a)) /\ (n = mz /\ h = yb_set mz mz a)))) /\ "
				#"(ll_enters P mz (ll_entry g n) k /\ t = ll_run (ll_entry g n) k) -> pr t (lm_ev e h n) e. lpm_states P M")
			(let ((entry `(smSetSet (smSetSet ,(tset 0) ,(tset '(0 (4 . 0) . g))) ,(tset '(1 (5 . 0) . n)))) (main (snd (fst 'anl))) (are (snd 'anl)))
				`(Lsyl (lpkRunTo ,entry xSetS ,(tset '(0 e h . n))) (iand
					,(tr (snd 'anr) `(sylc xPairEq ,refl (sylc xPairEq ,refl
						(!! opsUse b1 (La1i ,(tset 0))
							,(let ((typed (λ (p) `(mpbird (Lsyl lptEntersC (iand ,refl (iand anr (iand ,refl ,refl)))) ,(down p)))))
								`(Lsyl (lqcEntersSame ,entry) (iand ,(down (fst (fst 'anl)))
									(iand ,(typed (fst 'anr)) ,(typed `(Lsyl (lrwEntersMain xSetS xSetS) ,(fst main)))))))))))
					(!! opsUse s1 (La1i ,(tset '((0 2 0 0 . 0) . 0))) (!! opsUse c1 (La1i ,(tset '(2 a 0 . 0))) (!! opsUse i1 (La1i ,(tset '(0 . 0)))
						(Lsyl lqcDoes (iand
							(iand
								(Lsyl lqcEntry (mpbird (Lsyl lpoEnvC (iand ,refl (iand ,(at 3 1) (iand
										,(tr (fst (snd (down (down (down are))))) `(sylc xPairEq ,refl (sylc xPairEq (sylc xPairEq ,refl ,(sym (at 3 2))) ,(sym (at 3 3)))))
										,refl))))
									(Lsyl lrwEnv (iand ,(fst (downs 3 are)) (iand (iand ,(at 3 2) ,(at 3 3)) ,(snd (snd (snd (downs 3 are)))))))))
								(mpbird (Lsyl lpcContC (iand ,(fst (snd (snd (downs 3 are)))) ,(fst (snd (snd (downs 3 are)))))) (La1i lpcNone)))
							(iand (mpbird (Lsyl lpoExprC (iand ,refl (iand ,(at 3 1) (iand ,refl (iand ,refl (iand ,refl ,refl)))))) ,(snd (downs 3 main))) ,refl))))))))))

		# -- All runs. The facts about P, D of them later
		(theorem F lrwOnly ((P E class)) #"lpg_program P E -> lpg_only P" (with-dummies (m1 j1) 'anl))
		(define (only d) `(Lsyl lrwOnly ,(up (+ d 2))))
		(define (lambdas d) (fst (at (+ d 2) 1)))
		(define (main d) (at (+ d 2) 2))
		(def F local lrwMains ((P M E class) (dummy j set)) wff #"E. j lrwMain P M E j")
		(theorem F lrwMainsIs ((P M E class) (bound j set)) #"E. j lrwMain P M E j -> lrwMains P M E" 'Lid)
		(def F local lrwSome ((S class) (dummy s set)) wff #"E. s s ec. S")
		(theorem F lrwSomeIs ((S class) (bound s set)) #"E. s s ec. S -> lrwSome S" 'Lid)
		(theorem F pub lpg_refines((P class) (e set)) #"lpg_program P e -> refines (ll_traces lp_table lm_world P) (lm_limited lp_table lm_world e)"
			(let ((args '(2 (0 2 a2 0 . 0) 0 . 0)))
				(open '(Lsyl anr Lid)
					(list '(m0)
						(open '(Lsyl (!! lrwMainsIs j9) (Lsyl anr anr))
							(list '(j0)
								`(!! abp_simRefinesRun a1 b1 c1 e1 u1 p1 q1
									(exp ,(open '(Lsyl (!! lrwSomeIs b1) anr)
										(list '(b2)
											(open '(Lsyl (bi1i lrwMeantAt) anr)
												(list '(a2)
													`(!! xPut a1 (xSetP ,(tset 0) (xSetP (smSetSet (smSetSet ,(tset 0) ,(tset `(0 (4 . 0) . ,args))) ,(tset '(1 (5 . 0) . 0))) xSetS))
														(Lsyl (bi2i lrwBegunAt) ,(ex '(a2 j0)
															`(iand ,(fst (at 2 1)) (iand (Lsyl (lrwEntersMain ,(tset args) ,(tset 0)) ,(fst (main 4))) anr))))))))))
									(exp ,(open '(Lsyl (bi1i lrwBegunAt) anr)
										(list '(a2 k2)
											`(!! opsUse g1 (La1i ,(tset args)) (!! opsUse n1 (La1i ,(tset 0)) (!! opsUse h1 (La1i (smSetSet ,(tset 0) ,(tset '(0 . a2))))
												(!! xPut b1 ,(tset '(0 e h1 . n1))
													,(let* ((begun (at 5 1)) (g-is (at 5 2)) (n-is (at 5 3)) (h-is (at 5 4)) (entry-is `(Lsyl lrwEntryC (iand ,g-is ,n-is))))
														`(iand
															(Lsyl (bi2i lrwMeantAt) ,(ex '(a2)
																`(iand ,(fst begun) ,(tr 'anr `(sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,h-is ,n-is)))))))
															(sylc xElL (sylc xPairEq ,refl ,(sym 'anr)) (Lsyl lrwStarts (iand
																(iand (iand ,(only 6) ,(main 6)) (iand (Lsyl lrwWorld ,(fst begun)) (iand ,g-is (iand ,n-is ,h-is))))
																(iand
																	(mpbird (Lsyl lptEntersC (iand ,refl (iand ,refl (iand ,entry-is ,refl)))) ,(fst (snd begun)))
																	,(tr (snd (snd begun)) `(sylc xPairEq ,refl (sylc xPairEq ,(sym entry-is) ,refl))))))))))))))))
									(exp (exp (Lsyl lrwDefined (iand (iand ,(lambdas 2) ,(at 2 1)) anr))))
									(exp (exp (Lsyl lrwMatch (iand (iand (iand ,(only 2) ,(lambdas 2)) ,(at 2 1)) anr)))))))))))))
