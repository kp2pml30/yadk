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
		(define forms (fold cons 1 (iota 2 1 11)))

		# -- Every state but the end has a step, and the meaning is not at its end
		(theorem F lrwNever ((G A wff) (h #"G /\ A -> mz = u1")) #"G -> ~ A" `(Lsyl inot (exp (sylc absurd (La1i ,(ne 0 1)) h))))
		(theorem F lrwRtNo ((y v k set)) #"y = lm_rt (lm_one v) k /\ y = mz -> mz = u1" (proof (by decide)))
		(theorem F lrwRt ((y v k set)) #"y = lm_rt (lm_one v) k -> ~ y = mz" '(lrwNever lrwRtNo))
		(theorem F lrwApNo ((y f a k set)) #"y = lm_ap f a k /\ y = mz -> mz = u1" (proof (by decide)))
		(theorem F lrwAp ((y f a k set)) #"y = lm_ap f a k -> ~ y = mz" '(lrwNever lrwApNo))
		(theorem F lrwDoesNo ((P M D J class) (y set)) #"lpm_does P M D J y /\ y = mz -> mz = u1"
			(proof (by decide lpm_names lpm_cont lpm_waits lpg_spine lpg_expr)))
		(theorem F lrwDoes ((P M D J class) (y set)) #"lpm_does P M D J y -> ~ y = mz" '(lrwNever lrwDoesNo))
		(theorem F lrwChosen ((P M D V J K class) (y set)) #"lpm_chosen P M D V J K y -> ~ y = mz"
			(cases* 'Lid '(Lsyl lrwDoes (Lsyl anr anr)) '(Lsyl lrwDoes (Lsyl anr anr))))
		(theorem F lrwCut ((P M U class) (y set)) #"lpm_cut P M U y -> ~ y = mz"
			(with-dummies (v1) (open 'Lid (list '(b1 d1 j1) `(Lsyl lrwDoes (Lsyl (! lpxGoOnAt _ _ _ _ _ y) ,(snd (snd 'anr))))))))
		(theorem F lrwLost ((P M D J class) (y set)) #"lpm_lost P M D J y -> ~ y = mz"
			(with-dummies (b1) (open 'Lid (list '(k1 f1 u1 v1) `(Lsyl lrwCut ,(snd (snd 'anr)))))))
		(theorem F lrwLands ((P M D F O J class) (y set)) #"lpoCanDo P D O /\ lpxLands P M D F O J y -> ~ y = mz"
			(open 'anl (list '(v0) `(Lsyl (eor lrwDoes lrwLost) (Lmpd anr (Lsyl lpxLandsAt ,(snd (up 1))))))))
		(theorem F lrwOn ((P M class) (x y set)) #"pr x y e. lpm_states P M -> x = mz /\ y = mz \/ ~ y = mz"
			(with-dummies (b1 b2 b3 b4 b5) (split forms '(Lsyl lpjCases Lid)
				(λ (i p d)
					(case i
						((1) (open p (list '(d0 j0) '(orrd (Lsyl lrwDoes (Lsyl anr anr))))))
						((2) (open p (list '(d0 k0 f0 u0 v0 w0 c0) `(orrd (Lsyl lrwRt ,(fst (snd (snd 'anr))))))))
						((3) (open p (list '(d0 z0 f0 j0 k0 v0) `(orrd (Lsyl lrwChosen (Lsyl (! lpxArmsAt _ _ _ _ _ _ _ _ x) ,(snd (snd 'anr))))))))
						((4) (open p (list '(d0 z0 j0 k0 v0) `(orrd ,(cases* (snd (snd 'anr)) '(Lsyl lrwDoes (Lsyl anr anr)) '(Lsyl lrwDoes (Lsyl anr anr)))))))
						((5) (open p (list '(v0 w0 u0 k0) `(orrd (Lsyl lrwRt ,(fst (snd 'anr)))))))
						((6) (open p (list '(v0 w0 a0 b0 u0 k0) `(orrd (Lsyl lrwAp ,(fst (snd 'anr)))))))
						((7) `(orld ,p))
						((8) (open p (list '(d0 f0 o0 j0) '(orrd (Lsyl lrwLands (Lsyl anr anr))))))
						((9) (open p (list '(d0 j0) '(orrd (Lsyl lrwLost (Lsyl anr anr))))))
						(else (open p (list '(v0 u0) '(orrd (Lsyl lrwCut (Lsyl anr anr)))))))))))

		# -- The steps of the dialect
		(def F local lrwSteps ((Q O P S E T class) (dummy m n set)) wff
			(str "(ll_go Q O P S E T \\/ ((ll_hands S /\\ ~ ll_goes Q O P S) /\\ (E. m E. n (bytes_seq m n /\\ E = lm_err m) /\\ T = mz))) \\/ "
				"(ll_goes Q O P S \\/ ll_hands S) /\\ (E = lm_gaveUp /\\ T = mz)"))
		(def F local lrwStep ((Q O P S Y class) (dummy e t set)) wff #"E. e E. t (Y = pr e t /\ lrwSteps Q O P S e t)")
		(theorem F lrwStepC ((Q O P S Y T Z class)) #"S = T /\ Y = Z -> (lrwStep Q O P S Y <-> lrwStep Q O P T Z)" (proof (by congr)))
		(theorem F lrwStepsC ((Q O P S E T F U class)) #"E = F /\ T = U -> (lrwSteps Q O P S E T <-> lrwSteps Q O P S F U)" (proof (by congr)))
		(theorem F lrwEdge ((Q O P class) (s y set)) #"iterEdge s y (ll_step Q O P) <-> lrwStep Q O P s y"
			(with-dummies (d1 d2 d3 d4) `(!! relationAt a1 b1 (exp (Lsyl lrwStepC (iand ,(eqs 'anl) ,(eqs 'anr)))))))
		(define named `(sylc xPairEq ,refl anr))
		(theorem F lrwOut ((Q O P class) (s e t set)) #"pr s (pr e t) e. ll_step Q O P -> lrwSteps Q O P s e t"
			`(!! opsUse y1 (La1i ,(tset '(e . t)))
				,(open `(Lsyl (bi1i lrwEdge) (Lsyl (bi2i xEdge) (sylc xElL (opsSym ,named) anl)))
					(list '(e1 t1)
						`(mpbird (Lsyl lrwStepsC (xInjD xSetS xSetS xSetS xSetS ,(tr (sym (at 2 1)) (fst 'anr)))) ,(snd 'anr))))))
		(theorem F lrwIn ((Q O P class) (s e t set)) #"lrwSteps Q O P s e t -> pr s (pr e t) e. ll_step Q O P"
			`(!! opsUse y1 (La1i ,(tset '(e . t))) (!! opsUse e1 (La1i xSetS) (!! opsUse t1 (La1i xSetS)
				(sylc xElL (sylc xPairEq ,refl ,(at 3 1)) (Lsyl (bi1i xEdge) (Lsyl (bi2i lrwEdge)
					,(ex '(e1 t1)
						`(iand ,(tr (at 3 1) `(sylc xPairEq ,(sym (at 3 2)) ,(sym (at 3 3))))
							(mpbird (Lsyl lrwStepsC (iand ,(at 3 2) ,(at 3 3))) ,(up 3)))))))))))

		# -- 1 step
		(def F local lrwSim ((Q O P M class) (y set) (E T class) (dummy u p q set)) wff
			(str "E. u (abp_simSilentRun (lm_stepLimited Q O) y u /\\ (E = mz /\\ pr T u e. lpm_states P M \\/ run_ub (lm_stepLimited Q O) u)) \\/ "
				"E. u E. p E. q (((abp_simSilentRun (lm_stepLimited Q O) y u /\\ pr u (pr E p) e. lm_stepLimited Q O) /\\ abp_simSilentRun (lm_stepLimited Q O) p q) /\\ "
				"(pr T q e. lpm_states P M \\/ run_ub (lm_stepLimited Q O) q))"))
		(theorem F lrwSilent ((Q O P M class) (y e t set)) #"e = mz /\ lpkMeets Q O P M y t -> lrwSim Q O P M y e t"
			(with-dummies (p1 q1) (open (snd 'Lid)
				(list '(z1)
					(open (fst 'anr)
						(list '(b1 d1)
							`(!! opsUse u1 (La1i xSetS)
								(orld ,(ex '(u1) `(iand
									(mpbid (Lsyl lpuRunC (iand ,(fst (fst (at 2 1))) ,(tr (snd (fst (at 2 1))) (sym (at 2 2))))) ,(snd (at 2 1)))
									(orld (iand ,(fst (up 3)) (sylc xElL (sylc xPairEq ,refl ,(sym (at 2 2))) ,(snd (at 3 1)))))))))))))))
		(theorem F lrwOne ((Q O P M class) (y e t z set)) #"pr y (pr e z) e. lm_stepLimited Q O /\ pr t z e. lpm_states P M -> lrwSim Q O P M y e t"
			`(!! opsUse u1 (La1i xSetS) (!! opsUse p1 (La1i xSetS) (!! opsUse q1 (La1i xSetS)
				(orrd ,(ex '(u1 p1 q1)
					`(iand
						(iand (iand (Lsyl abp_simSilent0 ,(at 3 1))
							(sylc xElL (sylc xPairEq ,(sym (at 3 1)) (sylc xPairEq ,refl ,(sym (at 3 2)))) ,(fst (up 3))))
							(Lsyl abp_simSilent0 ,(tr (at 3 3) (sym (at 3 2)))))
						(orld (sylc xElL (sylc xPairEq ,refl ,(sym (at 3 3))) ,(snd (up 3)))))))))))
		(def F local lrwMoves ((Q O Y class) (dummy f u set)) wff #"E. f E. u lm_go Q O Y f u")
		(theorem F lrwStuck ((P M class) (x y set))
			#"(lpg_lambdas P M /\ pr x y e. lpm_states P M) /\ ~ ll_goes lp_table lp_operations P x -> ~ lrwMoves lp_table lp_operations y"
			`(Lsyl inot (exp ,(open 'anr (list '(f1 u1) `(sylc absurd ,(snd (fst (up 1))) (Lsyl lqeGoes (iand ,(fst (fst (up 1))) anr))))))))
		(theorem F lrwNoHands ((x set)) #"x = mz /\ ll_hands x -> mz = u1" (proof (by decide)))
		(theorem F lrwNotEnd ((Q O P class) (x y set)) #"(x = mz /\ y = mz \/ ~ y = mz) /\ (ll_goes Q O P x \/ ll_hands x) -> ~ y = mz"
			(cases* 'anl
				`(sylc absurd (La1i ,(ne 0 1)) ,(cases* (snd 'anl)
					(open 'anr (list '(e1 t1) `(Lsyl lptEnd (iand ,(fst (at 3 1)) anr))))
					`(Lsyl lrwNoHands (iand ,(fst (at 2 1)) anr))))
				'anr))
		(theorem F lrwMatch ((P M class) (x y e t set))
			(str #"((lpg_only P /\ lpg_lambdas P M) /\ pr x y e. lpm_states P M) /\ pr x (pr e t) e. ll_step lp_table lp_operations P -> "
				"lrwSim lp_table lp_operations P M y e t")
			(let ((not-end (λ (d how) `(Lsyl (! lrwNotEnd lp_table lp_operations P x _) (iand (Lsyl lrwOn ,(snd (fst (up d)))) ,how)))))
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
			#"lpg_lambdas P M /\ pr x y e. lpm_states P M -> x = mz \/ (ll_goes lp_table lp_operations P x \/ ll_hands x)"
			(let ((goes (λ (p) `(orrd (orld ,p)))) (hands (λ (p) `(orrd (orrd ,p)))))
				(split forms '(Lsyl lpjCases anr)
					(λ (i p d)
						(case i
							((1) (goes `(Lsyl lqwRun (iand ,(fst (up d)) ,p))))
							((2) (goes `(Lsyl lqwReturn ,p)))
							((3) (goes `(Lsyl lqwChoose ,p)))
							((4) (goes `(Lsyl lqwBranch ,p)))
							((5) (open p (list '(v0 w0 u0 k0) (hands `(Lsyl lrwHandsRt ,(fst 'anr))))))
							((6) (open p (list '(v0 w0 a0 c0 u0 k0) (hands `(Lsyl lrwHandsAp ,(fst 'anr))))))
							((7) `(orld ,(fst p)))
							((8) (goes `(Lsyl lqwBefore ,p)))
							((9) (goes `(Lsyl lqwLost ,p)))
							(else (open p (list '(v0 u0) (hands `(Lsyl lrwHandsRt ,(fst 'anr)))))))))))
		(def F local lrwHas ((S class) (s set) (dummy p set)) wff #"E. p pr s p e. S")
		(theorem F lrwGives ((P class) (x set)) #"ll_goes lp_table lp_operations P x \/ ll_hands x -> lrwHas (ll_step lp_table lp_operations P) x"
			(with-dummies (m1 n1) `(!! opsUse p1 (La1i ,(tset '((4 . 0) . 0))) (!! opsUse e1 (La1i ,(tset '(4 . 0))) (!! opsUse t1 (La1i ,(tset 0))
				,(ex '(p1) `(sylc xElL (sylc xPairEq ,refl ,(tr `(sylc xPairEq ,(at 3 2) ,(at 3 3)) (sym (at 3 1))))
					(Lsyl lrwIn (orrd (iand ,(up 3) (iand ,(at 3 2) ,(at 3 3))))))))))))
		(theorem F lrwDefined ((P M class) (x y set) (A wff))
			#"(lpg_lambdas P M /\ pr x y e. lpm_states P M) /\ run_ub (ll_step lp_table lp_operations P) x -> A"
			(with-dummies (p1 p2) `(sylc absurd ,(snd 'anr) (Lsyl lrwGives ,(cases* '(Lsyl lrwAlive anl) `(sylc absurd ,(fst (snd (up 1))) anr) 'anr)))))

		# -- The start
		(def F local lrwMeant ((E S class)) wff #"S = lm_ev E mz (pr lm_kRun mz)")
		(theorem F lrwMeantC ((E S T class)) #"S = T -> (lrwMeant E S <-> lrwMeant E T)" (proof (by congr)))
		(theorem F lrwMeantAt ((E class) (s set)) #"s ec. lm_start E <-> lrwMeant E s" '(ax_mp mEqId (!! indBeta t1 lrwMeantC)))
		(def F local lrwBegun ((P S class) (dummy k set)) wff #"E. k (ll_enters P mz ll_first k /\ S = ll_run ll_first k)")
		(theorem F lrwBegunC ((P S T class)) #"S = T -> (lrwBegun P S <-> lrwBegun P T)" (proof (by congr)))
		(theorem F lrwBegunAt ((P class) (s set)) #"s ec. ll_start P <-> lrwBegun P s" (with-dummies (k1) '(ax_mp mEqId (!! indBeta t1 lrwBegunC))))
		(theorem F lrwEntryC ((G H J K class)) #"G = H /\ J = K -> ll_entry G J = ll_entry H K" (proof (by congr)))
		(def F local lrwMain ((P M E J class)) wff #"lpg_block P mz lpd_body J /\ lpg_expr P M E mz mz u1 u2 J")
		(theorem F lrwEntersMain ((P G K class) (j set) (hg #"xSet G") (hk #"xSet K")) #"lpg_block P mz lpd_body j -> ll_enters P mz (ll_entry G K) j"
			`(iand anl (sylc xElL (sylc xPairEq ,refl (sylc xPairEq ,(sym '(La1i (lpoEntryTypes hg hk))) ,refl)) anr)))
		(theorem F lrwRunner ((P M class)) #"lpm_cont P M (pr lm_kRun mz) (pr lm_kRun mz)"
			`(ax_mp tru (!! opsUse z1 (La1i ,(tset 0)) (mpbid (Lsyl lpcContC (iand (sylc xPairEq ,refl anr) (sylc xPairEq ,refl anr)))
				(Lsyl lpcRunIn (mpbird (Lsyl lpcContC (iand anr anr)) (La1i lpcNone)))))))
		(theorem F lrwStarts ((P M class) (e j k t g n h set))
			(str #"((lpg_only P /\ lrwMain P M e j) /\ (g = lm_nil /\ (n = pr lm_kRun mz /\ h = mz))) /\ "
				#"(ll_enters P mz (ll_entry g n) k /\ t = ll_run (ll_entry g n) k) -> pr t (lm_ev e h n) e. lpm_states P M")
			(let ((entry `(smSetSet (smSetSet ,(tset 0) ,(tset '(0 (4 . 0) . g))) ,(tset '(1 (5 . 0) . n)))) (main (snd (fst 'anl))) (are (snd 'anl)))
				`(Lsyl (lpkRunTo ,entry xSetS ,(tset '(0 e h . n))) (iand
					,(tr (snd 'anr) `(sylc xPairEq ,refl (sylc xPairEq ,refl
						(!! opsUse b1 (La1i ,(tset 0))
							,(let ((typed (λ (p) `(mpbird (Lsyl lptEntersC (iand ,refl (iand anr (iand ,refl ,refl)))) ,(down p)))))
								`(Lsyl (lqcEntersSame ,entry) (iand ,(down (fst (fst 'anl)))
									(iand ,(typed (fst 'anr)) ,(typed `(Lsyl (lrwEntersMain xSetS xSetS) ,(fst main)))))))))))
					(!! opsUse s1 (La1i ,(tset 0))
						(Lsyl lqcDoes (iand
							(iand
								(Lsyl lqcEntry (mpbird (Lsyl lpoEnvC (iand ,refl (iand anr (iand ,(down (fst are)) ,(down (snd (snd are))))))) (La1i lpiNil)))
								(mpbird (Lsyl lpcContC (iand ,(down (fst (snd are))) ,(down (fst (snd are))))) (La1i lrwRunner)))
							(iand (mpbird (Lsyl lpoExprC (iand ,refl (iand anr (iand ,refl (iand ,refl (iand ,refl ,refl)))))) ,(down (snd main))) ,refl))))))))

		# -- All runs. The facts about P, D of them later
		(theorem F lrwOnly ((P E class)) #"lpg_program P E -> lpg_only P" (with-dummies (m1 j1) 'anl))
		(define (only d) `(Lsyl lrwOnly ,(up (+ d 2))))
		(define (lambdas d) (fst (at (+ d 2) 1)))
		(define (main d) (at (+ d 2) 2))
		(def F local lrwMains ((P M E class) (dummy j set)) wff #"E. j lrwMain P M E j")
		(theorem F lrwMainsIs ((P M E class) (bound j set)) #"E. j lrwMain P M E j -> lrwMains P M E" 'Lid)
		(theorem F pub lpg_refines ((P class) (e set)) #"lpg_program P e -> refines (ll_traces lp_table lp_operations P) (lm_limited lp_table lp_operations e)"
			(let ((first `(smSetSet (smSetSet ,(tset 0) ,(tset '(0 (4 . 0) 0 . 0))) ,(tset '(1 (5 . 0) (6 . 0) . 0)))))
				(open '(Lsyl anr Lid)
					(list '(m0)
						(open '(Lsyl (!! lrwMainsIs j9) (Lsyl anr anr))
							(list '(j0)
								`(!! abp_simRefinesRun a1 b1 c1 e1 u1 p1 q1
									(exp (!! xPut a1 (xSetP ,(tset 0) (xSetP ,first xSetS))
										(Lsyl (bi2i lrwBegunAt) ,(ex '(j0) `(iand (Lsyl (lrwEntersMain ,(tset '(0 . 0)) ,(tset '((6 . 0) . 0))) ,(fst (main 2))) anr)))))
									(exp ,(open '(Lsyl (bi1i lrwBegunAt) anr)
										(list '(k2)
											`(!! opsUse g1 (La1i ,(tset '(0 . 0))) (!! opsUse n1 (La1i ,(tset '((6 . 0) . 0))) (!! opsUse h1 (La1i ,(tset 0))
												(!! xPut b1 ,(tset '(0 e h1 . n1))
													,(let* ((begun (at 5 1)) (g-is (at 5 2)) (n-is (at 5 3)) (h-is (at 5 4)) (entry-is `(Lsyl lrwEntryC (iand ,g-is ,n-is))))
														`(iand
															(Lsyl (bi2i lrwMeantAt) ,(tr 'anr `(sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,h-is ,n-is)))))
															(sylc xElL (sylc xPairEq ,refl ,(sym 'anr)) (Lsyl lrwStarts (iand
																(iand (iand ,(only 6) ,(main 6)) (iand ,g-is (iand ,n-is ,h-is)))
																(iand
																	(mpbird (Lsyl lptEntersC (iand ,refl (iand ,refl (iand ,entry-is ,refl)))) ,(fst begun))
																	,(tr (snd begun) `(sylc xPairEq ,refl (sylc xPairEq ,(sym entry-is) ,refl))))))))))))))))
									(exp (exp (Lsyl lrwDefined (iand (iand ,(lambdas 2) ,(at 2 1)) anr))))
									(exp (exp (Lsyl lrwMatch (iand (iand (iand ,(only 2) ,(lambdas 2)) ,(at 2 1)) anr)))))))))))))
