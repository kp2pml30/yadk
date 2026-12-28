# Where the dialect stops with an error the meaning does: if the meaning goes on from a related state, so does the dialect
(define-library (frontend lisp push errors)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset the)
		(only (frontend lisp push runs) given)
		(prefix (only (frontend lisp push progress) F) frontend/lisp/push/progress:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/errors"))
		(import-unit F frontend/lisp/push/progress:F)
		(define step '(:steps (by decide ll_op ll_list ll_enters ll_takes ll_within lm_binds (same lptEntersC lptTakesC lptWithinC lpiBindsC))))

		# -- A value for a continuation
		(theorem F lqeRtIn ((Q O P J class) (x v b d set) (hj #"xSet J"))
			#"x = lm_rt (lm_one v) (pr b d) /\ ll_enters P b (ll_resume d v) J -> ll_goes Q O P x"
			`(!! opsUse j1 (La1i hj) (!! opsUse e1 (La1i ,(tset 0)) (!! opsUse t1 (La1i (xSetP ,(tset 0) (xSetP (smSetSet xSetS ,(tset '(0 (3 . 0) . v))) xSetS)))
				(Lsyl lqwPut (Lsyl lptGoOnIn (iand (iand ,(fst (up 3)) ,(at 3 2))
					(iand (mpbird (Lsyl lptEntersC (iand ,refl (iand ,refl (iand ,refl ,(at 3 1))))) ,(snd (up 3))) anr))))))))
		(theorem F lqeEnd ((Q O P class) (x v set)) #"x = lm_rt (lm_one v) mz -> ll_goes Q O P x"
			`(!! opsUse e1 (La1i ,(tset '(0 . 0))) (!! opsUse t1 (La1i ,(tset 0)) (Lsyl lqwPut (Lsyl lptStopIn (iand ,(up 2) (iand ,(at 2 1) ,(at 2 2))))))))
		(theorem F lqeThen ((Q O P class) (x v f k set)) #"x = lm_rt (lm_one v) (pr (lm_kThen f) k) -> ll_goes Q O P x"
			`(!! opsUse e1 (La1i ,(tset 0)) (!! opsUse t1 (La1i ,(tset '(2 f (2 v 0 . 0) (6 . 0) . k)))
				(Lsyl lqwPut (Lsyl lptThenIn (iand (iand ,(up 2) ,(at 2 1)) ,(at 2 2)))))))
		(theorem F lqeRunOf ((Q O class) (s f t v k set)) #"s = lm_rt (lm_one v) (pr lm_kRun k) /\ lm_go Q O s f t -> lm_runStep O s f t" step)
		(theorem F lqeRun ((Q P M class) (x y v w u k f t set))
			#"((x = lm_rt (lm_one v) (pr lm_kRun u) /\ y = lm_rt (lm_one w) (pr lm_kRun k)) /\ lpr_value M v w) /\ lm_go Q lp_operations y f t -> ll_goes Q lp_operations P x"
			`(!! opsUse l1 (La1i ,(tset 1))
				,(let ((it (λ (d) (fst (up d)))))
					(open `(Lsyl (! lqsRun P _ _ _ _ _ _ _ _ z1)
							(iand (orrd (iand anr ,(snd (it 1)))) (Lsyl lqsRunsOf (iand ,(snd (fst (it 1))) (Lsyl lqeRunOf (iand ,(snd (fst (it 1))) ,(snd (up 1))))))))
						(list '(z1)
							`(Lsyl lqwPut (Lsyl lptRunIn (Lsyl lqsRunsIn (iand ,(fst (fst (it 2))) ,(fst 'anr))))))))))
		(theorem F lqeRt ((Q P M class) (x y f t set)) #"lpjRt P M x y /\ lm_go Q lp_operations y f t -> ll_goes Q lp_operations P x"
			(open 'anl
				(list '(v0 w0 u0 k0)
					(let* ((it (λ (d) (at d 1))) (behind (λ (is p) (tr is `(sylc xPairEq ,refl (sylc xPairEq ,refl ,p)))))
							(goes (λ (n set) `(Lsyl (lqeRtIn ,set) (iand ,(behind (fst (it n)) (fst (snd 'anr))) (Lsyl lqwEnters ,(fst (fst (fst 'anr)))))))))
						(split (fold cons 1 (iota 2 1 8)) `(Lsyl lpcOut ,(snd (snd (snd (it 1)))))
							(λ (i p d)
								(let ((n (+ d 2)))
									(case i
										((1) `(Lsyl lqeEnd ,(behind (fst (it (+ d 1))) (fst p))))
										((2) (open p (list '(a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2) (goes n 'xSetS))))
										((3) (open p (list '(a1 a2 a3 a4 a5 a6 a7 a8 a9 b1) (goes n (tset '(5 3 (15 5 . 0) 7 3 a6 . a5))))))
										((4) (open p (list '(a1 a2 a3 a4 a5 a6 a7 a8) (goes n 'xSetS))))
										((5)
											(open p (list '(u1 k1)
												`(Lsyl lqeRun (iand (iand
													(iand ,(behind (fst (it n)) (fst (snd 'anr))) ,(behind (fst (snd (it n))) (snd (snd 'anr)))) ,(fst (snd (snd (it n)))))
													,(snd (up n)))))))
										((6) (open p (list '(f1 g1 u1 k1) `(Lsyl lqeThen ,(behind (fst (it n)) (fst (snd 'anr)))))))
										(else (open p (list '(a1 a2 a3 a4 a5 a6 a7 a8 a9) (goes n (tset '(5 3 (15 6 1 . 0) . a5))))))))))))))
		(theorem F lqeCut ((Q O P M class) (x y set)) #"lpjCut P M x y -> ll_goes Q O P x"
			(with-dummies (b1)
				(open 'Lid
					(list '(v0 u0)
						(open (snd 'anr)
							(list '(b0 d0 j0)
								`(Lsyl (lqeRtIn xSetS) (iand ,(tr (fst (at 2 1)) `(sylc xPairEq ,refl (sylc xPairEq ,refl ,(fst 'anr))))
									(Lsyl lqwEnters ,(fst (snd 'anr)))))))))))

		# -- A call
		(def F local lqeCtl ((W class)) wff #"W = lm_values \/ (W = lm_cwv \/ W = lm_apply)")
		(def F local lqeLam ((W C class) (dummy q b r g h set)) wff #"E. q E. b E. r E. g E. h (W = lm_clo q b r g /\ lm_binds q C (lm_recEnv r g) h)")
		(def F local lqePrim ((Q W C E class) (dummy n m set)) wff #"E. n E. m (W = lm_prim n /\ pr n (pr C (pr E m)) e. Q)")
		(theorem F lqeApOut ((Q O class) (s w c k f t set)) #"s = lm_ap w c k /\ lm_go Q O s f t -> (lqeLam w c \/ lqePrim Q w c f) \/ lqeCtl w" step)
		(theorem F lqeCtlC ((V W class)) #"V = W -> (lqeCtl V <-> lqeCtl W)" (proof (by congr)))
		(theorem F lqeCtlProc ((w set)) #"lqeCtl w -> lp_isProc w" (proof (by decide)))
		(theorem F lqeCtlPrim ((w n set)) #"lqeCtl w /\ w = lm_prim n -> mz = u1" (proof (by decide)))
		(theorem F lqeCtlPair ((w set)) #"lqeCtl w /\ lqkPair w -> mz = u1" (proof (by decide)))
		(theorem F lqeCtlTwin ((v w set)) #"lqeCtl w /\ lqkTwin v w -> mz = u1" (proof (by decide)))
		(theorem F lqeCtlClo ((w set)) #"lqeCtl w /\ lqkClo w -> mz = u1" (proof (by decide)))
		(theorem F lqePlainCtl ((w set)) #"lpr_plain w /\ lqeCtl w -> mz = u1"
			(open '(Lmpd (Lsyl lqeCtlProc anr) (Lsyl anr anl)) (list '(n1) `(Lsyl lqeCtlPrim (iand ,(snd (up 1)) anr)))))
		(theorem F lqeNoCtl ((M class) (v w set)) #"lqeCtl w /\ lpr_value M v w -> mz = u1"
			(proof (by decide lpr_value lpr_plain lqeCtl lqkPair lqkTwin lqkClo (through lqkKind lqePlainCtl lqeCtlPair lqeCtlTwin lqeCtlClo) (same lpiPlainC lqeCtlC))))
		(theorem F lqeCloOf ((M class) (v w q b r g set)) #"w = lm_clo q b r g /\ lpr_value M v w -> lqkClo v"
			(proof (by decide lpr_value lpr_plain (through lqkKind lprPlainClo) (same lpiPlainC))))
		(theorem F lqeWithin ((r g set) (bound h set)) #"E. h ll_within r g h"
			`(ax_mp tru ,(cases* '(La1i em)
				`(!! xPut h xSetS (orld (iand ,(at 2 1) anr)))
				`(!! xPut h ,(tset '(2 (1 . r) . g)) (orrd (iand ,(at 2 1) anr))))))
		(theorem F lqeNextOf ((v u set) (bound t set)) #"E. t lqsNext t v u"
			`(ax_mp tru ,(cases* '(La1i em)
				`(!! xPut t ,(tset 0) (orld (iand ,(at 2 1) anr)))
				`(!! xPut t ,(tset '(1 v . u)) (orrd (iand ,(at 2 1) anr))))))
		(theorem F lqeAskIn ((Q O P class) (s e t n a w u set))
			#"(s = lm_ap (lm_prim n) a u /\ pr n (pr a (pr e w)) e. Q) /\ lqsNext t w u -> ll_go Q O P s e t" step)
		(theorem F lqePrimCase ((O P M class) (x v w a c u f set))
			#"((x = lm_ap v a u /\ (lpr_value M v w /\ lpr_value M a c))) /\ lqePrim lp_table w c f -> ll_goes lp_table O P x"
			(open 'anr
				(list '(n1 m1)
					`(!! opsUse l1 (La1i ,(tset 1))
						,(let* ((either (λ (side) `(orrd (iand anr ,(side (snd (fst (up 2)))))))) (same `(Lsyl lqsSame (iand ,(fst (at 2 1)) ,(either fst)))))
							(open `(Lsyl lqnLine (iand ,(either snd) ,(snd (at 2 1))))
								(list '(m2)
									(open '(La1i (!! lqeNextOf t1))
										(list '(t1)
											`(Lsyl lqwPut (Lsyl lqeAskIn (iand (iand
												,(tr (fst (fst (up 4))) `(sylc xPairEq ,refl (sylc xPairEq ,(tr (downs 2 same) (fst (at 4 1))) ,refl)))
												,(fst (at 2 1))) anr))))))))))))
		(theorem F lqeCloIs ((w q b r g s e t h set)) #"w = lm_clo q b r g /\ w = lm_clo s e t h -> q = s /\ (r = t /\ g = h)" (proof (by decide)))
		(theorem F lqeCloCase ((Q O P M class) (x v w a c u set))
			#"(lpg_lambdas P M /\ (x = lm_ap v a u /\ (lpr_value M v w /\ lpr_value M a c))) /\ lqeLam w c -> ll_goes Q O P x"
			(open 'anr
				(list '(q1 b1 r1 g1 h1)
					(open `(Lsyl lqeCloOf (iand ,(fst 'anr) ,(fst (snd (snd (fst (up 1)))))))
						(list '(n2 b2 r2 g2)
							(open '(La1i (!! lqeWithin h2))
								(list '(h2)
									(open `(Lsyl lqcWithin (iand (iand ,(at 2 1) ,(fst (snd (snd (fst (up 3)))))) anr))
										(list '(q3 e3 t3 s3 h3 j3)
											(let* ((is `(Lsyl lqeCloIs (iand ,(fst (at 4 1)) ,(fst (snd 'anr)))))
													(binds `(mpbid (Lsyl lpiBindsC (iand ,(fst is) (iand ,refl (iand
															,(tr `(Lsyl ldRecEnvC (iand ,(fst (snd is)) ,(snd (snd is)))) (sym (snd (snd 'anr)))) ,refl)))) ,(snd (at 4 1)))))
												(open `(Lsyl (!! lqcGood p3 j4) (iand ,(fst (fst (up 4))) ,(fst (fst 'anr))))
													(list '(p3 j4)
														(open `(Lsyl (!! lqcCanCall d4) (iand ,(fst 'anr) ,(down binds)))
															(list '(d4)
																(open `(Lsyl lqaTakesBack (iand anr ,(snd (snd (snd (fst (up 6)))))))
																	(list '(a5)
																		(let ((entry `(smSetSet (smSetSet ,(tset 0) ,(tset '(0 (4 . 0) 2 (0 . a5) . h2))) ,(tset '(1 (5 . 0) . u)))))
																			`(!! opsUse e1 (La1i ,(tset 0)) (!! opsUse t1 (La1i (xSetP ,(tset 0) (xSetP ,entry xSetS)))
																				(Lsyl lqwPut (Lsyl lptEnterIn (iand
																					(iand ,(tr (fst (snd (fst (up 9)))) `(sylc xPairEq ,refl (sylc xPairEq ,(at 9 2) ,refl))) ,(at 9 8))
																					(iand (iand ,(fst (at 9 7)) ,(at 9 3))
																						(iand (Lsyl (lpoEnters ,(tset '(2 (0 . a5) . h2)) xSetS) ,(fst (snd (at 9 5)))) anr))))))))))))))))))))))))
		(theorem F lqeAp ((O P M class) (x y f t set)) #"(lpg_lambdas P M /\ lpjAp P M x y) /\ lm_go lp_table O y f t -> ll_goes lp_table O P x"
			(open (snd 'anl)
				(list '(v0 w0 a0 c0 u0 k0)
					(let ((call (λ (d) `(iand ,(fst (at d 1)) ,(fst (snd (snd (at d 1))))))) (value (λ (d) (fst (fst (snd (snd (at d 1))))))))
						(split '((1 . 2) . 3) `(Lsyl lqeApOut (iand ,(fst (snd 'anr)) ,(snd (up 1))))
							(λ (i p d)
								(case i
									((1) `(Lsyl lqeCloCase (iand (iand ,(fst (fst (up (+ d 1)))) ,(call (+ d 1))) ,p)))
									((2) `(Lsyl lqePrimCase (iand ,(call (+ d 1)) ,p)))
									(else `(sylc absurd (La1i ,(ne 0 1)) (Lsyl lqeNoCtl (iand ,p ,(value (+ d 1)))))))))))))

		# -- All states
		(theorem F lqeNoGo ((Q O class) (y f t set)) #"y = mz /\ lm_go Q O y f t -> mz = u1" step)
		(theorem F lqeGoes ((P M class) (x y f t set))
			#"(lpg_lambdas P M /\ pr x y e. lpm_states P M) /\ lm_go lp_table lp_operations y f t -> ll_goes lp_table lp_operations P x"
			(let ((lambdas (λ (d) (fst (fst (up d))))))
				(split (fold cons 1 (iota 2 1 11)) `(Lsyl lpjCases ,(snd 'anl))
					(λ (i p d)
						(case i
							((1) `(Lsyl lqwRun (iand ,(lambdas d) ,p)))
							((2) `(Lsyl lqwReturn ,p))
							((3) `(Lsyl lqwChoose ,p))
							((4) `(Lsyl lqwBranch ,p))
							((5) `(Lsyl lqeRt (iand ,p ,(snd (up d)))))
							((6) `(Lsyl lqeAp (iand (iand ,(lambdas d) ,p) ,(snd (up d)))))
							((7) `(sylc absurd (La1i ,(ne 0 1)) (Lsyl lqeNoGo (iand ,(snd p) ,(snd (up d))))))
							((8) `(Lsyl lqwBefore ,p))
							((9) `(Lsyl lqwLost ,p))
							(else `(Lsyl lqeCut ,p)))))))))
