# A call in the dialect, of a lambda or of a primitive, is one in the meaning with the same event
(define-library (frontend lisp push applies)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset the)
		(prefix (only (frontend lisp push effects) F) frontend/lisp/push/effects:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/applies"))
		(import-unit F frontend/lisp/push/effects:F)
		# -- What stands for a primitive
		(def F local lqsPair ((N class) (dummy a b set)) wff #"E. a E. b N = pr a b")
		(theorem F lqsPlain ((M class) (k v w n set)) #"v = lm_prim n /\ lqaEither M k v w -> lpr_plain v"
			(proof (by decide lpr_plain lqaEither (through lqkEither) (same lpiPlainC))))
		(theorem F lqsPairC ((N K class)) #"N = K -> (lqsPair N <-> lqsPair K)" (proof (by congr)))
		(theorem F lqsProc ((v n set)) #"v = lm_prim n -> lp_isProc v" (proof (by decide)))
		(theorem F lqsNoPair ((v n set)) #"lpr_plain v /\ v = lm_prim n -> ~ lqsPair n"
			(with-dummies (d1 d2) (open '(Lmpd (Lsyl lqsProc anr) (Lsyl anr anl))
				(list '(n1)
					`(mpbird (noteqd (Lsyl lqsPairC ,(snd `(xInjD ,(tset 6) xSetS ,(tset 6) xSetS ,(tr (sym (snd 'anl)) (fst 'anr)))))) ,(snd 'anr))))))
		(theorem F lqsSame ((M class) (k v w n set)) #"v = lm_prim n /\ lqaEither M k v w -> w = v /\ ~ lqsPair n"
			'(iand (Lsyl lqkPlainOf (iand lqsPlain anr)) (Lsyl lqsNoPair (iand lqsPlain anl))))

		# -- The 2 kinds of calls
		(def F local lqsEnters ((P T V A U E class) (dummy n b r g set)) wff
			#"E. n E. b E. r E. g (V = lm_clo n b r g /\ (E = mz /\ lpt_enter P T n b r g A U))")
		(def F local lqsNext ((T W U class)) wff #"W = mz /\ T = mz \/ ~ W = mz /\ T = lm_rt W U")
		(def F local lqsAsks ((Q T V A U E class) (dummy n w set)) wff
			#"E. n E. w ((V = lm_prim n /\ pr n (pr A (pr E w)) e. Q) /\ lqsNext T w U)")
		(define step '(:steps (by decide ll_op ll_list ll_enters ll_drop ll_within lm_binds (same lptEntersC lptDropC lptWithinC lpiBindsC))))
		(theorem F lqsOut ((Q P class) (s e t v a u set)) #"s = lm_ap v a u /\ ll_go Q P s e t -> lqsEnters P t v a u e \/ lqsAsks Q t v a u e" step)
		(theorem F lqsAskIn ((Q class) (s e t n a w u set))
			#"(s = lm_ap (lm_prim n) a u /\ pr n (pr a (pr e w)) e. Q) /\ lqsNext t w u -> lm_go Q s e t" step)
		(theorem F lqsNextEnd ((t v u set)) #"v = mz /\ lqsNext t v u -> t = mz" step)
		(theorem F lqsNextRt ((t v a u set)) #"v = lm_one a /\ lqsNext t v u -> t = lm_rt (lm_one a) u" step)
		(theorem F lqsToEnd ((t v u set)) #"t = mz /\ v = mz -> lqsNext t v u" step)
		(theorem F lqsOneNot ((v a set)) #"v = lm_one a /\ v = mz -> mz = u1" step)
		(theorem F lqsToRt ((t v a u set)) #"t = lm_rt v u /\ v = lm_one a -> lqsNext t v u"
			`(orrd (iand (Lsyl inot (exp (sylc absurd (La1i ,(ne 0 1)) (Lsyl lqsOneNot (anim1 anr))))) anl)))

		# -- The step of the meaning for one of the dialect: none to a state that is related after some in silence, or 1 with the same event
		(def F local lqsOn ((Q P M Y E T class) (dummy z set)) wff #"E. z (lm_go Q Y E z /\ pr T z e. lpm_states P M)")
		(theorem F lqsOnC ((Q P M Y E T Z W class)) #"Z = W -> (lm_go Q Y E Z /\ pr T Z e. lpm_states P M <-> lm_go Q Y E W /\ pr T W e. lpm_states P M)"
			(proof (by congr)))
		(theorem F lqsOnPut ((Q P M Y E T class) (z set)) #"lm_go Q Y E z /\ pr T z e. lpm_states P M -> lqsOn Q P M Y E T"
			'(!! xPut z1 xSetS (mpbird (Lsyl lqsOnC anr) anl)))
		(def F local lqsMatch ((Q P M Y E T class)) wff #"E = mz /\ lpkMeets Q P M Y T \/ lqsOn Q P M Y E T")
		(theorem F lqsGo ((Q class) (n c e w z k set)) #"pr n (pr c (pr e w)) e. Q /\ lqsNext z w k -> lm_go Q (lm_ap (lm_prim n) c k) e z"
			`(!! opsUse s1 (La1i ,(tset '(2 (6 . n) c . k)))
				(mpbid (Lsyl lmGoC (iand (iand anr ,refl) ,refl)) (Lsyl lqsAskIn (iand (iand anr ,(fst 'anl)) ,(snd 'anl))))))
		(theorem F lqsAp ((P M class) (x y e t set))
			#"((lpg_only P /\ lpg_lambdas P M) /\ lpjAp P M x y) /\ ll_go lp_table P x e t -> lqsMatch lp_table P M y e t"
			(open (snd 'anl)
				(list '(v0 w0 a0 c0 u0 k0)
					(let* ((x-is (λ (d) (fst (at d 1)))) (y-is (λ (d) (fst (snd (at d 1))))) (held (λ (d) (snd (snd (at d 1)))))
							(either (λ (side d) `(orld (iand ,(at d 4) ,(side (fst (held d))))))))
						(open `(Lsyl lqsOut (iand ,(fst 'anr) ,(snd (up 1))))
							(list '(n1 b1 r1 g1)
								`(orld (iand ,(fst (snd 'anr))
									(mpbird (Lsyl lpkMeetsC ,(y-is 2)) (Lsyl lqcCall (iand
										(iand ,(fst (fst (up 2))) (iand (iand (iand ,(fst 'anr) ,(fst (fst (held 2)))) ,(snd (fst (held 2)))) ,(snd (held 2))))
										,(snd (snd 'anr))))))))
							(list '(n1 v1)
								`(!! opsUse l1 (La1i ,(tset 0))
									,(let* ((either (λ (side) `(orld (iand anr ,(side (fst (held 3)))))) )
												(asks (at 3 2))
												(same `(Lsyl lqsSame (iand ,(fst (fst asks)) ,(either fst)))))
										(open `(Lsyl (!! lqnLine x1 y1) (iand (iand ,(snd same) ,(either snd)) ,(snd (fst asks))))
											(list '(v2)
												(let* ((go (λ (d z-next)
																`(mpbird (Lsyl lmGoC (iand (iand ,(tr (y-is (+ 4 d)) `(sylc xPairEq ,refl (sylc xPairEq ,(tr (downs (+ 1 d) (fst same)) (fst (fst (at (+ 4 d) 2)))) ,refl))) ,refl) ,refl))
																	(Lsyl lqsGo (iand ,(fst (at (+ 4 d) 4)) ,z-next)))))
															(next (λ (d) (snd (at (+ 4 d) 2)))))
													(open (snd 'anr)
														(list '()
															`(!! opsUse z1 (La1i ,(tset 0)) (orrd (Lsyl lqsOnPut (iand
																,(go 2 `(Lsyl lqsToEnd (iand anr ,(snd (at 2 1)))))
																(Lsyl lpjOfEnd (iand (Lsyl lqsNextEnd (iand ,(fst (at 2 1)) ,(next 2))) anr)))))))
														(list '(a1 c1)
															`(!! opsUse z1 (La1i ,(tset '(1 v2 . k0))) (orrd (Lsyl lqsOnPut (iand
																,(go 2 `(Lsyl lqsToRt (iand anr ,(snd (fst (at 2 1))))))
																(Lsyl lpjOfRt ,(ex '(a1 c1 u0 k0)
																	`(iand (Lsyl lqsNextRt (iand ,(fst (fst (at 2 1))) ,(next 2)))
																		(iand ,(tr 'anr `(sylc xPairEq ,refl (sylc xPairEq ,(snd (fst (at 2 1))) ,refl)))
																			(iand (Lmpd ,(at 6 3) ,(snd (at 2 1))) ,(snd (held 6))))))))))))))))))))))))))
