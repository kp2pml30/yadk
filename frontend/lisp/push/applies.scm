# A call in the dialect, of a lambda or of a primitive, and a step of the runner are ones in the meaning with the same event
(define-library (frontend lisp push applies)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset the)
		(only (frontend lisp push solids) word)
		(prefix (only (frontend lisp push effects) F) frontend/lisp/push/effects:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/applies"))
		(import-unit F frontend/lisp/push/effects:F)
		# -- What stands for a primitive
		(theorem F lqsPlain ((M class) (k v w n set)) #"v = lm_prim n /\ lqaEither M k v w -> lpr_plain v"
			(proof (by decide lpr_plain lqaEither (through lqkEither) (same lpiPlainC))))
		(theorem F lqsSame ((M class) (k v w n set)) #"v = lm_prim n /\ lqaEither M k v w -> w = v" '(Lsyl lqkPlainOf (iand lqsPlain anr)))

		# -- The 2 kinds of calls
		(def F local lqsEnters ((P T V A U E class) (dummy n b r g set)) wff
			#"E. n E. b E. r E. g (V = lm_clo n b r g /\ (E = mz /\ lpt_enter P T n b r g A U))")
		(def F local lqsNext ((T W U class)) wff #"W = mz /\ T = mz \/ ~ W = mz /\ T = lm_rt W U")
		(def F local lqsAsks ((Q T V A U E class) (dummy n w set)) wff
			#"E. n E. w ((V = lm_prim n /\ pr n (pr A (pr E w)) e. Q) /\ lqsNext T w U)")
		(define step '(:steps (by decide ll_op ll_list ll_enters ll_takes ll_within lm_binds (same lptEntersC lptTakesC lptWithinC lpiBindsC))))
		(theorem F lqsOut ((Q O P class) (s e t v a u set)) #"s = lm_ap v a u /\ ll_go Q O P s e t -> lqsEnters P t v a u e \/ lqsAsks Q t v a u e" step)
		(theorem F lqsAskIn ((Q O class) (s e t n a w u set))
			#"(s = lm_ap (lm_prim n) a u /\ pr n (pr a (pr e w)) e. Q) /\ lqsNext t w u -> lm_go Q O s e t" step)
		(theorem F lqsNextEnd ((t v u set)) #"v = mz /\ lqsNext t v u -> t = mz" step)
		(theorem F lqsNextRt ((t v a u set)) #"v = lm_one a /\ lqsNext t v u -> t = lm_rt (lm_one a) u" step)
		(theorem F lqsToEnd ((t v u set)) #"t = mz /\ v = mz -> lqsNext t v u" step)
		(theorem F lqsOneNot ((v a set)) #"v = lm_one a /\ v = mz -> mz = u1" step)
		(theorem F lqsToRt ((t v a u set)) #"t = lm_rt v u /\ v = lm_one a -> lqsNext t v u"
			`(orrd (iand (Lsyl inot (exp (sylc absurd (La1i ,(ne 0 1)) (Lsyl lqsOneNot (anim1 anr))))) anl)))

		# -- The step of the meaning for one of the dialect: none to a state that is related after some in silence, or 1 with the same event
		(def F local lqsOn ((Q O P M Y E T class) (dummy z set)) wff #"E. z (lm_go Q O Y E z /\ pr T z e. lpm_states P M)")
		(theorem F lqsOnC ((Q O P M Y E T Z W class)) #"Z = W -> (lm_go Q O Y E Z /\ pr T Z e. lpm_states P M <-> lm_go Q O Y E W /\ pr T W e. lpm_states P M)"
			(proof (by congr)))
		(theorem F lqsOnPut ((Q O P M Y E T class) (z set)) #"lm_go Q O Y E z /\ pr T z e. lpm_states P M -> lqsOn Q O P M Y E T"
			'(!! xPut z1 xSetS (mpbird (Lsyl lqsOnC anr) anl)))
		(def F local lqsMatch ((Q O P M Y E T class)) wff #"E = mz /\ lpkMeets Q O P M Y T \/ lqsOn Q O P M Y E T")
		(theorem F lqsGo ((Q O class) (n c e w z k set)) #"pr n (pr c (pr e w)) e. Q /\ lqsNext z w k -> lm_go Q O (lm_ap (lm_prim n) c k) e z"
			`(!! opsUse s1 (La1i ,(tset '(2 (6 . n) c . k)))
				(mpbid (Lsyl lmGoC (iand (iand anr ,refl) ,refl)) (Lsyl lqsAskIn (iand (iand anr ,(fst 'anl)) ,(snd 'anl))))))

		# -- Values that go on, of the dialect for K = 0
		(theorem F lqsOneRel ((M class) (v w set)) #"lpr_value M v w -> lpr_value M (lm_one v) (lm_one w)"
			`(!! opsUse n1 (La1i ,(tset '(0 . 0)))
				,(let ((is `(sylc xPairEq ,refl (sylc xPairEq ,refl ,(sym 'anr)))))
					`(mpbird (Lsyl lpoValueC (iand ,refl (iand ,is ,is))) (Lsyl lpiPair (iand anl (Lsyl lpiPlain (Lsyl lpyNilPlain anr))))))))
		(theorem F lqsRtRel ((P M U K class) (t z v w set) (hu #"xSet U") (hk #"xSet K"))
			#"t = lm_rt (lm_one v) U /\ (z = lm_rt (lm_one w) K /\ (lpr_value M v w /\ lpm_cont P M U K)) -> pr t z e. lpm_states P M"
			(let ((is (λ (v k) `(sylc xPairEq ,refl (sylc xPairEq (sylc xPairEq ,refl (sylc xPairEq ,(sym v) ,refl)) ,(sym k))))) (it (up 4)))
				`(!! opsUse v1 (La1i xSetS) (!! opsUse w1 (La1i xSetS) (!! opsUse u1 (La1i hu) (!! opsUse k1 (La1i hk) (Lsyl lpjOfRt ,(ex '(v1 w1 u1 k1)
					`(iand ,(tr (fst it) (is (at 4 1) (at 4 3))) (iand ,(tr (fst (snd it)) (is (at 4 2) (at 4 4)))
						(iand (mpbird (Lsyl lpoValueC (iand ,refl (iand ,(at 4 1) ,(at 4 2)))) ,(fst (snd (snd it))))
							(mpbird (Lsyl lpcContC (iand ,(at 4 3) ,(at 4 4))) ,(snd (snd (snd it)))))))))))))))
		(theorem F lqsApRel ((P M A B U K class) (t z f g set) (ha #"xSet A") (hb #"xSet B") (hu #"xSet U") (hk #"xSet K"))
			#"t = lm_ap f A U /\ (z = lm_ap g B K /\ ((lpr_value M f g /\ lpr_value M A B) /\ lpm_cont P M U K)) -> pr t z e. lpm_states P M"
			(let ((is (λ (f arg k) `(sylc xPairEq ,refl (sylc xPairEq ,(sym f) (sylc xPairEq ,(sym arg) ,(sym k)))))) (it (up 6))
					(alike (λ (i j) `(mpbird (Lsyl lpoValueC (iand ,refl (iand ,(at 6 i) ,(at 6 j))))))))
				`(!! opsUse f1 (La1i xSetS) (!! opsUse g1 (La1i xSetS)
					(!! opsUse a1 (La1i ha) (!! opsUse b1 (La1i hb) (!! opsUse u1 (La1i hu) (!! opsUse k1 (La1i hk) (Lsyl lpjOfAp ,(ex '(f1 g1 a1 b1 u1 k1)
						`(iand ,(tr (fst it) (is (at 6 1) (at 6 3) (at 6 5))) (iand ,(tr (fst (snd it)) (is (at 6 2) (at 6 4) (at 6 6)))
							(iand (iand (,@(alike 1 2) ,(fst (fst (snd (snd it))))) (,@(alike 3 4) ,(snd (fst (snd (snd it))))))
								(mpbird (Lsyl lpcContC (iand ,(at 6 5) ,(at 6 6))) ,(snd (snd (snd it)))))))))))))))))
		(theorem F lqsNextC ((T W U Z class)) #"T = Z -> (lqsNext T W U <-> lqsNext Z W U)" (proof (by congr)))
		(def F local lqsReach ((P M K U C T Z class)) wff #"K = mz /\ lpm_cont P M U C -> pr T Z e. lpm_states P M")
		(theorem F lqsReachC ((P M K U C T Z Y class)) #"Z = Y -> (lqsReach P M K U C T Z <-> lqsReach P M K U C T Y)" (proof (by congr)))
		(theorem F lqsNextRel ((P M class) (k v w u c t set) (bound z set))
			#"lqnOuts M k v w /\ lqsNext t v u -> E. z (lqsNext z w c /\ lqsReach P M k u c t z)"
			(open 'anl
				(list '()
					`(!! xPut z ,(tset 0) (iand (Lsyl lqsToEnd (iand anr ,(snd (at 2 1))))
						(exp (Lsyl lpjOfEnd (iand (Lsyl lqsNextEnd (iand ,(fst (at 3 1)) ,(snd (up 3)))) ,(at 2 1)))))))
				(list '(a1 c1)
					`(!! xPut z ,(tset '(1 w . c)) (iand (Lsyl lqsToRt (iand anr ,(snd (fst (at 2 1)))))
						(exp (Lsyl (lqsRtRel xSetS xSetS) (iand
							(Lsyl lqsNextRt (iand ,(fst (fst (at 3 1))) ,(snd (up 3))))
							(iand ,(tr (at 2 1) `(sylc xPairEq ,refl (sylc xPairEq ,(snd (fst (at 3 1))) ,refl)))
								(iand (Lmpd ,(fst 'anr) ,(snd (at 3 1))) ,(snd 'anr)))))))))))
		(theorem F lqsAp ((O P M class) (x y e t set))
			#"((lpg_only P /\ lpg_lambdas P M) /\ lpjAp P M x y) /\ ll_go lp_table O P x e t -> lqsMatch lp_table O P M y e t"
			(open (snd 'anl)
				(list '(v0 w0 a0 c0 u0 k0)
					(let* ((x-is (λ (d) (fst (at d 1)))) (y-is (λ (d) (fst (snd (at d 1))))) (held (λ (d) (snd (snd (at d 1))))))
						(open `(Lsyl lqsOut (iand ,(fst 'anr) ,(snd (up 1))))
							(list '(n1 b1 r1 g1)
								`(orld (iand ,(fst (snd 'anr))
									(mpbird (Lsyl lpkMeetsC ,(y-is 2)) (Lsyl lqcCall (iand
										(iand ,(fst (fst (up 2))) (iand (iand (iand ,(fst 'anr) ,(fst (fst (held 2)))) ,(snd (fst (held 2)))) ,(snd (held 2))))
										,(snd (snd 'anr))))))))
							(list '(n1 v1)
								`(!! opsUse l1 (La1i ,(tset 0))
									,(let* ((either (λ (side) `(orld (iand anr ,(side (fst (held 3)))))))
												(asks (at 2 1))
												(same `(Lsyl lqsSame (iand ,(fst (fst asks)) ,(either fst)))))
										(open `(Lsyl lqnLine (iand ,(either snd) ,(snd (fst asks))))
											(list '(v2)
												(open `(Lsyl (!! lqsNextRel z2) (iand ,(snd 'anr) ,(snd (at 3 1))))
													(list '(z2)
														`(orrd (Lsyl lqsOnPut (iand
															(mpbird (Lsyl lmGoC (iand (iand ,(tr (y-is 5) `(sylc xPairEq ,refl (sylc xPairEq ,(tr (downs 2 same) (fst (fst (at 4 1)))) ,refl))) ,refl) ,refl))
																(Lsyl lqsGo (iand ,(fst (at 2 1)) ,(fst 'anr))))
															(Lmpd (iand ,(at 3 1) ,(snd (held 5))) ,(snd 'anr)))))))))))))))))

		# -- Actions: those of related values are of 1 kind
		(define pure (cons 10 (word '(112 117 114 101))))
		(define bind (cons 10 (word '(98 105 110 100))))
		(define op (cons 10 (word '(111 112))))
		(def F local lqsPureTo ((M K W A class) (dummy b set)) wff #"E. b (W = la_pure b /\ lqaEither M K A b)")
		(theorem F lqsPureRel ((M class) (k v w a set)) #"v = la_pure a /\ lqaEither M k v w -> lqsPureTo M k w a"
			`(!! opsUse n1 (La1i ,(tset pure))
				,(open `(Lsyl lqnTypedOf (iand ,(tr (fst 'anl) `(sylc xPairEq ,refl (sylc xPairEq ,(sym 'anr) ,refl))) ,(snd 'anl)))
					(list '(l1 b1)
						(ex '(b1) `(iand ,(tr (snd (fst 'anr)) `(sylc xPairEq ,refl (sylc xPairEq ,(at 2 1) ,refl))) ,(snd 'anr)))))))
		# the 2 parts of such a value with the name of the class NAME and the set SET
		(define (parts set)
			`(!! opsUse n1 (La1i ,(tset set)) (!! opsUse x1 (La1i ,(tset '(2 a . c)))
				,(open `(Lsyl lqnTypedOf (iand ,(tr (fst (up 2)) `(sylc xPairEq ,refl (sylc xPairEq ,(sym (at 2 1)) ,(sym (at 2 2))))) ,(snd (up 2))))
					(list '(l1 b1)
						(open `(Lsyl lqaPair (iand ,(at 2 1) ,(snd 'anr)))
							(list '(p1 q1)
								(ex '(p1 q1)
									`(iand ,(tr (snd (fst (at 2 1))) `(sylc xPairEq ,refl (sylc xPairEq ,(at 4 1) ,(fst 'anr)))) ,(snd 'anr))))))))))
		(def F local lqsBindTo ((M K W A C class) (dummy p q set)) wff #"E. p E. q (W = la_bind p q /\ (lqaEither M K A p /\ lqaEither M K C q))")
		(theorem F lqsBindRel ((M class) (k v w a c set)) #"v = la_bind a c /\ lqaEither M k v w -> lqsBindTo M k w a c" (parts bind))
		(def F local lqsOpTo ((M K W A C class) (dummy p q set)) wff #"E. p E. q (W = la_op p q /\ (lqaEither M K A p /\ lqaEither M K C q))")
		(theorem F lqsOpRel ((M class) (k v w a c set)) #"v = la_op a c /\ lqaEither M k v w -> lqsOpTo M k w a c" (parts op))

		# -- What the runner does with the action V, the continuation U behind it
		(def F local lqsPure ((V U E T class) (dummy a set)) wff #"E. a (V = la_pure a /\ (E = mz /\ T = lm_rt (lm_one a) U))")
		(def F local lqsBind ((V U E T class) (dummy a c set)) wff #"E. a E. c (V = la_bind a c /\ (E = mz /\ T = lm_rt (lm_one a) (pr lm_kRun (pr (lm_kThen c) U))))")
		(def F local lqsOps ((O V U E T class) (dummy n a w set)) wff #"E. n E. a E. w (V = la_op n a /\ (pr n (pr a (pr E w)) e. O /\ lqsNext T w U))")
		(def F local lqsRuns ((O V U E T class)) wff #"lqsPure V U E T \/ lqsBind V U E T \/ lqsOps O V U E T")
		(theorem F lqsThenConts ((P M class) (f g u k set))
			#"lpr_value M f g /\ lpm_cont P M u k -> lpm_cont P M (pr lm_kRun (pr (lm_kThen f) u)) (pr lm_kRun (pr (lm_kThen g) k))"
			`(!! opsUse u1 (La1i ,(tset '((7 . f) . u))) (!! opsUse k1 (La1i ,(tset '((7 . g) . k)))
				(mpbid (Lsyl lpcContC (iand (sylc xPairEq ,refl ,(at 2 1)) (sylc xPairEq ,refl ,(at 2 2))))
					(Lsyl lpcRunIn (mpbird (Lsyl lpcContC (iand ,(at 2 1) ,(at 2 2))) (Lsyl lpcThenIn ,(up 2))))))))
		(theorem F lqsRunsOf ((O class) (s v u e t set)) #"s = lm_rt (lm_one v) (pr lm_kRun u) /\ lm_runStep O s e t -> lqsRuns O v u e t" (proof (by decide)))
		(def F local lqsRunsAt ((O S V U E T class)) wff #"S = lm_rt (lm_one V) (pr lm_kRun U) /\ lqsRuns O V U E T")
		(theorem F lqsRunsAtC ((O S V U E T W Z class)) #"V = W /\ U = Z -> (lqsRunsAt O S V U E T <-> lqsRunsAt O S W Z E T)" (proof (by congr)))
		(theorem F lqsRunsIn ((O class) (s v u e t set)) #"lqsRunsAt O s v u e t -> lm_runStep O s e t"
			(with-dummies (d1 d2 d3 d4 d5) `(!! xPut v1 xSetS (!! xPut u1 xSetS (mpbird (Lsyl lqsRunsAtC (iand ,(at 2 1) ,(at 2 2))) ,(up 2))))))
		(theorem F lqsRun ((P M class) (k v w u c e t set) (bound z set))
			#"lqaEither M k v w /\ lqsRuns lp_operations v u e t -> E. z (lqsRuns lp_operations w c e z /\ lqsReach P M k u c t z)"
			(let ((value (λ (p) `(Lmpd ,(fst 'anr) (Lsyl lqmThenOf ,p)))))
				(cases* 'anr
					(cases* 'anr
						(open 'anr
							(list '(a1)
								(open `(Lsyl lqsPureRel (iand ,(fst 'anr) ,(fst (up 3))))
									(list '(b1)
										`(!! xPut z ,(tset '(1 (2 b1 0 . 0) . c)) (iand
											(orld (orld ,(ex '(b1) `(iand ,(fst (at 2 1)) (iand ,(fst (snd (at 3 1))) anr)))))
											(exp (Lsyl (lqsRtRel xSetS xSetS) (iand ,(snd (snd (at 4 1))) (iand ,(at 2 1) (iand ,(value (snd (at 3 1))) ,(snd 'anr))))))))))))
						(open 'anr
							(list '(a1 c1)
								(open `(Lsyl lqsBindRel (iand ,(fst 'anr) ,(fst (up 3))))
									(list '(p1 q1)
										`(!! xPut z ,(tset '(1 (2 p1 0 . 0) (6 . 0) (7 . q1) . c)) (iand
											(orld (orrd ,(ex '(p1 q1) `(iand ,(fst (at 2 1)) (iand ,(fst (snd (at 3 1))) anr)))))
											(exp (Lsyl (lqsRtRel ,(tset '((6 . 0) (7 . c1) . u)) ,(tset '((6 . 0) (7 . q1) . c))) (iand ,(snd (snd (at 4 1))) (iand ,(at 2 1)
												(iand ,(value (fst (snd (at 3 1)))) (Lsyl lqsThenConts (iand ,(value (snd (snd (at 3 1)))) ,(snd 'anr)))))))))))))))
					(open 'anr
						(list '(n1 a1 v1)
							(open `(Lsyl lqsOpRel (iand ,(fst 'anr) ,(fst (up 2))))
								(list '(p1 q1)
									(open `(Lsyl lqnOperLine (iand ,(snd 'anr) ,(fst (snd (at 2 1)))))
										(list '(v2)
											(open `(Lsyl (!! lqsNextRel y1) (iand ,(snd 'anr) ,(snd (snd (at 3 1)))))
												(list '(y1)
													`(!! xPut z xSetS (iand
														(orrd ,(ex '(p1 q1 v2) `(iand ,(fst (at 4 1)) (iand ,(fst (at 3 1)) (mpbird (Lsyl lqsNextC anr) ,(fst (at 2 1)))))))
														(mpbird (Lsyl lqsReachC anr) ,(snd (at 2 1))))))))))))))))

		# -- A value for a continuation
		(theorem F lqsEndIn ((Q O class) (s e t v set)) #"s = lm_rt (lm_one v) mz /\ (e = lm_ok /\ t = mz) -> lm_go Q O s e t" step)
		(theorem F lqsRt ((Q P M class) (x y e t set))
			#"(lpg_only P /\ lpjRt P M x y) /\ ll_go Q lp_operations P x e t -> lqsMatch Q lp_operations P M y e t"
			(open (snd 'anl)
				(list '(v0 w0 u0 k0)
					(let* ((x-is (λ (d) (fst (at d 1)))) (y-is (λ (d) (fst (snd (at d 1))))) (value (λ (d) (fst (snd (snd (at d 1))))))
							(goes (λ (d) (snd (up d)))) (behind (λ (is p) (tr is `(sylc xPairEq ,refl (sylc xPairEq ,refl ,p)))))
							(frame (λ (n p)
								(let ((out `(Lsyl lpkRt (iand (iand ,(fst (fst (up n))) ,p) (iand ,(value n) (iand ,(x-is n) ,(goes n)))))))
									`(orld (iand ,(fst out) (mpbird (Lsyl lpkMeetsC ,(y-is n)) ,(snd out))))))))
						(split (fold cons 1 (iota 2 1 7)) `(Lsyl lpcOut ,(snd (snd (snd 'anr))))
							(λ (i p d)
								(let ((n (+ d 1)))
									(case i
										((1)
											(let ((out `(Lsyl lptStop (iand ,(behind (x-is n) (fst p)) ,(goes n)))))
												`(!! opsUse z1 (La1i ,(tset 0)) (orrd (Lsyl lqsOnPut (iand
													(Lsyl lqsEndIn (iand ,(behind (y-is (+ n 1)) (down (snd p))) (iand ,(down (fst out)) anr)))
													(Lsyl lpjOfEnd (iand ,(down (snd out)) anr))))))))
										((2) (frame n `(orld (orld ,p))))
										((3) (frame n `(orld (orrd ,p))))
										((4) (frame n `(orrd ,p)))
										((5)
											(open p
												(list '(u1 k1)
													(let ((is (behind (x-is (+ n 2)) (fst (snd (at 2 1))))))
														`(!! opsUse l1 (La1i ,(tset 0))
															,(open `(Lsyl (!! lqsRun z1) (iand (orld (iand anr ,(value (+ n 2))))
																	(Lsyl lqsRunsOf (iand ,is (Lsyl lptRunOut (iand ,is ,(goes (+ n 2))))))))
																(list '(z1)
																	`(orrd (Lsyl lqsOnPut (iand
																		(orrd (orld (Lsyl lqsRunsIn (iand ,(behind (y-is (+ n 3)) (snd (snd (at 3 1)))) ,(fst 'anr)))))
																		(Lmpd (iand ,(at 2 1) ,(fst (at 3 1))) ,(snd 'anr))))))))))))
										(else
											(open p
												(list '(f1 g1 u1 k1)
													(let* ((n (+ n 1)) (out `(Lsyl lptThenOut (iand ,(behind (x-is n) (fst (snd 'anr))) ,(goes n)))))
														`(!! opsUse z1 (La1i ,(tset '(2 g1 (2 w0 0 . 0) (6 . 0) . k1)))
															(orld (iand ,(down (fst out))
																(Lsyl (lpkMeet xSetS) (iand
																	(mpbird (Lsyl lpuToC (iand ,refl anr))
																		(Lsyl lpuRtThen (iand (Lsyl (!! lpxAll s1 xSetS) ,(behind (y-is (+ n 1)) (snd (snd (at 2 1))))) ,refl)))
																	(Lsyl (lqsApRel ,(tset '(2 v0 0 . 0)) ,(tset '(2 w0 0 . 0)) ,(tset '((6 . 0) . u1)) ,(tset '((6 . 0) . k1))) (iand ,(down (snd out)) (iand anr
																		(iand (iand ,(fst (fst (at 2 1))) (Lsyl lqsOneRel ,(value (+ n 1)))) (Lsyl lpcRunIn ,(snd (fst (at 2 1)))))))))))))))))))))))))))
