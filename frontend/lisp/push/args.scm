# A call takes related lists of arguments alike: both or none, and the frames are related
(define-library (frontend lisp push args)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset the)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp push intro) close-0 close-1)
		(only (frontend lisp push values) last-step by)
		(prefix (only (frontend lisp push between) F) frontend/lisp/push/between:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/args"))
		(import-unit F frontend/lisp/push/between:F)
		(theorem F lqaNilStep ((M class) (v w set) (bound i u z set)) (last-step "v = lm_nil" "w = lm_nil") (proof (by decide lpr_plain lm_binds)))
		(theorem F lqaNil ((M class) (v w set)) #"v = lm_nil /\ lpr_value M v w -> w = lm_nil" (by 'lqaNilStep))
		(theorem F lqaOfNilStep ((M class) (v w set) (bound i u z set)) (last-step "w = lm_nil" "v = lm_nil") (proof (by decide lpr_plain lm_binds)))
		(theorem F lqaOfNil ((M class) (v w set)) #"w = lm_nil /\ lpr_value M v w -> v = lm_nil" (by 'lqaOfNilStep))

		# -- The relation of the values, for K = 0, or the other way round
		(def F local lqaEither ((M K A B class)) wff #"K = mz /\ lpr_value M A B \/ K = u1 /\ lpr_value M B A")
		(theorem F lqaEitherC ((M K A B C D class)) #"A = C /\ B = D -> (lqaEither M K A B <-> lqaEither M K C D)" (proof (by congr)))
		(def F local lqaParts ((M K X Y B class) (dummy c d set)) wff #"E. c E. d (B = lm_pair c d /\ (lqaEither M K X c /\ lqaEither M K Y d))")
		(theorem F lqaPair ((M class) (k a b x y set)) #"a = lm_pair x y /\ lqaEither M k a b -> lqaParts M k x y b"
			(let ((way (λ (lemma side)
						(open `(Lsyl (!! ,lemma c1 d1) (iand ,(fst 'anl) ,(snd 'anr)))
							(list '(c1 d1) (let ((held (λ (p) `(,side (iand ,(down (fst 'anr)) ,p)))))
								(ex '(c1 d1) `(iand ,(fst 'anr) (iand ,(held (fst (snd 'anr))) ,(held (snd (snd 'anr))))))))))))
				(cases* (snd 'Lid) (way 'lpr_valuePair 'orld) (way 'lpr_valueOfPair 'orrd))))
		(theorem F lqaNone ((M class) (k a b set)) #"a = lm_nil /\ lqaEither M k a b -> b = lm_nil"
			(cases* (snd 'Lid) `(Lsyl lqaNil (iand ,(fst 'anl) ,(snd 'anr))) `(Lsyl lqaOfNil (iand ,(fst 'anl) ,(snd 'anr)))))
		(theorem F lqaBoth ((M class) (k p q a b x y set))
			#"(p = lm_pair a x /\ q = lm_pair b y) /\ (lqaEither M k a b /\ lqaEither M k x y) -> lqaEither M k p q"
			(let ((clash (λ (none one) `(sylc absurd (La1i ,(ne 0 1)) ,(tr (sym (fst none)) (fst one)))))
					(pair (λ (l r) `(mpbird (Lsyl lpoValueC (iand ,refl (iand ,l ,r))) (Lsyl lpiPair (iand ,(snd (at 2 1)) ,(snd (at 2 2))))))))
				(cases* (fst 'anr)
					(cases* (snd (snd 'anl)) `(orld (iand ,(fst (at 2 1)) ,(pair (fst (fst (up 2))) (snd (fst (up 2)))))) (clash (at 2 1) (at 2 2)))
					(cases* (snd (snd 'anl)) (clash (at 2 2) (at 2 1)) `(orrd (iand ,(fst (at 2 1)) ,(pair (snd (fst (up 2))) (fst (fst (up 2))))))))))
		(theorem F lqaNils ((M class) (k a b z set)) #"z = lm_nil /\ lqaEither M k a b -> lqaEither M k z z"
			(let ((nil `(Lsyl lpiPlain (Lsyl lpyNilPlain ,(fst 'anl)))))
				(cases* 'anr `(orld (iand ,(fst 'anr) ,nil)) `(orrd (iand ,(fst 'anr) ,nil)))))

		# -- A sum is a set, as in model/wasm/extended/sound/calls.scm
		(theorem F lqaFinAt ((n v set) (bound a b set)) #"iterEdge n v (relationClass a b (finiteNat a)) <-> finiteNat n" '(relationAt @ a1d opsFiniteEq))
		(theorem F lqaPlusFin ((a b c set)) #"zPlus a b c -> finiteNat b"
			'(Lsyl (bi1i (!! lqaFinAt d1 d2)) @ ax_mp
				(iani (!! ax_gen e @ Lsyl (bi2i lqaFinAt) finiteZero)
					(!! ax_gen n @ !! ax_gen m @ !! ax_gen v @ !! ax_gen w @ exp @ exp @ Lsyl
						(bi2i lqaFinAt) @ sylc finiteStep (Lsyl (bi1i lqaFinAt) anll) anlr))
				foldInduction))
		(theorem F lqaSetC ((A B class)) #"A = B -> (xSet A <-> xSet B)" (proof (by congr)))
		(theorem F lqaAddSet ((A B class)) #"xSet (pAdd A B)"
			'(cases
				(!! eex a @ !! eex b @ !! eex c @ Lsyl iex @ opsAddPick anll anlr (Lsyl lqaPlusFin anr) anr)
				(mpbird
					(Lsyl lqaSetC @ Lsyl (bi2i df_cleq) @ !! iald i @ ibid
						(syl5
							(Lsyl (eximi @ eximi @ eximi anl) (bi1i @ !! mBeta d1 @ exeqd @ exeqd @ exeqd @ aneq2d elemEq))
							absurd)
						(La1i @ Lsyl (ax_mp tru (Lcom12 absurd)) (bi1i mEmptyBit)))
					(La1i (ws_natSet pZeroNat)))))
		(theorem F lqaSumSet ((A B class) (ha #"xSet A") (hb #"xSet B")) #"xSet (pAdd A B)" 'lqaAddSet)

		# -- A list without its first N
		(def F local lqaStep ((i y set) (dummy v a j t set)) wff
			#"E. a y = pr a (pr mz a) \/ E. v E. a E. j E. t (pr a (pr j t) e. i /\ y = pr (lm_pair v a) (pr (pAdd j u1) t))")
		(theorem F lqaStepC ((i y j x set)) #"i = j /\ y = x -> (lqaStep i y <-> lqaStep j x)" (proof (by congr)))
		(theorem F lqaStepAt ((i y set)) #"iterEdge i y ll_dropRule <-> lqaStep i y"
			(with-dummies (d1 d2 d3 d4) `(!! relationAt i1 y1 @ exp @ Lsyl lqaStepC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(theorem F lqaFirstStep ((a y i set)) #"a = a /\ y = pr a (pr mz a) -> lqaStep i y" '(:steps (by decide)))
		(theorem F lqaFirst ((a set)) #"ll_drop a mz a" `(ax_mp mEqId ,(close-0 'lqaStepAt 'lqaFirstStep '(a 0 . a))))

		# -- The frame of a call
		(def F local lqaTakeStep ((i y set) (dummy v a r n c set)) wff
			(str #"y = pr lm_nil (pr (ll_count mz mz) lm_nil) \/ E. a y = pr a (pr (ll_count u1 mz) (lm_one a)) \/ "
				#"E. v E. a E. r E. n E. c (pr a (pr (ll_count r n) c) e. i /\ y = pr (lm_pair v a) (pr (ll_count r (pAdd n u1)) (lm_pair v c)))"))
		(theorem F lqaTakeStepC ((i y j x set)) #"i = j /\ y = x -> (lqaTakeStep i y <-> lqaTakeStep j x)" (proof (by congr)))
		(theorem F lqaTakeAt ((i y set)) #"iterEdge i y ll_takesRule <-> lqaTakeStep i y"
			(with-dummies (d1 d2 d3 d4 d5) `(!! relationAt i1 y1 @ exp @ Lsyl lqaTakeStepC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(theorem F lqaTakesNoneStep ((a n y i set)) #"(a = lm_nil /\ n = ll_count mz mz) /\ y = pr a (pr n a) -> lqaTakeStep i y" '(:steps (by decide)))
		(theorem F lqaTakesNone ((a n set)) #"a = lm_nil /\ n = ll_count mz mz -> ll_takes a n a" (close-0 'lqaTakeAt 'lqaTakesNoneStep '(a n . a)))
		(theorem F lqaTakesAllStep ((a n c y i set)) #"(n = ll_count u1 mz /\ c = lm_one a) /\ y = pr a (pr n c) -> lqaTakeStep i y" '(:steps (by decide)))
		(theorem F lqaTakesAll ((a n c set)) #"n = ll_count u1 mz /\ c = lm_one a -> ll_takes a n c" (close-0 'lqaTakeAt 'lqaTakesAllStep '(a n . c)))
		(theorem F lqaTakesMoreStep ((b n d v a m r j c x z y i set))
			(str #"(((((b = lm_pair v a /\ ((m = ll_count r j /\ n = ll_count r (pAdd j u1)) /\ d = lm_pair v c)) /\ x = pr a (pr m c)) /\ z = pr a (pr m c)) /\ "
				#"y = pr b (pr n d)) /\ x es. i) /\ z es. i -> lqaTakeStep i y")
			'(:steps (by decide)))
		(theorem F lqaTakesMore ((b n d v a m r j c set))
			#"(b = lm_pair v a /\ ((m = ll_count r j /\ n = ll_count r (pAdd j u1)) /\ d = lm_pair v c)) /\ ll_takes a m c -> ll_takes b n d"
			(close-1 'lqaTakeAt 'lqaTakesMoreStep '(b n . d) 'anl 'anr))
		# the 3 rules, for a call in I
		(def F local lqaMade ((I A N C class) (dummy v e r j d set)) wff
			(str #"(A = lm_nil /\ (N = ll_count mz mz /\ C = lm_nil)) \/ (N = ll_count u1 mz /\ C = lm_one A) \/ "
				#"E. v E. e E. r E. j E. d (pr e (pr (ll_count r j) d) e. I /\ (A = lm_pair v e /\ (N = ll_count r (pAdd j u1) /\ C = lm_pair v d)))"))
		(theorem F lqaMadeStep ((i y a n c set)) #"lqaTakeStep i y /\ y = pr a (pr n c) -> lqaMade i a n c" (proof (by decide (sets lqaSumSet))))

		# -- Related arguments
		(def F local lqaMeets ((M K B N C class) (dummy d set)) wff #"E. d (ll_takes B N d /\ lqaEither M K C d)")
		(def F local lqaTake ((M K T A N C B class)) wff #"T = pr A (pr N C) -> lqaEither M K A B -> lqaMeets M K B N C")
		(theorem F lqaTakeC ((M K T A N C B D I E G class)) #"A = D /\ (N = I /\ (C = E /\ B = G)) -> (lqaTake M K T A N C B <-> lqaTake M K T D I E G)"
			(proof (by congr)))
		(def F local lqaAll ((M K T class) (dummy a n c b set)) wff #"A. a A. n A. c A. b lqaTake M K T a n c b")
		(def F local lqaAlls ((M K class) (dummy t set)) class #"{t | lqaAll M K t}")
		(theorem F lqaAllC ((M K T S class)) #"T = S -> (lqaAll M K T <-> lqaAll M K S)" (proof (by congr)))
		(theorem F lqaAt ((M K T class)) #"T e. lqaAlls M K -> lqaAll M K T" '(!! sx_abE t v lqaAllC))
		(theorem F lqaIn ((M K class) (y set)) #"lqaAll M K y -> y ec. lqaAlls M K" '(bi2i (ax_mp mEqId (!! indBeta t lqaAllC))))
		(theorem F lqaTakeOf ((M K T class) (a n c b set)) #"lqaAll M K T -> lqaTake M K T a n c b" (use-all '(a1 n1 c1 b1) '(a n c b) 'lqaTakeC))
		(theorem F lqaInner ((M class) (k a n c b set)) #"pr a (pr n c) e. lqaAlls M k /\ lqaEither M k a b -> lqaMeets M k b n c"
			`(Lmpd anr (Lmpd ,refl (Lsyl lqaTakeOf (Lsyl lqaAt anl)))))
		(theorem F lqaMeetsC ((M K B N C D E class)) #"D = E -> (ll_takes B N D /\ lqaEither M K C D <-> ll_takes B N E /\ lqaEither M K C E)" (proof (by congr)))
		(theorem F lqaMeetsPut ((M K B N C class) (d set)) #"ll_takes B N d /\ lqaEither M K C d -> lqaMeets M K B N C"
			'(!! xPut d1 xSetS (mpbird (Lsyl lqaMeetsC anr) anl)))
		(theorem F lqaMadeMeets ((M class) (i k a n c b set) (bound z set))
			#"(A. z (z es. i -> z ec. lqaAlls M k) /\ lqaMade i a n c) /\ lqaEither M k a b -> lqaMeets M k b n c"
			(let ((same (λ (l p) `(mpbid (Lsyl lqaEitherC (iand ,l ,refl)) ,p))))
				(open (snd 'anl)
					(list '()
						`(Lsyl lqaMeetsPut (iand
							(Lsyl lqaTakesNone (iand (Lsyl lqaNone (iand ,(fst 'anr) ,(snd (up 1)))) ,(fst (snd 'anr))))
							,(same (tr (fst 'anr) (sym (snd (snd 'anr)))) (snd (up 1))))))
					(list '()
						(let ((one (λ (p) (tr p `(sylc xPairEq ,refl (sylc xPairEq ,refl ,(sym (at 3 2))))))))
							`(!! opsUse z1 (La1i ,(tset '(0 . 0))) (!! opsUse d1 (La1i ,(tset '(2 b 0 . 0))) (Lsyl lqaMeetsPut (iand
								(Lsyl lqaTakesAll (iand ,(fst (at 3 1)) anr))
								(Lsyl lqaBoth (iand (iand ,(one (snd (at 3 1))) ,(one 'anr)) (iand ,(snd (up 3)) (Lsyl lqaNils (iand ,(at 3 2) ,(snd (up 3)))))))))))))
					(list '(v1 e1 r1 j1 c1)
						`(!! opsUse m1 (La1i ,(tset '(r1 . j1)))
							,(open `(Lsyl lqaPair (iand ,(fst (snd (at 2 1))) ,(snd (up 2))))
								(list '(p1 q1)
									(open `(Lsyl lqaInner (iand
											(sylc xElL (sylc xPairEq ,refl (sylc xPairEq ,(sym (at 3 2)) ,refl)) (Lmpd ,(fst (at 3 1)) (Lsyl (!! sxuSub z) ,(fst (fst (up 3))))))
											,(snd (snd 'anr))))
										(list '(x1)
											(let ((made (snd (at 5 1))))
												`(!! opsUse d1 (La1i ,(tset '(2 p1 . x1))) (Lsyl lqaMeetsPut (iand
													(Lsyl lqaTakesMore (iand (iand ,(fst (at 5 3)) (iand (iand ,(at 5 2) ,(fst (snd made))) anr)) ,(fst (at 5 4))))
													(Lsyl lqaBoth (iand (iand ,(snd (snd made)) anr) (iand ,(fst (snd (at 5 3))) ,(snd (at 5 4))))))))))))))))))
		(theorem F lqaTakesAlls ((M X class) (k set)) #"sx_ind ll_takesRule X -> X e. lqaAlls M k"
			`(!! sx_indInd2 i y z (exp (Lsyl lqaIn (!! iald a (!! iald n (!! iald c (!! iald b (exp (exp
				(Lsyl (!! lqaMadeMeets z) (iand (iand ,(fst (up 2)) (Lsyl lqaMadeStep (iand (Lsyl (bi1i lqaTakeAt) ,(snd (up 2))) ,(snd 'anl)))) anr))))))))))))
		(theorem F lqaTakes ((M class) (k a n c b set)) #"ll_takes a n c /\ lqaEither M k a b -> lqaMeets M k b n c" '(Lsyl lqaInner (anim1 lqaTakesAlls)))
		(theorem F lqaEitherOne ((M class) (k a b set)) #"k = mz /\ lqaEither M k a b -> lpr_value M a b"
			(cases* 'anr (snd 'anr) `(sylc absurd (La1i ,(ne 0 1)) ,(tr (sym (fst 'anl)) (fst 'anr)))))
		(theorem F lqaEitherTwo ((M class) (k a b set)) #"k = u1 /\ lqaEither M k a b -> lpr_value M b a"
			(cases* 'anr `(sylc absurd (La1i ,(ne 0 1)) ,(tr (sym (fst 'anr)) (fst 'anl))) (snd 'anr)))
		(define (takes-way k side of)
			`(!! opsUse k1 (La1i ,(tset k))
				,(open `(Lsyl lqaTakes (iand ,(fst 'anl) (,side (iand anr ,(snd 'anl)))))
					(list '(d1) (ex '(d1) `(iand ,(fst 'anr) (Lsyl ,of (iand ,(at 2 1) ,(snd 'anr)))))))))
		(def F local lqaOn ((M B N C class) (dummy d set)) wff #"E. d (ll_takes B N d /\ lpr_value M C d)")
		(theorem F lqaTakesOn ((M class) (a n c b set)) #"ll_takes a n c /\ lpr_value M a b -> lqaOn M b n c" (takes-way 0 'orld 'lqaEitherOne))
		(def F local lqaBack ((M A N C class) (dummy d set)) wff #"E. d (ll_takes A N d /\ lpr_value M d C)")
		(theorem F lqaTakesBack ((M class) (a n c b set)) #"ll_takes b n c /\ lpr_value M a b -> lqaBack M a n c" (takes-way 1 'orrd 'lqaEitherTwo))))
