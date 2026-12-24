# Lists of arguments that are related have the same length, so that a call takes both or none
(define-library (frontend lisp push args)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset the)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp push intro) close-0 close-1)
		(only (frontend lisp push values) last-step by)
		(prefix (only (frontend lisp push scopes) F) frontend/lisp/push/scopes:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/args"))
		(import-unit F frontend/lisp/push/scopes:F)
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

		# -- A list with N arguments
		(def F local lqaStep ((i y set) (dummy v a j t set)) wff
			#"E. a y = pr a (pr mz a) \/ E. v E. a E. j E. t (pr a (pr j t) e. i /\ y = pr (lm_pair v a) (pr (pAdd j u1) t))")
		(theorem F lqaStepC ((i y j x set)) #"i = j /\ y = x -> (lqaStep i y <-> lqaStep j x)" (proof (by congr)))
		(theorem F lqaStepAt ((i y set)) #"iterEdge i y ll_dropRule <-> lqaStep i y"
			(with-dummies (d1 d2 d3 d4) `(!! relationAt i1 y1 @ exp @ Lsyl lqaStepC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(theorem F lqaFirstStep ((a y i set)) #"a = a /\ y = pr a (pr mz a) -> lqaStep i y" '(:steps (by decide)))
		(theorem F lqaFirst ((a set)) #"ll_drop a mz a" `(ax_mp mEqId ,(close-0 'lqaStepAt 'lqaFirstStep '(a 0 . a))))
		(theorem F lqaMoreStep ((c v a n j x z y i set))
			#"(((((c = lm_pair v a /\ n = pAdd j u1) /\ x = pr a (pr j lm_nil)) /\ z = pr a (pr j lm_nil)) /\ y = pr c (pr n lm_nil)) /\ x es. i) /\ z es. i -> lqaStep i y"
			'(:steps (by decide)))
		(theorem F lqaMore ((c v a n j set)) #"(c = lm_pair v a /\ n = pAdd j u1) /\ ll_drop a j lm_nil -> ll_drop c n lm_nil"
			(close-1 'lqaStepAt 'lqaMoreStep '(c n 0 . 0) 'anl 'anr))
		(theorem F lqaDropNone ((b n set)) #"b = lm_nil /\ n = mz -> ll_drop b n lm_nil"
			`(mpbird (Lsyl lptDropC (iand ,refl (iand anr ,(sym 'anl)))) (La1i lqaFirst)))
		(def F local lqaTake ((M K T A N B class)) wff #"T = pr A (pr N lm_nil) -> lqaEither M K A B -> ll_drop B N lm_nil")
		(theorem F lqaTakeC ((M K T A N B C I D class)) #"A = C /\ (N = I /\ B = D) -> (lqaTake M K T A N B <-> lqaTake M K T C I D)" (proof (by congr)))
		(def F local lqaAll ((M K T class) (dummy a n b set)) wff #"A. a A. n A. b lqaTake M K T a n b")
		(def F local lqaAlls ((M K class) (dummy t set)) class #"{t | lqaAll M K t}")
		(theorem F lqaAllC ((M K T S class)) #"T = S -> (lqaAll M K T <-> lqaAll M K S)" (proof (by congr)))
		(theorem F lqaAt ((M K T class)) #"T e. lqaAlls M K -> lqaAll M K T" '(!! sx_abE t v lqaAllC))
		(theorem F lqaIn ((M K class) (y set)) #"lqaAll M K y -> y ec. lqaAlls M K" '(bi2i (ax_mp mEqId (!! indBeta t lqaAllC))))
		(theorem F lqaTakeAt ((M K T class) (a n b set)) #"lqaAll M K T -> lqaTake M K T a n b" (use-all '(a1 n1 b1) '(a n b) 'lqaTakeC))
		(theorem F lqaInner ((M class) (k a j b set)) #"pr a (pr j lm_nil) e. lqaAlls M k /\ lqaEither M k a b -> ll_drop b j lm_nil"
			`(Lmpd anr (Lmpd ,refl (Lsyl lqaTakeAt (Lsyl lqaAt anl)))))
		(def F local lqaMade ((I A N class) (dummy v c j set)) wff
			#"(A = lm_nil /\ N = mz) \/ E. v E. c E. j (pr c (pr j lm_nil) e. I /\ (A = lm_pair v c /\ N = pAdd j u1))")
		(theorem F lqaMadeNone ((I A N class)) #"A = lm_nil /\ N = mz -> lqaMade I A N" (with-dummies (d1 d2 d3) 'orl))
		(theorem F lqaLast ((i y a n set)) #"lqaStep i y /\ y = pr a (pr n lm_nil) -> lqaMade i a n"
			(open 'anl
				(list '(b0)
					(let* ((i `(xInjD xSetS (xSetP ,(tset 0) xSetS) xSetS (xSetP xSetS ,(tset '(0 . 0))) ,(tr (sym 'anr) (snd 'anl))))
							(j `(xInjD ,(tset 0) xSetS xSetS ,(tset '(0 . 0)) ,(snd i))))
						`(Lsyl lqaMadeNone (iand ,(tr (sym (fst i)) (snd j)) ,(sym (fst j))))))
				(list '(v0 b0 j0 t0)
					(let* ((i `(xInjD ,(tset '(2 v0 . b0)) (xSetP lqaAddSet xSetS) xSetS (xSetP xSetS ,(tset '(0 . 0))) ,(tr (sym (snd 'anr)) (snd 'anl))))
							(j `(xInjD lqaAddSet xSetS xSetS ,(tset '(0 . 0)) ,(snd i))))
						`(orrd ,(ex '(v0 b0 j0)
							`(iand (sylc xElL (sylc xPairEq ,refl (sylc xPairEq ,refl ,(snd j))) ,(fst 'anr)) (iand ,(sym (fst i)) ,(sym (fst j))))))))))
		(theorem F lqaOne ((M class) (i y k a n b set) (bound z set))
			#"((A. z (z es. i -> z ec. lqaAlls M k) /\ lqaStep i y) /\ y = pr a (pr n lm_nil)) /\ lqaEither M k a b -> ll_drop b n lm_nil"
			(open `(Lsyl lqaLast (iand ,(snd (fst 'anl)) ,(snd 'anl)))
				(list '() `(Lsyl lqaDropNone (iand (Lsyl lqaNone (iand ,(fst 'anr) ,(snd 'anl))) ,(snd 'anr))))
				(list '(v0 c0 j0)
					(open `(Lsyl lqaPair (iand ,(fst (snd 'anr)) ,(snd 'anl)))
						(list '(c1 d1)
							`(Lsyl lqaMore (iand (iand ,(fst 'anr) ,(snd (snd (at 2 1)))) (Lsyl lqaInner (iand
								(Lmpd ,(fst (at 2 1)) (Lsyl (!! sxuSub z) ,(downs 2 (fst (fst 'anl)))))
								,(snd (snd 'anr)))))))))))
		(theorem F lqaDropAll ((M X class) (k set)) #"sx_ind ll_dropRule X -> X e. lqaAlls M k"
			`(!! sx_indInd2 i y z (exp (Lsyl lqaIn (!! iald a (!! iald n (!! iald b (exp (exp
				(Lsyl (!! lqaOne z) (iand (iand (iand ,(fst (fst 'anl)) (Lsyl (bi1i lqaStepAt) ,(snd (fst 'anl)))) ,(snd 'anl)) anr)))))))))))
		(theorem F lqaDrop ((M class) (k a n b set)) #"ll_drop a n lm_nil /\ lqaEither M k a b -> ll_drop b n lm_nil"
			'(Lsyl lqaInner (anim1 lqaDropAll)))
		(theorem F lqaSame ((M class) (a n b set)) #"lpr_value M a b -> (ll_drop a n lm_nil <-> ll_drop b n lm_nil)"
			(let ((way (λ (k side) `(exp (!! opsUse k1 (La1i ,(tset k)) (Lsyl lqaDrop (iand ,(snd (up 1)) (,side (iand anr ,(fst (up 1)))))))))))
				`(ibid ,(way 0 'orld) ,(way 1 'orrd))))))
