# What the names of a datum are as the parameters of a lambda: how many arguments they take, and where each has its value
(define-library (frontend lisp push params)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(backend object proof eval)
		(frontend sx text terms)
		(only (frontend sx source tac) tset the)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp push intro) close-0 close-1)
		(only (frontend lisp push places) mp* head-ne)
		(prefix (only (frontend lisp push tables) F) frontend/lisp/push/tables:)
		(prefix (only (frontend lisp push counts) F) frontend/lisp/push/counts:)
		(prefix (only (frontend lisp source one-program) F) frontend/lisp/source/one-program:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/params"))
		(import-unit F frontend/lisp/push/tables:F)
		(import-unit F frontend/lisp/push/counts:F)
		(import-unit F frontend/lisp/source/one-program:F)
		(define (cat . xs) (string->symbol (foldr str "" xs)))
		(define z-nat '(La1i sx_isNat_Z))
		(define set-of-1 (the '(yb_set g x v) '(smSetSet xSetS (xSetP xSetS xSetS))))

		# -- A list without its first N + 1
		(theorem F lwqDropLess ((a v b n t set)) #"(a = lm_pair v b /\ pNat n) /\ ll_drop b n t -> ll_drop a (ms n) t"
			`(!! opsUse m1 (La1i smMsSet)
				(mpbid (Lsyl lptDropC (iand ,refl (iand anr ,refl)))
					(Lsyl lwxDropIn (iand (iand ,(fst (fst (up 1))) ,(tr 'anr `(Lsyl lwxNextNum ,(snd (fst (up 1)))))) ,(snd (up 1)))))))

		# -- Related lists have related lists behind the first N
		(def F local lwqRest ((M K B N S class) (dummy s set)) wff #"E. s (ll_drop B N s /\ lqaEither M K S s)")
		(theorem F lwqRestC ((M K B N S R class)) #"S = R -> (lwqRest M K B N S <-> lwqRest M K B N R)" (proof (by congr)))
		(def F local lwqMatch ((M K T A N B S class)) wff #"T = pr A (pr N S) -> lqaEither M K A B -> lwqRest M K B N S")
		(theorem F lwqMatchC ((M K T A N B S C I D R class)) #"A = C /\ (N = I /\ (B = D /\ S = R)) -> (lwqMatch M K T A N B S <-> lwqMatch M K T C I D R)" (proof (by congr)))
		(def F local lwqMatches ((M K T class) (dummy a n b s set)) wff #"A. a A. n A. b A. s lwqMatch M K T a n b s")
		(theorem F lwqMatchesC ((M K T S class)) #"T = S -> (lwqMatches M K T <-> lwqMatches M K S)" (proof (by congr)))
		(def F local lwqAlls ((M K class) (dummy t set)) class #"{t | lwqMatches M K t}")
		(theorem F lwqAllsAt ((M K T class)) #"T e. lwqAlls M K -> lwqMatches M K T" '(!! sx_abE t v lwqMatchesC))
		(theorem F lwqAllsIn ((M K class) (y set)) #"lwqMatches M K y -> y ec. lwqAlls M K" '(bi2i (ax_mp mEqId (!! indBeta t lwqMatchesC))))
		(theorem F lwqMatchAt ((M K T class) (a n b s set)) #"lwqMatches M K T -> lwqMatch M K T a n b s" (use-all '(a1 n1 b1 s1) '(a n b s) 'lwqMatchC))
		(theorem F lwqInner ((M class) (k a n b s set)) #"pr a (pr n s) e. lwqAlls M k /\ lqaEither M k a b -> lwqRest M k b n s"
			`(Lmpd anr (Lmpd ,refl (Lsyl lwqMatchAt (Lsyl lwqAllsAt anl)))))
		(theorem F lwqRestFirst ((M class) (k a b n s set)) #"(n = mz /\ s = a) /\ lqaEither M k a b -> lwqRest M k b n s"
			`(!! xPut s1 xSetS (iand
				(mpbird (Lsyl lptDropC (iand ,refl (iand ,(fst (fst 'anl)) anr))) (La1i lqaFirst))
				(mpbird (Lsyl lqaEitherC (iand ,(snd (fst 'anl)) anr)) ,(snd 'anl)))))
		(theorem F lwqRestMore ((M class) (k b c d n j s set)) #"(b = lm_pair c d /\ n = pAdd j u1) /\ lwqRest M k d j s -> lwqRest M k b n s"
			(open 'anr (list '(s1) (ex '(s1) `(iand (Lsyl lwxDropIn (iand ,(fst 'anl) ,(fst 'anr))) ,(snd 'anr))))))
		(theorem F lwqDropStep ((M class) (i y k a n b s set) (bound z set))
			#"((A. z (z es. i -> z ec. lwqAlls M k) /\ lqaStep i y) /\ y = pr a (pr n s)) /\ lqaEither M k a b -> lwqRest M k b n s"
			(open (snd (fst 'anl))
				(list '(b0)
					(let* ((i `(xInjD xSetS (xSetP ,(tset 0) xSetS) xSetS (xSetP xSetS xSetS) ,(tr (sym 'anr) (snd (fst 'anl))))) (j `(xInjD ,(tset 0) xSetS xSetS xSetS ,(snd i))))
						`(Lsyl lwqRestFirst (iand (iand ,(sym (fst j)) ,(tr (sym (snd j)) (fst i))) ,(snd 'anl)))))
				(list '(v0 b0 j0 t0)
					(let* ((i `(xInjD ,(tset '(2 v0 . b0)) (xSetP lqaAddSet xSetS) xSetS (xSetP xSetS xSetS) ,(tr (sym (snd 'anr)) (snd (fst 'anl))))) (j `(xInjD lqaAddSet xSetS xSetS xSetS ,(snd i))))
						(open `(Lsyl lqaPair (iand ,(sym (fst i)) ,(snd 'anl)))
							(list '(c1 d1)
								`(mpbid (Lsyl lwqRestC ,(down (snd j))) (Lsyl lwqRestMore (iand (iand ,(fst 'anr) ,(down (sym (fst j)))) (Lsyl lwqInner (iand
									(Lmpd ,(fst (at 2 1)) (Lsyl (!! sxuSub z) ,(fst (fst (fst (up 2)))))) ,(snd (snd 'anr)))))))))))))
		(theorem F lwqDropAll ((M X class) (k set)) #"sx_ind ll_dropRule X -> X e. lwqAlls M k"
			`(!! sx_indInd2 i y z (exp (Lsyl lwqAllsIn (!! iald a (!! iald n (!! iald b (!! iald s (exp (exp
				(Lsyl (!! lwqDropStep z) (iand (iand (iand ,(fst (fst 'anl)) (Lsyl (bi1i lqaStepAt) ,(snd (fst 'anl)))) ,(snd 'anl)) anr))))))))))))
		(theorem F lwqDrop ((M class) (k a n b s set)) #"ll_drop a n s /\ lqaEither M k a b -> lwqRest M k b n s" '(Lsyl lwqInner (anim1 lwqDropAll)))
		(def F local lwqSeen ((M C J V class) (dummy w set)) wff #"E. w (lwxHas C J w /\ lpr_value M V w)")
		(def F local lwqSeenBy ((M A J V class) (dummy w set)) wff #"E. w (lwxHas A J w /\ lpr_value M w V)")
		(def F local lwqBoth ((M K B J V class) (dummy w set)) wff #"E. w (lwxHas B J w /\ lqaEither M K V w)")
		(theorem F lwqHasBoth ((M class) (k a b j v set)) #"lqaEither M k a b /\ lwxHas a j v -> lwqBoth M k b j v"
			(open 'anr (list '(x1)
				`(!! opsUse s0 (La1i ,(tset '(2 v . x1)))
					,(open `(Lsyl lwqDrop (iand (mpbird (Lsyl lptDropC (iand ,refl (iand ,refl anr))) ,(snd (up 1))) ,(fst (fst (up 1)))))
						(list '(s1) (open `(Lsyl lqaPair (iand ,(down 'anr) ,(snd 'anr)))
							(list '(c1 d1) (ex '(c1)
								`(iand ,(ex '(d1) `(mpbid (Lsyl lptDropC (iand ,refl (iand ,refl ,(fst 'anr)))) ,(fst (at 2 1)))) ,(fst (snd 'anr))))))))))))
		(theorem F lwqTo ((M class) (a c j v set)) #"lpr_value M a c /\ lwxHas a j v -> lwqSeen M c j v"
			`(!! opsUse k1 (La1i ,(tset 0))
				,(open `(Lsyl lwqHasBoth (iand (orld (iand anr ,(fst (up 1)))) ,(snd (up 1))))
					(list '(w1) (ex '(w1) `(iand ,(fst 'anr)
						,(cases* (snd 'anr) (snd 'anr) `(sylc absurd (La1i ,(ne 0 1)) ,(tr (sym (at 3 1)) (fst 'anr))))))))))
		(theorem F lwqFrom ((M class) (a c j v set)) #"lpr_value M a c /\ lwxHas c j v -> lwqSeenBy M a j v"
			`(!! opsUse k1 (La1i ,(tset 1))
				,(open `(Lsyl lwqHasBoth (iand (orrd (iand anr ,(fst (up 1)))) ,(snd (up 1))))
					(list '(w1) (ex '(w1) `(iand ,(fst 'anr)
						,(cases* (snd 'anr) `(sylc absurd (La1i ,(ne 0 1)) ,(tr (sym (fst 'anr)) (at 3 1))) (snd 'anr))))))))

		# -- The parameters Q give the name X the argument J
		(def F local lwqRead ((X A J H V class)) wff #"lwxHas A J V -> pr X V e. H")
		(def F local lwqReads ((X A J H class) (dummy v set)) wff #"A. v lwqRead X A J H v")
		(def F local lwqGave ((X A J H class) (dummy v set)) wff #"E. v lwxHas A J v /\ lwqReads X A J H")
		(theorem F lwqGaveReads ((X A J H class)) #"lwqGave X A J H -> lwqReads X A J H" (with-dummies (v1) 'anr))
		(def F local lwqGive ((Q X J A G H class)) wff #"lm_binds Q A G H -> lwqGave X A J H")
		(def F local lwqGives ((Q X J class) (dummy a g h set)) wff #"A. a A. g A. h lwqGive Q X J a g h")
		(theorem F lwqReadC ((X A J H V W class)) #"V = W -> (lwqRead X A J H V <-> lwqRead X A J H W)" (proof (by congr)))
		(theorem F lwqGiveC ((Q X J A G H B K L class)) #"A = B /\ (G = K /\ H = L) -> (lwqGive Q X J A G H <-> lwqGive Q X J B K L)" (proof (by congr)))
		(theorem F lwqGivesC ((Q R X Y J K class)) #"Q = R /\ (X = Y /\ J = K) -> (lwqGives Q X J <-> lwqGives R Y K)" (proof (by congr)))
		(theorem F lwqGiveSet ((Q X J class) (a g x v h set)) #"lwqGives Q X J -> lwqGive Q X J a (yb_set g x v) h" (use-all '(a1 g1 h1) `(a ,set-of-1 h) 'lwqGiveC))
		(theorem F lwqGiveOf ((Q X J class) (a g h set)) #"lwqGives Q X J -> lwqGive Q X J a g h" (use-all '(a1 g1 h1) '(a g h) 'lwqGiveC))
		(theorem F lwqReadOf ((X A J H class) (v set)) #"lwqReads X A J H -> lwqRead X A J H v" (use-all '(v1) '(v) 'lwqReadC))
		(theorem F lwqHasFirst ((a v b set)) #"a = lm_pair v b -> lwxHas a mz v"
			`(!! xPut x1 xSetS (mpbird (Lsyl lptDropC (iand ,refl (iand ,refl (sylc xPairEq ,refl (sylc xPairEq ,refl anr))))) ,(down (snd 'lwxHere)))))
		(theorem F lwqHasOnly ((a v b w set)) #"a = lm_pair v b /\ lwxHas a mz w -> w = v"
			(open 'anr (list '(y1) (fst `(xInjD xSetS xSetS xSetS xSetS ,(snd `(xInjD ,(tset 2) (xSetP xSetS xSetS) ,(tset 2) (xSetP xSetS xSetS)
				,(tr `(Lsyl (lwxDropZeroAt ,(tset '(2 w . y1))) anr) (fst 'anl)))))))))
		(theorem F lwqGaveFirst ((q x a g h set)) #"lwxKeeps q x /\ lm_binds (lm_qArg x q) a g h -> lwqGave x a mz h"
			(open '(Lsyl lwxFirstOf anr)
				(list '(v1 b1)
					(let ((kept `(Lmpd (La1i (ax_mp (ax_mp (iani mEqId mEqId) orl) (bi2i (smSetAt xSetS xSetS)))) (Lsyl lwxStillOf (Lmpd ,(snd 'anr) (Lsyl lwxKeepSet ,(fst 'anl)))))))
						`(iand ,(ex '(v1) `(Lsyl lwqHasFirst ,(fst 'anr)))
							(!! iald w1 (exp (sylc xElL (sylc xPairEq ,refl ,(sym `(Lsyl lwqHasOnly (iand ,(down (fst 'anr)) anr)))) ,(down kept)))))))))
		(theorem F lwqHasNext ((a v b j w set)) #"a = lm_pair v b /\ pNat j -> (lwxHas a (ms j) w <-> lwxHas b j w)"
			`(!! exeqd x (!! opsUse n1 (La1i smMsSet)
				(bitr3d (Lsyl lptDropC (iand ,refl (iand anr ,refl)))
					(Lsyl (lwxDropBehindAt ,(tset '(2 w . x))) (iand (iand ,(fst (up 1)) anr) ,(snd (up 1))))))))
		(theorem F lwqGaveNext ((q x y a j g h set)) #"(pNat j /\ lwqGives q x j) /\ lm_binds (lm_qArg y q) a g h -> lwqGave x a (ms j) h"
			(open '(Lsyl lwxFirstOf anr)
				(list '(v1 b1)
					(let ((gave `(Lmpd ,(snd 'anr) (Lsyl lwqGiveSet ,(snd (fst 'anl))))) (next `(Lsyl lwqHasNext (iand ,(fst 'anr) ,(fst (fst 'anl))))))
						`(iand (mpbird (!! exeqd w1 ,next) ,(fst gave))
							(!! iald w1 (exp (Lmpd (mpbid ,(down next) anr) ,(down `(Lsyl lwqReadOf (Lsyl lwqGaveReads ,gave)))))))))))

		(theorem F lwqReadFirst ((q x set) (bound a g h set)) #"lwxKeeps q x -> lwqGives (lm_qArg x q) x mz" '(!! iald a (!! iald g (!! iald h (exp lwqGaveFirst)))))
		(theorem F lwqReadNext ((q x y j set) (bound a g h set)) #"pNat j /\ lwqGives q x j -> lwqGives (lm_qArg y q) x (ms j)" '(!! iald a (!! iald g (!! iald h (exp lwqGaveNext)))))
		(theorem F lwqVarSet ((M class) (q z x j set)) #"lwqGives q x j -> lpg_var M (lpr_args q z) x mz j"
			`(!! lwxAtIn g h (exp ,(open '(Lsyl lwxArgsOf anr)
				(list '(a1 c1 u1 k1)
					(let ((value (fst (fst (snd 'anr)))) (gave `(Lmpd ,(snd (snd 'anr)) (Lsyl lwqGiveOf ,(fst 'anl)))))
						`(iand
							,(open (fst gave) (list '(v1) (open `(Lsyl lwqFrom (iand ,(down value) anr))
								(list '(w1) (ex '(w1) `(Lsyl lwxLookArgsIn (iand ,(downs 2 (fst 'anr)) ,(fst 'anr))))))))
							(!! iald v (exp ,(open `(Lsyl lwqTo (iand ,(down value) (Lsyl lwxLookArgs (iand ,(down (fst 'anr)) anr))))
								(list '(w1) (ex '(w1) `(iand ,(snd 'anr) (Lmpd ,(fst 'anr) (Lsyl lwqReadOf ,(downs 2 `(Lsyl lwqGaveReads ,gave)))))))))))))))))

		# -- What the parameters Q and the set T of their names are for the names L, which the datum D gives
		(def F local lwqOnly ((L T class) (dummy w set)) wff #"A. w (lwiWord w -> (lps_index w L sx_Z = sx_None <-> ~ lp_sym (lpd_chars w) e. T))")
		(def F local lwqOnlyAt ((L T W class)) wff #"lwiWord W -> (lps_index W L sx_Z = sx_None <-> ~ lp_sym (lpd_chars W) e. T)")
		(theorem F lwqOnlyAtC ((L T W V class)) #"W = V -> (lwqOnlyAt L T W <-> lwqOnlyAt L T V)" (proof (by congr)))
		(theorem F lwqOnlySet ((L T class) (w set)) #"lwqOnly L T -> lwqOnlyAt L T w" (use-all '(w1) '(w) 'lwqOnlyAtC))
		(define (is-set p) `(Lsyl sx_indSet ,p))
		(theorem F lwqOnlyOf ((L T W class)) #"lwqOnly L T /\ lwiWord W -> (lps_index W L sx_Z = sx_None <-> ~ lp_sym (lpd_chars W) e. T)"
			`(Lmpd anr (!! opsUse w1 ,(is-set 'anr) (mpbid (Lsyl lwqOnlyAtC anr) (Lsyl lwqOnlySet ,(fst 'anl))))))
		(def F local lwqPlace ((Q L W J class)) wff #"lwiWord W /\ lps_index W L sx_Z = sx_Some J -> lwqGives Q (lp_sym (lpd_chars W)) (natv J)")
		(theorem F lwqPlaceC ((Q L W J V K class)) #"W = V /\ J = K -> (lwqPlace Q L W J <-> lwqPlace Q L V K)" (proof (by congr)))
		(def F local lwqPlaces ((Q L class) (dummy w j set)) wff #"A. w A. j lwqPlace Q L w j")
		(theorem F lwqPlaceSet ((Q L class) (w j set)) #"lwqPlaces Q L -> lwqPlace Q L w j" (use-all '(w1 j1) '(w j) 'lwqPlaceC))
		(theorem F lwqPlaceOf ((Q L W J class)) #"(lwqPlaces Q L /\ sx_isNat J) /\ (lwiWord W /\ lps_index W L sx_Z = sx_Some J) -> lwqGives Q (lp_sym (lpd_chars W)) (natv J)"
			`(Lmpd anr (!! opsUse w1 ,(is-set (fst 'anr)) (!! opsUse j1 ,(is-set (snd (fst 'anl)))
				(mpbid (Lsyl lwqPlaceC (iand ,(at 2 1) ,(at 2 2))) (Lsyl lwqPlaceSet ,(fst (fst (up 2)))))))))
		(def F local lwqKeep ((Q T X class)) wff #"~ X e. T -> lwxKeeps Q X")
		(theorem F lwqKeepC ((Q T X Y class)) #"X = Y -> (lwqKeep Q T X <-> lwqKeep Q T Y)" (proof (by congr)))
		(def F local lwqKept ((Q T class) (dummy x set)) wff #"A. x (~ x e. T -> lwxKeeps Q x)")
		(def F local lwqFit ((L Q T class)) wff #"(lwqOnly L T /\ lwqPlaces Q L) /\ lwqKept Q T")
		(theorem F lwqKeptOf ((Q T class) (x set)) #"lwqKept Q T -> ~ x e. T -> lwxKeeps Q x" (use-all '(x1) '(x) 'lwqKeepC))

		# -- No names
		(theorem F lwqOnlyNone ((W class)) #"lwqOnlyAt sx_Nil mz W" `(ibid (La1i (La1i lnNot0)) (exp (Lsyl lwiIndexNil (iand anl ,z-nat)))))
		(theorem F lwqPlaceNone ((Q W J class)) #"lwqPlace Q sx_Nil W J" `(sylc absurd (La1i lwiNoSome) ,(tr (sym `(Lsyl lwiIndexNil (iand anl ,z-nat))) 'anr)))
		(theorem F lwqFitNone () #"lwqFit sx_Nil lm_qEnd mz"
			'(iani (iani (!! ax_gen w lwqOnlyNone) (!! ax_gen w (!! ax_gen j lwqPlaceNone))) (!! ax_gen x (La1i lwxKeepsEnd))))

		# -- 1 name more
		(theorem F lwqNatC ((A B class)) #"A = B -> (pNat A <-> pNat B)" (proof (by congr)))
		(def F local lwqNew ((W K X Q T class)) wff #"((lwiWord W /\ lwiFrame K) /\ (lwnOut W K /\ X = lp_sym (lpd_chars W))) /\ lwqFit K Q T")
		(define word (fst (fst 'anl)))
		(define new-is (snd (snd 'anl)))
		(define new-cons `(Lsyl lwnSomeCons ,(fst 'anl)))
		(theorem F lwqNewOut ((W K class) (x q t set)) #"lwqNew W K x q t -> ~ x e. t"
			`(mtbird (Lsyl lnInC (iand ,new-is ,refl)) (mpbid (Lsyl lwqOnlyOf (iand ,(fst (fst 'anr)) ,word)) ,(fst (snd 'anl)))))
		(theorem F lwqNameIs ((W V class) (x set)) #"(lwiWord W /\ lwiWord V) /\ x = lp_sym (lpd_chars W) -> (W = V <-> lp_sym (lpd_chars V) = x)"
			`(ibid
				(exp ,(tr (sym '(Lsyl lwkNameC (Lsyl lwiCharsC anr))) (sym (down 'anr))))
				(exp (Lsyl lwiName (iand ,(fst 'anl) ,(tr (sym (down 'anr)) (sym 'anr)))))))
		(define name-set `(xSetP ,(tset 10) sxd_spSet))
		(theorem F lwqNewOnly ((W K class) (x q t set) (bound w set)) #"lwqNew W K x q t -> lwqOnly (sx_Cons W K) (lt_add t x)"
			`(!! iald w (exp (bitr4d
				(bitrd (Lsyl lwnOutCons (iand anr ,(down new-cons)))
					(aneqd (noteqd (Lsyl lwqNameIs (iand (iand ,(down word) anr) ,(down new-is)))) (Lsyl lwqOnlyOf (iand ,(down (fst (fst 'anr))) anr))))
				(La1i (bitr (noteqi (lnAddAt ,name-set)) (bitr notor ancomb)))))))
		(theorem F lwqSucc ((N class)) #"pNat N -> ms N = pAdd u1 N" (proof (by lia)))
		(theorem F lwqReadOn ((X J K class) (q x set) (hx #"xSet X") (hj #"xSet J")) #"(pNat J /\ K = ms J) /\ lwqGives q X J -> lwqGives (lm_qArg x q) X K"
			`(!! opsUse y1 (La1i hx) (!! opsUse j1 (La1i hj)
				(mpbid (Lsyl lwqGivesC (iand ,refl (iand ,(at 2 1) ,(tr `(Lsyl Tsuceq ,(at 2 2)) (sym (snd (fst (up 2))))))))
					(Lsyl (!! lwqReadNext a1 g1 h1) (iand
						(mpbird (Lsyl lwqNatC ,(at 2 2)) ,(fst (fst (up 2))))
						(mpbird (Lsyl lwqGivesC (iand ,refl (iand ,(at 2 1) ,(at 2 2)))) ,(snd (up 2)))))))))
		(theorem F lwqNewPlace ((W K V J class) (x q t set))
			#"lwqNew W K x q t /\ (lwiWord V /\ lps_index V (sx_Cons W K) sx_Z = sx_Some J) -> lwqGives (lm_qArg x q) (lp_sym (lpd_chars V)) (natv J)"
			(let* ((known (λ (p) (downs 2 p))) (typed (known new-cons)) (v (down (fst 'anr))) (is (down (snd 'anr))))
				(cases* '(La1i em)
					`(mpbird (Lsyl lwqGivesC (iand ,refl (iand
							(mpbid (Lsyl lwqNameIs (iand (iand ,(known word) ,v) ,(known new-is))) anr)
							,(tr `(Lsyl natvEq (Lsyl sx_Some_inj1 ,(tr (sym is) `(Lsyl lwiIndexHit (iand (iand (iand ,v ,typed) ,z-nat) anr))))) '(La1i natv_Z)))))
						(Lsyl (!! lwqReadFirst a1 g1 h1) (Lmpd (Lsyl lwqNewOut ,(up 2)) (Lsyl lwqKeptOf ,(known (snd 'anr))))))
					(open `(Lsyl lwiIndexTail (iand (iand ,v ,typed) anr))
						(list '() `(sylc absurd (La1i lwiNoSome) ,(tr (sym (snd 'anr)) (down is))))
						(list '(a1 b1)
							(let ((a-nat (fst (fst 'anr))) (both (fst (snd 'anr))))
								`(Lsyl (lwqReadOn ,name-set sxd_natvSet) (iand
									(iand (Lsyl natvNat ,a-nat)
										,(tr (sym `(Lsyl natvEq (Lsyl sx_Some_inj1 ,(tr (sym (snd both)) (down is))))) (tr (snd (snd 'anr)) (sym `(Lsyl lwqSucc (Lsyl natvNat ,a-nat))))))
									(Lsyl lwqPlaceOf (iand (iand ,(down (known (snd (fst 'anr)))) ,a-nat) (iand ,(down v) ,(fst both))))))))))))
		(theorem F lwqNewPlaces ((W K class) (x q t set) (bound w j set)) #"lwqNew W K x q t -> lwqPlaces (lm_qArg x q) (sx_Cons W K)"
			'(!! iald w (!! iald j (exp lwqNewPlace))))
		(theorem F lwqNewKept ((W K class) (x q t set) (bound y set)) #"lwqNew W K x q t -> lwqKept (lm_qArg x q) (lt_add t x)"
			(let ((out '(Lsyl (bi1i notor) (mtbid (La1i (lnAddAt xSetS)) anr))))
				`(!! iald y (exp (Lsyl (lwxKeepsArg xSetS) (iand ,(snd out) (Lmpd ,(fst out) (Lsyl lwqKeptOf ,(down (snd 'anr))))))))))
		(theorem F lwqFitMore ((W K class) (x q t set)) #"lwqNew W K x q t -> lwqFit (sx_Cons W K) (lm_qArg x q) (lt_add t x)"
			'(iand (iand (!! lwqNewOnly w1) (!! lwqNewPlaces w1 j1)) (!! lwqNewKept y1)))
		(theorem F lwqFitC ((L Q T R S class)) #"Q = R /\ T = S -> (lwqFit L Q T <-> lwqFit L R S)" (proof (by congr)))
		(define add-set '(lnAddSet xSetS xSetS))
		(theorem F lwqArgC ((X Q R class)) #"Q = R -> lm_qArg X Q = lm_qArg X R" (proof (by congr)))
		(theorem F lwqAddC ((T S X class)) #"T = S -> lt_add T X = lt_add S X" (proof (by congr)))
		(define none-set (tset '(0 . 0)))
		(theorem F lwqFitOne ((W class) (x set)) #"lwiWord W /\ x = lp_sym (lpd_chars W) -> lwqFit (sx_Cons W sx_Nil) (lm_qArg x lm_qEnd) (lt_add mz x)"
			`(!! opsUse q1 (La1i ,none-set) (!! opsUse t1 (La1i ,(tset 0))
				(mpbid (Lsyl lwqFitC (iand (Lsyl lwqArgC ,(at 2 1)) (Lsyl lwqAddC ,(at 2 2))))
					(Lsyl lwqFitMore (iand
						(iand (iand ,(fst (up 2)) (La1i sx_isList_Nil)) (iand (Lsyl lwnOutNil ,(fst (up 2))) ,(snd (up 2))))
						(mpbird (Lsyl lwqFitC (iand ,(at 2 1) ,(at 2 2))) (La1i lwqFitNone))))))))

		# -- The rules of the text for parameters
		(theorem F lwqFreeC ((A B class)) #"A = B -> (lt_free A <-> lt_free B)" (proof (by congr)))
		(define step '(:steps (by decide lt_free (same lwqFreeC))))
		(theorem F lwqNoneStep ((y i set)) #"mz = mz /\ y = pr lm_nil (pr lm_qEnd mz) -> loParams i y" step)
		(theorem F lwqParamsNone () #"lt_params lm_nil lm_qEnd mz" `(ax_mp mEqId ,(close-0 'loParamsAt 'lwqNoneStep '((0 . 0) (0 . 0) . 0))))
		(theorem F lwqMoreStep ((x d q t c z y i set))
			#"(((((lt_free x /\ ~ x e. t) /\ c = pr d (pr q t)) /\ z = pr d (pr q t)) /\ y = pr (lm_pair x d) (pr (lm_qArg x q) (lt_add t x))) /\ c es. i) /\ z es. i -> loParams i y"
			step)
		(theorem F lwqRestStep ((x t y i set)) #"(lt_free x /\ t = lt_add mz x) /\ y = pr x (pr (lm_qRest x) t) -> loParams i y" step)
		(theorem F lwqParamsRest0 ((x t set)) #"lt_free x /\ t = lt_add mz x -> lt_params x (lm_qRest x) t" (close-0 'loParamsAt 'lwqRestStep '(x (1 . x) . t)))
		(theorem F lwqParamsMore ((x d q t set)) #"(lt_free x /\ ~ x e. t) /\ lt_params d q t -> lt_params (lm_pair x d) (lm_qArg x q) (lt_add t x)"
			(close-1 'loParamsAt 'lwqMoreStep `((2 x . d) (2 x . q) . ,(the '(lt_add t x) add-set)) 'anl 'anr))
		(theorem F lwqParamsC ((D Q T A B C class)) #"D = A /\ (Q = B /\ T = C) -> (lt_params D Q T <-> lt_params A B C)" (proof (by congr)))
		(theorem F lwqParamsRest ((x set)) #"lt_free x -> lt_params x (lm_qRest x) (lt_add mz x)"
			`(!! opsUse t1 (La1i (lnAddSet ,(tset 0) xSetS)) (mpbid (Lsyl lwqParamsC (iand ,refl (iand ,refl anr))) (Lsyl lwqParamsRest0 (iand anl anr)))))

		# -- What the datum D of the names L is as the parameters Q, whose names are T, and that P binds the frame of a call to them
		(def F local lwqHas ((D L Q T P class)) wff #"(lt_params (lpd_datum D) Q T /\ lpg_takes Q (lpd_count (lps_count D)) P) /\ lwqFit L P T")
		(theorem F lwqHasC ((D L Q T P R S U class)) #"Q = R /\ (T = S /\ P = U) -> (lwqHas D L Q T P <-> lwqHas D L R S U)" (proof (by congr)))
		(def F local lwqSome ((D L class) (dummy q t p set)) wff #"E. q E. t E. p lwqHas D L q t p")
		(theorem F lwqSomeC ((D L C K class)) #"D = C /\ L = K -> (lwqSome D L <-> lwqSome C K)" (proof (by congr)))
		(theorem F lwqSomeIn ((D L Q T P class) (hq #"xSet Q") (ht #"xSet T") (hp #"xSet P")) #"lwqHas D L Q T P -> lwqSome D L"
			`(!! xPut q1 hq (!! xPut t1 ht (!! xPut p1 hp (mpbird (Lsyl lwqHasC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) ,(up 3))))))
		(theorem F lwqTakesC ((Q N M P class)) #"N = M -> (lpg_takes Q N P <-> lpg_takes Q M P)" (proof (by congr)))
		(theorem F lwqCountC ((X Y class)) #"X = Y -> lpd_count X = lpd_count Y" (proof (by congr)))
		(theorem F lps_params__rc_stepEq ((R X class) (x set)) #"X = x -> lps_params__rc_step R X = lps_params__rc_step R x"
			'(Lmpd (La1i (!! ax_gen z (La1i mEqId))) (!! lps_params__rc_cong z)))
		(generate F (λ (env mutation)
			(map (λ (r) (equation env r))
				(let ((pair '(sx_ldPair A R)) (sym-w '(sx_ldSym W)) (no (λ (s) `(wn (wceq (sx_head D) (,s))))))
					(let ((pair-of (list '(ws_isSet A) '(ws_isSet R) `(sx_sized ,pair))) (sym-of (list '(ws_isSet W) `(sx_sized ,sym-w))))
						(list
							(list 'lwqParamsPairE '(A R) pair-of (list 'lps_params pair)) (list 'lwqCountPairE '(A R) pair-of (list 'lps_count pair))
							(list 'lwqParamsSymE '(W) sym-of (list 'lps_params sym-w)) (list 'lwqCountSymE '(W) sym-of (list 'lps_count sym-w))
							(list 'lwqCountNilE '() '((sx_sized (sx_ldNil))) '(lps_count (sx_ldNil)))
							(list 'lwqParamsOtherE '(D) (list '(ws_isSet D) '(sx_sized D) (no 'sym_ldPair) (no 'sym_ldSym)) '(lps_params__rc_step (lps_params__rc_G) D))))))))
		(define (sized p) `(Lsyl sx_isLDatumSized ,p))

		# no parameters
		(theorem F lwqHasNone () #"lwqHas sx_ldNil sx_Nil lm_qEnd mz lm_qEnd"
			`(iani
				(ax_mp tru (iand
					(mpbird (Lsyl lwqParamsC (iand (La1i lpd_datumNil) (iand ,refl ,refl))) (La1i lwqParamsNone))
					(mpbird (Lsyl lwqTakesC ,(tr `(Lsyl lwqCountC (Lsyl lwqCountNilE ,(sized '(La1i sx_isLDatum_ldNil))))
						(tr '(La1i lpd_countFalse) `(sylc xPairEq ,refl (La1i natv_Z))))) (La1i lwcTakesEnd))))
				lwqFitNone))
		(theorem F lwqSomeNone ((D L class)) #"D = sx_ldNil /\ L = sx_Nil -> lwqSome D L"
			`(mpbird (Lsyl lwqSomeC Lid) (La1i (ax_mp lwqHasNone (lwqSomeIn ,none-set ,(tset 0) ,none-set)))))
		# 1 for all arguments
		(define free-is `(mpbird (Lsyl lwqFreeC anr) (Lsyl lwkFree anl)))
		(theorem F lwqHasRest ((W class) (x set)) #"(lwiWord W /\ lwnFree W) /\ x = lp_sym (lpd_chars W) -> lwqHas (sx_ldSym W) (sx_Cons W sx_Nil) (lm_qRest x) (lt_add mz x) (lm_qArg x lm_qEnd)"
			`(iand
				(iand
					(mpbird (Lsyl lwqParamsC (iand ,(tr `(Lsyl lpd_datumSym ,(fst 'anl)) (sym 'anr)) (iand ,refl ,refl))) (Lsyl lwqParamsRest ,free-is))
					(mpbird (Lsyl lwqTakesC ,(tr `(Lsyl lwqCountC ,(mp* 'lwqCountSymE (is-set (fst 'anl)) (sized `(Lsyl sx_isLDatum_ldSym ,(fst 'anl)))))
						(tr '(La1i lpd_countTrue) `(sylc xPairEq ,refl (La1i natv_Z))))) (La1i lwcTakesRest)))
				(Lsyl lwqFitOne (anim1 anl))))
		(theorem F lwqSomeRest ((D L W class)) #"(D = sx_ldSym W /\ L = sx_Cons W sx_Nil) /\ (lwiWord W /\ lwnFree W) -> lwqSome D L"
			`(mpbird (Lsyl lwqSomeC anl) (!! opsUse x1 (La1i ,name-set)
				(Lsyl (lwqSomeIn ,(tset '(1 . x1)) (lnAddSet ,(tset 0) xSetS) ,(tset '(2 x1 0 . 0))) (Lsyl lwqHasRest (anim1 anr))))))
		# 1 parameter more
		(def F local lwqOthers ((D class)) class #"ws_if (sx_head (sx_arg1 (lps_count D)) = sym_True) u1 mz")
		(def F local lwqNumber ((D class)) class #"natv (sx_arg2 (lps_count D))")
		(define all-set `(ax_mp ,(num-set 0) (ax_mp ,(num-set 1) sxd_ifSet)))
		(theorem F lwqCountOfC ((A B N M class))
			#"A = B /\ N = M -> ll_count (ws_if (sx_head A = sym_True) u1 mz) (natv N) = ll_count (ws_if (sx_head B = sym_True) u1 mz) (natv M)" (proof (by congr)))
		(theorem F lwqCountOf ((B N class)) #"lpd_count (sx_lCount B N) = ll_count (ws_if (sx_head B = sym_True) u1 mz) (natv N)"
			'(ax_mp (iani sx_arg1Node sx_arg2Node) lwqCountOfC))
		(theorem F lwqNumberNat ((D class)) #"sx_isLDatum D -> sx_isNat (sx_arg2 (lps_count D))" (snd (snd '(Lsyl sx_isLCountInv lps_countTy))))
		(theorem F lwqCountPair ((A R class)) #"sx_isLDatum A /\ sx_isLDatum R -> lpd_count (lps_count (sx_ldPair A R)) = ll_count (lwqOthers R) (ms (lwqNumber R))"
			(tr `(Lsyl lwqCountC ,(mp* 'lwqCountPairE (is-set 'anl) (is-set 'anr) (sized (mp* 'sx_isLDatum_ldPair 'anl 'anr))))
				(tr '(La1i lwqCountOf) `(sylc xPairEq ,refl (Lsyl sxa_incV (Lsyl lwqNumberNat anr))))))
		(def F local lwqPast ((W R K X Q T P class)) wff
			#"(((lwiWord W /\ lwnFree W) /\ X = lp_sym (lpd_chars W)) /\ (sx_isLDatum R /\ (lwiFrame K /\ lwnOut W K))) /\ lwqHas R K Q T P")
		(define free (fst (fst 'anl)))
		(define past-is (snd (fst 'anl)))
		(define rest (fst (snd 'anl)))
		(define own (snd (snd 'anl)))
		(theorem F lwqPastNew ((W R K class) (x q t p set)) #"lwqPast W R K x q t p -> lwqNew W K x p t"
			`(iand (iand (iand ,(fst free) ,(fst own)) (iand ,(snd own) ,past-is)) ,(snd 'anr)))
		(theorem F lwqPastParams ((W R K class) (x q t p set)) #"lwqPast W R K x q t p -> lt_params (lpd_datum (sx_ldPair (sx_ldSym W) R)) (lm_qArg x q) (lt_add t x)"
			`(!! opsUse d1 (La1i sxd_trSet) (mpbird
				(Lsyl lwqParamsC (iand
					,(tr (down (mp* 'lpd_datumPair `(Lsyl sx_isLDatum_ldSym ,(fst free)) rest))
						`(sylc xPairEq ,refl (sylc xPairEq ,(tr (down `(Lsyl lpd_datumSym ,(fst free))) (sym (down past-is))) ,(sym 'anr))))
					(iand ,refl ,refl)))
				(Lsyl lwqParamsMore (iand
					(iand (mpbird (Lsyl lwqFreeC ,(down past-is)) (Lsyl lwkFree ,(down free))) (Lsyl lwqNewOut (Lsyl lwqPastNew anl)))
					(mpbird (Lsyl lwqParamsC (iand anr (iand ,refl ,refl))) ,(down (fst (fst 'anr)))))))))
		(theorem F lwqPastTakes ((W R K class) (x q t p set)) #"lwqPast W R K x q t p -> lpg_takes (lm_qArg x q) (lpd_count (lps_count (sx_ldPair (sx_ldSym W) R))) (lm_qArg x p)"
			`(mpbird (Lsyl lwqTakesC (Lsyl lwqCountPair (iand (Lsyl sx_isLDatum_ldSym ,(fst free)) ,rest)))
				(Lsyl (lwcTakesArgAt xSetS xSetS xSetS ,all-set sxd_natvSet) (iand (Lsyl natvNat (Lsyl lwqNumberNat ,rest)) ,(snd (fst 'anr))))))
		(theorem F lwqHasMore ((W R K class) (x q t p set))
			#"lwqPast W R K x q t p -> lwqHas (sx_ldPair (sx_ldSym W) R) (sx_Cons W K) (lm_qArg x q) (lt_add t x) (lm_qArg x p)"
			'(iand (iand lwqPastParams lwqPastTakes) (Lsyl lwqFitMore lwqPastNew)))
		(theorem F lwqSomeMore ((D L W R K class))
			#"((D = sx_ldPair (sx_ldSym W) R /\ L = sx_Cons W K) /\ ((lwiWord W /\ lwnFree W) /\ (sx_isLDatum R /\ (lwiFrame K /\ lwnOut W K)))) /\ lwqSome R K -> lwqSome D L"
			`(mpbird (Lsyl lwqSomeC ,(fst 'anl)) ,(open 'anr
				(list '(q1 t1 p1) `(!! opsUse x1 (La1i ,name-set)
					(Lsyl (lwqSomeIn ,(tset '(2 x1 . q1)) ,add-set ,(tset '(2 x1 . p1))) (Lsyl lwqHasMore
						(iand (iand (iand ,(fst (snd (fst (up 2)))) anr) ,(snd (snd (fst (up 2))))) ,(at 2 1)))))))))

		# -- Each list of names is the parameters of a lambda
		(theorem F lwqParamsPair ((A R class)) #"sx_isLDatum A /\ sx_isLDatum R -> lps_params (sx_ldPair A R) = sx_ldPair A (lps_params R)"
			(mp* 'lwqParamsPairE (is-set 'anl) (is-set 'anr) (sized (mp* 'sx_isLDatum_ldPair 'anl 'anr))))
		(theorem F lwqParamsSym ((W class)) #"lwiWord W -> lps_params (sx_ldSym W) = sx_ldPair (sx_ldSym W) sx_ldNil" (mp* 'lwqParamsSymE (is-set 'Lid) (sized 'sx_isLDatum_ldSym)))
		(theorem F lwqParamsOther ((D class)) #"sx_isLDatum D /\ (~ sx_head D = sym_ldPair /\ ~ sx_head D = sym_ldSym) -> lps_params D = D"
			(tr `(Lsyl lps_params_eq ,(is-set 'anl)) (mp* 'lwqParamsOtherE (is-set 'anl) (sized 'anl) (fst 'anr) (snd 'anr))))
		(def F local lwqEach ((D class) (dummy l set)) wff #"A. l (lps_names (lps_params D) sx_Nil = sx_Some l -> lwqSome D l)")
		(def F local lwqEachAt ((D L class)) wff #"lps_names (lps_params D) sx_Nil = sx_Some L -> lwqSome D L")
		(theorem F lwqEachC ((D C class)) #"D = C -> (lwqEach D <-> lwqEach C)" (proof (by congr)))
		(theorem F lwqEachAtC ((D L K class)) #"L = K -> (lwqEachAt D L <-> lwqEachAt D K)" (proof (by congr)))
		(theorem F lwqEachSet ((D class) (l set)) #"lwqEach D -> lwqEachAt D l" (use-all '(l1) '(l) 'lwqEachAtC))
		(theorem F lwqEachOf ((D L class)) #"(lwqEach D /\ ws_isSet L) /\ lps_names (lps_params D) sx_Nil = sx_Some L -> lwqSome D L"
			`(Lmpd anr (!! opsUse l1 ,(snd 'anl) (mpbid (Lsyl lwqEachAtC anr) (Lsyl lwqEachSet ,(fst (fst 'anl)))))))
		(def F local lwqTail ((D class)) wff #"sx_head D = sym_ldPair -> lwqEach (sx_arg2 D)")
		(theorem F lwqNamesC ((D C class)) #"D = C -> lps_names D sx_Nil = lps_names C sx_Nil" (proof (by congr)))
		(define tops '(Lsyl lwnTops (iand (Lsyl lps_paramsTy (Lsyl anl anl)) anr)))
		(define names-of "lps_names (lps_params D) sx_Nil = sx_Some L")
		(define (no-nil is name) `(sylc absurd (La1i ,(head-ne name 'ldNil)) ,(tr (sym (down is)) (fst 'anr))))
		# the names of the parameters IS, a pair, begin with W behind which R has K; NEXT has the 1st of the pair and R
		(define (by-first is name next) (open tops (list '() (no-nil is 'ldPair)) (list '(w1 r1 k1) (next (tr (sym (down is)) (fst (fst 'anr)))))))
		(theorem F lwqStepPair ((D L class)) (str #"(sx_isLDatum D /\ (sx_head D = sym_ldPair /\ lwqTail D)) /\ " names-of " -> lwqSome D L")
			(let* ((whole `(Lmpd ,(fst (snd 'anl)) ,(fst (snd '(Lsyl lwnWholeAll (Lsyl anl anl))))))
					(is (tr `(Lsyl lps_paramsEq ,(fst whole)) `(Lsyl lwqParamsPair ,(snd whole)))))
				(by-first is 'ldPair
					(λ (both)
						`(Lsyl lwqSomeMore (iand
							(iand
								(iand ,(tr (down (fst whole)) `(sylc sx_ldPair_eq (Lsyl sx_ldPair_inj1 ,both) ,refl)) ,(snd (fst 'anr)))
								(iand ,(fst (fst (snd 'anr))) (iand ,(down (snd (snd whole))) (iand ,(snd (snd (fst (snd 'anr)))) ,(snd (snd (snd 'anr)))))))
							(Lsyl lwqEachOf (iand
								(iand ,(down `(Lmpd ,(fst (snd 'anl)) ,(snd (snd 'anl)))) (La1i xSetS))
								,(tr `(Lsyl lwqNamesC (Lsyl sx_ldPair_inj2 ,both)) (fst (snd (snd 'anr))))))))))))
		(theorem F lwqStepSym ((D L class)) (str #"(sx_isLDatum D /\ sx_head D = sym_ldSym) /\ " names-of " -> lwqSome D L")
			(let* ((whole `(Lmpd ,(snd 'anl) ,(snd (snd '(Lsyl lwnWholeAll (Lsyl anl anl))))))
					(is (tr `(Lsyl lps_paramsEq ,(fst whole)) `(Lsyl lwqParamsSym ,(snd whole)))))
				(by-first is 'ldPair
					(λ (both)
						`(Lsyl lwqSomeRest (iand
							(iand ,(tr (down (fst whole)) `(Lsyl sx_ldPair_inj1 ,both))
								,(tr (snd (fst 'anr)) (mp* 'sx_Cons_eq refl
									(sym `(Lsyl sx_Some_inj1 ,(tr (sym (mp* 'lwnNilE '(La1i (ax_mp sx_isList_Nil sx_indSet)) (sized '(La1i sx_isLDatum_ldNil))))
										(tr `(Lsyl lwqNamesC (Lsyl sx_ldPair_inj2 ,both)) (fst (snd (snd 'anr))))))))))
							,(fst (fst (snd 'anr)))))))))
		(theorem F lwqStepOther ((D L class)) (str #"(sx_isLDatum D /\ (~ sx_head D = sym_ldPair /\ ~ sx_head D = sym_ldSym)) /\ " names-of " -> lwqSome D L")
			(let ((is '(Lsyl lwqParamsOther anl)))
				(open tops
					(list '() `(Lsyl lwqSomeNone (iand ,(tr (sym (down is)) (fst 'anr)) ,(snd 'anr))))
					(list '(w1 r1 k1) `(sylc absurd ,(down (fst (snd 'anl))) ,(tr `(Lsyl sx_headEq ,(tr (sym (down is)) (fst (fst 'anr)))) '(La1i sx_headNode)))))))
		(theorem F lwqStep ((D L class)) (str #"(sx_isLDatum D /\ lwqTail D) /\ " names-of " -> lwqSome D L")
			(cases* '(La1i em)
				`(Lsyl lwqStepPair (iand (iand ,(fst (fst (up 1))) (iand anr ,(snd (fst (up 1))))) ,(snd (up 1))))
				(cases* '(La1i em)
					`(Lsyl lwqStepSym (iand (iand ,(fst (fst (up 2))) anr) ,(snd (up 2))))
					`(Lsyl lwqStepOther (iand (iand ,(fst (fst (up 2))) (iand ,(down 'anr) anr)) ,(snd (up 2)))))))
		(theorem F lwqStepAll ((D class) (bound l set)) #"sx_isLDatum D /\ lwqTail D -> lwqEach D" '(!! iald l (exp lwqStep)))
		(define (in-all set datum tail) `(sylc (!! sx_abI u v lwqEachC) (La1i ,set) (Lsyl (!! lwqStepAll l1) (iand ,datum ,tail))))
		(define (leaf name set datum) (in-all set datum `(La1i (sylc absurd (La1i ,(sx-sym-ne name 'ldPair)) ,(tr (sym '(La1i sx_headNode)) 'Lid)))))
		(define (flat name) `(ax_mp tru ,(leaf name (cat "sx_" name "_set") `(La1i ,(cat "sx_isLDatum_" name)))))
		(define (made name) (leaf name `(ax_mp ws_setSet ,(cat "sx_" name "_set")) (cat "sx_isLDatum_" name)))
		(theorem F lwqAll ((D class)) #"sx_isLDatum D -> lwqEach D"
			`(Lsyl (!! sx_abE u v lwqEachC)
				(!! sx_isLDatumInd a b ,(flat 'ldNil) ,(flat 'ldTrue) ,(flat 'ldFalse) ,(made 'ldInt) ,(made 'ldNeg) ,(made 'ldSym) ,(made 'ldBytes)
					(exp (exp ,(leaf 'ldTyped '(ax_mp ws_setSet (ax_mp ws_setSet sx_ldTyped_set)) (mp* 'sx_isLDatum_ldTyped (down 'anl) (down 'anr)))))
					(exp (exp (exp ,(in-all '(ax_mp ws_setSet (ax_mp ws_setSet sx_ldPair_set)) (mp* 'sx_isLDatum_ldPair (downs 2 'anl) (down 'anr))
						`(exp ,(down '(mpbird (Lsyl lwqEachC (La1i sx_arg2Node)) (Lsyl (!! sx_abE u v lwqEachC) (Lsyl sx_elOf anr))))))))))))
		(theorem F lwqParamsFrame ((D L class)) #"sx_isLDatum D /\ lps_names (lps_params D) sx_Nil = sx_Some L -> lwiFrame L"
			'(Lsyl lwnFrame (iand (iand (Lsyl lps_paramsTy anl) (La1i sx_isList_Nil)) anr)))
		(theorem F lwqParams ((D L class)) #"sx_isLDatum D /\ lps_names (lps_params D) sx_Nil = sx_Some L -> lwqSome D L"
			`(Lsyl lwqEachOf (iand (iand (Lsyl lwqAll anl) ,(is-set 'lwqParamsFrame)) anr)))

		# -- The same for classes that are sets
		(theorem F lwqKeptAt ((Q T X class) (hx #"xSet X")) #"lwqKept Q T /\ ~ X e. T -> lwxKeeps Q X"
			`(Lmpd anr (!! opsUse x1 (La1i hx) (mpbid (Lsyl lwqKeepC anr) (Lsyl lwqKeptOf ,(fst 'anl))))))
		(def F local lwqVarIs ((M Q Z X J class)) wff #"lwqGives Q X J -> lpg_var M (lpr_args Q Z) X mz J")
		(theorem F lwqVarIsC ((M Q Z X J R U Y K class)) #"Q = R /\ (Z = U /\ (X = Y /\ J = K)) -> (lwqVarIs M Q Z X J <-> lwqVarIs M R U Y K)" (proof (by congr)))
		(theorem F lwqVarAt ((M Q Z X J class) (hq #"xSet Q") (hz #"xSet Z") (hx #"xSet X") (hj #"xSet J")) #"lwqGives Q X J -> lpg_var M (lpr_args Q Z) X mz J"
			`(ax_mp tru (!! opsUse q1 (La1i hq) (!! opsUse z1 (La1i hz) (!! opsUse x1 (La1i hx) (!! opsUse j1 (La1i hj)
				(mpbid (Lsyl lwqVarIsC (iand ,(at 4 1) (iand ,(at 4 2) (iand ,(at 4 3) ,(at 4 4))))) (La1i lwqVarSet))))))))))
