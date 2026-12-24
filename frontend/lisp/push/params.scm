# What the names of a datum are as the parameters of a lambda: how many arguments they take, and where each has its value
(define-library (frontend lisp push params)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(frontend sx text terms)
		(only (frontend sx source tac) tset the)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp push intro) close-0 close-1)
		(only (frontend lisp push places) mp* names-sized)
		(prefix (only (frontend lisp push tables) F) frontend/lisp/push/tables:)
		(prefix (only (frontend lisp source one-program) F) frontend/lisp/source/one-program:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/params"))
		(import-unit F frontend/lisp/push/tables:F)
		(import-unit F frontend/lisp/source/one-program:F)
		(define (cat . xs) (string->symbol (foldr str "" xs)))
		(define z-nat '(La1i sx_isNat_Z))
		(define set-of-1 (the '(yb_set g x v) '(smSetSet xSetS (xSetP xSetS xSetS))))

		# -- How arguments are bound, and a list without its first N + 1
		(theorem F lwqEndStep ((g y i set)) #"mz = mz /\ y = lm_bind lm_qEnd lm_nil g g -> lnBind i y" (proof (by decide)))
		(theorem F lwqEndIn ((g set)) #"lm_binds lm_qEnd lm_nil g g" `(ax_mp mEqId ,(close-0 'lnBindAt 'lwqEndStep '(((0 . 0) 0 . 0) g . g))))
		(theorem F lwqArgStep ((q x v b g h c z y i set))
			#"((((mz = mz /\ c = lm_bind q b (yb_set g x v) h) /\ z = lm_bind q b (yb_set g x v) h) /\ y = lm_bind (lm_qArg x q) (lm_pair v b) g h) /\ c es. i) /\ z es. i -> lnBind i y"
			(proof (by decide)))
		(theorem F lwqArgIn ((q x v b g h set)) #"lm_binds q b (yb_set g x v) h -> lm_binds (lm_qArg x q) (lm_pair v b) g h"
			(close-1 'lnBindAt 'lwqArgStep '(((2 x . q) 2 v . b) g . h) refl 'Lid))
		(def F local lwqSplits ((A N T class) (dummy v b set)) wff #"E. v E. b (A = lm_pair v b /\ ll_drop b N T)")
		(theorem F lwqSplitsC ((A N T S class)) #"T = S -> (lwqSplits A N T <-> lwqSplits A N S)" (proof (by congr)))
		(theorem F lwqDropMore ((a n t set)) #"pNat n /\ ll_drop a (ms n) t -> lwqSplits a n t"
			`(!! opsUse m1 (La1i smMsSet)
				,(open `(Lsyl lwxDropOf (mpbird (Lsyl lptDropC (iand ,refl (iand anr ,refl))) ,(snd 'anl)))
					(list '() `(sylc absurd (Lsyl pPeano1 ,(fst (up 2))) ,(tr (sym (at 2 1)) (fst 'anr))))
					(list '(v1 c1 j1) (ex '(v1 c1)
						`(iand ,(fst (snd 'anr))
							(mpbid (Lsyl lptDropC (iand ,refl (iand (Lsyl lwxSameNum (iand (iand ,(fst (up 2)) ,(snd (fst 'anr))) ,(tr (sym (at 2 1)) (snd (snd 'anr))))) ,refl)))
								,(fst (fst 'anr)))))))))
		(theorem F lwqDropLess ((a v b n t set)) #"(a = lm_pair v b /\ pNat n) /\ ll_drop b n t -> ll_drop a (ms n) t"
			`(!! opsUse m1 (La1i smMsSet)
				(mpbid (Lsyl lptDropC (iand ,refl (iand anr ,refl)))
					(Lsyl lwxDropIn (iand (iand ,(fst (fst (up 1))) ,(tr 'anr `(Lsyl lwxNextNum ,(snd (fst (up 1)))))) ,(snd (up 1)))))))

		# -- The number of arguments that parameters take
		(def F local lwqBinds ((Q A G class) (dummy h set)) wff #"E. h lm_binds Q A G h")
		(def F local lwqTakes ((Q N A G class)) wff #"ll_drop A N lm_nil <-> lwqBinds Q A G")
		(theorem F lwqTakesC ((Q N A G B H class)) #"A = B /\ G = H -> (lwqTakes Q N A G <-> lwqTakes Q N B H)" (proof (by congr)))
		(theorem F lwqTakesAt ((Q N class) (a g x v set)) #"lpg_arity Q N -> lwqTakes Q N a (yb_set g x v)" (use-all '(a1 g1) `(a ,set-of-1) 'lwqTakesC))
		(theorem F lwqEndAt ((a g h set)) #"a = lm_nil /\ h = g -> lm_binds lm_qEnd a g h"
			`(mpbird (Lsyl lpiBindsC (iand ,refl (iand anl (iand ,refl anr)))) (La1i lwqEndIn)))
		(theorem F lwqTakesNone ((a g set)) #"lwqTakes lm_qEnd mz a g"
			`(ibii
				(!! xPut h1 xSetS (Lsyl lwqEndAt (iand ,(sym `(Lsyl (lwxDropZeroAt ,(tset '(0 . 0))) anl)) anr)))
				(!! eex h1 (mpbird (Lsyl lptDropC (iand ,refl (iand ,refl ,(sym '(Lsyl anl lwxEndOf))))) (La1i lqaFirst)))))
		(theorem F lwqArityEnd () #"lpg_arity lm_qEnd mz" (with-dummies (h1) '(!! ax_gen a (!! ax_gen g lwqTakesNone))))
		(theorem F lwqTakesMore ((q n x a g set)) #"(pNat n /\ lpg_arity q n) -> lwqTakes (lm_qArg x q) (ms n) a g"
			(let ((nil (λ (p) `(!! opsUse t1 (La1i ,(tset '(0 . 0))) ,p))) (with (λ (n p) `(mpbird (Lsyl lptDropC (iand ,refl (iand ,refl ,n))) ,p))))
				`(ibid
					(exp ,(open (nil `(mpbid (Lsyl lwqSplitsC ,(at 1 1)) (Lsyl lwqDropMore (iand ,(fst (fst (up 1))) ,(with 'anr (snd (up 1)))))))
						(list '(v1 b1) (open `(mpbid (Lsyl lwqTakesAt ,(snd (down 'anl))) ,(snd 'anr))
							(list '(h1) (ex '(h1)
								`(mpbird (Lsyl lpiBindsC (iand ,refl (iand ,(fst (at 2 1)) (iand ,refl ,refl)))) (Lsyl lwqArgIn anr))))))))
					(Lcom12 ,(el-ex '(h1) (leaf (open '(Lsyl lwxFirstOf anr)
						(list '(v1 b1) (nil (with (sym 'anr)
							`(Lsyl lwqDropLess (iand (iand ,(fst (at 2 1)) ,(fst (up 3)))
								,(with 'anr `(mpbird (Lsyl lwqTakesAt ,(snd (up 3))) ,(ex '(h1) (snd (at 2 1)))))))))))))))))
		(theorem F lwqArityArg ((q n x set)) #"pNat n /\ lpg_arity q n -> lpg_arity (lm_qArg x q) (ms n)"
			(with-dummies (h1) '(!! iald a (!! iald g lwqTakesMore))))
		(theorem F lwqArityC ((Q N R M class)) #"Q = R /\ N = M -> (lpg_arity Q N <-> lpg_arity R M)" (proof (by congr)))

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
		(def F local lwqFit ((D L Q T class)) wff
			#"(lt_params (lpd_datum D) Q T /\ lpg_arity Q (natv (list_len L))) /\ ((lwqOnly L T /\ lwqPlaces Q L) /\ (lwqKept Q T /\ ~ mz e. T))")

		(theorem F lwqFreeC ((A B class)) #"A = B -> (lt_free A <-> lt_free B)" (proof (by congr)))
		(define step '(:steps (by decide lt_free (same lwqFreeC))))
		(theorem F lwqNoneStep ((y i set)) #"mz = mz /\ y = pr lm_nil (pr lm_qEnd mz) -> loParams i y" step)
		(theorem F lwqParamsNone () #"lt_params lm_nil lm_qEnd mz" `(ax_mp mEqId ,(close-0 'loParamsAt 'lwqNoneStep '((0 . 0) (0 . 0) . 0))))
		(theorem F lwqMoreStep ((x d q t s c z y i set))
			#"((((((lt_free x /\ ~ x ec. t) /\ s = lt_add t x) /\ c = pr d (pr q t)) /\ z = pr d (pr q t)) /\ y = pr (lm_pair x d) (pr (lm_qArg x q) s)) /\ c es. i) /\ z es. i -> loParams i y"
			step)
		(define add-set '(lnAddSet xSetS xSetS))
		(theorem F lwqParamsSet ((x d q t s set)) #"((lt_free x /\ ~ x ec. t) /\ s = lt_add t x) /\ lt_params d q t -> lt_params (lm_pair x d) (lm_qArg x q) s"
			(close-1 'loParamsAt 'lwqMoreStep '((2 x . d) (2 x . q) . s) 'anl 'anr))
		(theorem F lwqParamsC ((D Q T A B C class)) #"D = A /\ (Q = B /\ T = C) -> (lt_params D Q T <-> lt_params A B C)" (proof (by congr)))
		(theorem F lwqParamsMore ((x d q t set)) #"(lt_free x /\ ~ x e. t) /\ lt_params d q t -> lt_params (lm_pair x d) (lm_qArg x q) (lt_add t x)"
			`(!! opsUse s1 (La1i ,add-set) (mpbid (Lsyl lwqParamsC (iand ,refl (iand ,refl anr)))
				(Lsyl lwqParamsSet (iand (iand (iand ,(fst (fst 'anl)) (mtbid (La1i (ibii sx_elAt sx_elOf)) ,(snd (fst 'anl)))) anr) ,(snd 'anl))))))

		# -- No names
		(theorem F lwqKeptOf ((Q T class) (x set)) #"lwqKept Q T -> ~ x e. T -> lwxKeeps Q x" (use-all '(x1) '(x) 'lwqKeepC))
		(theorem F lwqFitC ((D L Q T C K class)) #"D = C /\ L = K -> (lwqFit D L Q T <-> lwqFit C K Q T)" (proof (by congr)))
		(theorem F lwqLenZero () #"natv (list_len sx_Nil) = mz" `(mEqTr (ax_mp (ax_mp (ax_mp sx_isList_Nil ,names-sized) lwiLenNil) natvEq) natv_Z))
		(theorem F lwqOnlyNone ((W class)) #"lwqOnlyAt sx_Nil mz W" `(ibid (La1i (La1i lnNot0)) (exp (Lsyl lwiIndexNil (iand anl ,z-nat)))))
		(theorem F lwqPlaceNone ((Q W J class)) #"lwqPlace Q sx_Nil W J" `(sylc absurd (La1i lwiNoSome) ,(tr (sym `(Lsyl lwiIndexNil (iand anl ,z-nat))) 'anr)))
		(theorem F lwqFitNone ((bound w j x set)) #"lwqFit sx_ldNil sx_Nil lm_qEnd mz"
			`(iani
				(ax_mp tru (iand
					(mpbird (Lsyl lwqParamsC (iand (La1i lpd_datumNil) (iand ,refl ,refl))) (La1i lwqParamsNone))
					(mpbird (Lsyl lwqArityC (iand ,refl (La1i lwqLenZero))) (La1i lwqArityEnd))))
				(iani (iani (!! ax_gen w lwqOnlyNone) (!! ax_gen w (!! ax_gen j lwqPlaceNone))) (iani (!! ax_gen x (La1i lwxKeepsEnd)) lnNot0))))

		# -- 1 name more
		(theorem F lwqNatC ((A B class)) #"A = B -> (pNat A <-> pNat B)" (proof (by congr)))
		(define frames-sized '(ax_mp (ax_mp sxt_NatSized sxt_ListSized) sxt_OptionSized))
		(theorem F lwqLenNat ((L class)) #"lwiFrame L -> sx_isNat (list_len L)" (mp* 'list_lenTy 'Lid `(La1i ,frames-sized)))
		(theorem F lwqLenMore ((X L class)) #"lwiCons X L -> natv (list_len (sx_Cons X L)) = ms (natv (list_len L))"
			(tr `(Lsyl natvEq ,(mp* 'lwiLenCons '(Lsyl lwiElSet anl) (is-set 'anr) `(Lsyl ,names-sized lwiFrameCons))) '(Lsyl sxa_incV (Lsyl lwqLenNat anr))))
		(def F local lwqNew ((W R K X Q T class)) wff
			#"((((lwiWord W /\ lwnFree W) /\ (sx_isLDatum R /\ lwiFrame K)) /\ lwnOut W K) /\ X = lp_sym (lpd_chars W)) /\ lwqFit R K Q T")
		(theorem F lwqNewOut ((W R K class) (x q t set)) #"lwqNew W R K x q t -> ~ x e. t"
			`(mtbird (Lsyl lnInC (iand ,(snd 'anl) ,refl))
				(mpbid (Lsyl lwqOnlyOf (iand ,(fst (fst (snd 'anr))) ,(fst (fst (fst (fst 'anl)))))) ,(snd (fst 'anl)))))
		(define word (fst (fst (fst (fst 'anl)))))
		(define rest (snd (fst (fst 'anl))))
		(define new-cons `(Lsyl lwnSomeCons (iand ,word ,(snd rest))))
		(theorem F lwqNewParams ((W R K class) (x q t set)) #"lwqNew W R K x q t -> lt_params (lpd_datum (sx_ldPair (sx_ldSym W) R)) (lm_qArg x q) (lt_add t x)"
			`(!! opsUse d1 (La1i sxd_trSet) (mpbird
				(Lsyl lwqParamsC (iand
					,(tr (down (mp* 'lpd_datumPair `(Lsyl sx_isLDatum_ldSym ,word) (fst rest)))
						`(sylc xPairEq ,refl (sylc xPairEq ,(tr (down `(Lsyl lpd_datumSym ,word)) (sym (down (snd 'anl)))) ,(sym 'anr))))
					(iand ,refl ,refl)))
				(Lsyl lwqParamsMore (iand
					(iand
						(mpbird (Lsyl lwqFreeC ,(down (snd 'anl))) (iand (La1i (lwkIsSymbol sxd_spSet)) (Lsyl lwkFree ,(down (fst (fst (fst 'anl)))))))
						(Lsyl lwqNewOut anl))
					(mpbird (Lsyl lwqParamsC (iand anr (iand ,refl ,refl))) ,(down (fst (fst 'anr)))))))))
		(theorem F lwqNewArity ((W R K class) (x q t set)) #"lwqNew W R K x q t -> lpg_arity (lm_qArg x q) (natv (list_len (sx_Cons (sx_Some W) K)))"
			`(!! opsUse n1 (La1i sxd_natvSet) (mpbird
				(Lsyl lwqArityC (iand ,refl ,(tr (down `(Lsyl lwqLenMore ,new-cons)) `(Lsyl Tsuceq ,(sym 'anr)))))
				(Lsyl lwqArityArg (iand
					(mpbird (Lsyl lwqNatC anr) ,(down `(Lsyl natvNat (Lsyl lwqLenNat ,(snd rest)))))
					(mpbird (Lsyl lwqArityC (iand ,refl anr)) ,(down (snd (fst 'anr)))))))))
		(theorem F lwqNameIs ((W V class) (x set)) #"(lwiWord W /\ lwiWord V) /\ x = lp_sym (lpd_chars W) -> (sx_Some W = sx_Some V <-> lp_sym (lpd_chars V) = x)"
			`(ibid
				(exp ,(tr (sym '(Lsyl lwkNameC (Lsyl lwiCharsC (Lsyl sx_Some_inj1 anr)))) (sym (down 'anr))))
				(exp (Lsyl sx_Some_eq (Lsyl lwiName (iand ,(fst 'anl) ,(tr (sym (down 'anr)) (sym 'anr))))))))
		(define name-set `(xSetP ,(tset 10) sxd_spSet))
		(theorem F lwqNewOnly ((W R K class) (x q t set) (bound w set)) #"lwqNew W R K x q t -> lwqOnly (sx_Cons (sx_Some W) K) (lt_add t x)"
			`(!! iald w (exp (bitr4d
				(bitrd (Lsyl lwnOutCons (iand anr ,(down new-cons)))
					(aneqd (noteqd (Lsyl lwqNameIs (iand (iand ,(down word) anr) ,(down (snd 'anl))))) (Lsyl lwqOnlyOf (iand ,(down (fst (fst (snd 'anr)))) anr))))
				(La1i (bitr (noteqi (lnAddAt ,name-set)) (bitr notor ancomb)))))))
		(theorem F lwqSucc ((N class)) #"pNat N -> ms N = pAdd u1 N" (proof (by lia)))
		(theorem F lwqReadOn ((X J K class) (q x set) (hx #"xSet X") (hj #"xSet J")) #"(pNat J /\ K = ms J) /\ lwqGives q X J -> lwqGives (lm_qArg x q) X K"
			`(!! opsUse y1 (La1i hx) (!! opsUse j1 (La1i hj)
				(mpbid (Lsyl lwqGivesC (iand ,refl (iand ,(at 2 1) ,(tr `(Lsyl Tsuceq ,(at 2 2)) (sym (snd (fst (up 2))))))))
					(Lsyl (!! lwqReadNext a1 g1 h1) (iand
						(mpbird (Lsyl lwqNatC ,(at 2 2)) ,(fst (fst (up 2))))
						(mpbird (Lsyl lwqGivesC (iand ,refl (iand ,(at 2 1) ,(at 2 2)))) ,(snd (up 2)))))))))
		(theorem F lwqNewPlace ((W R K V J class) (x q t set))
			#"lwqNew W R K x q t /\ (lwiWord V /\ lps_index V (sx_Cons (sx_Some W) K) sx_Z = sx_Some J) -> lwqGives (lm_qArg x q) (lp_sym (lpd_chars V)) (natv J)"
			(let* ((typed (downs 2 new-cons)) (v (down (fst 'anr))) (is (down (snd 'anr))) (known (λ (p) (downs 2 p))) (keep `(Lmpd (Lsyl lwqNewOut ,(up 2)) (Lsyl lwqKeptOf ,(known (fst (snd (snd 'anr))))))))
				(cases* '(La1i em)
					`(mpbird (Lsyl lwqGivesC (iand ,refl (iand
							(mpbid (Lsyl lwqNameIs (iand (iand ,(known word) ,v) ,(known (snd 'anl)))) anr)
							,(tr `(Lsyl natvEq (Lsyl sx_Some_inj1 ,(tr (sym is) `(Lsyl lwiIndexHit (iand (iand (iand ,v ,typed) ,z-nat) anr))))) '(La1i natv_Z)))))
						(Lsyl (!! lwqReadFirst a1 g1 h1) ,keep))
					(open `(Lsyl lwiIndexTail (iand (iand ,v ,typed) anr))
						(list '() `(sylc absurd (La1i lwiNoSome) ,(tr (sym (snd 'anr)) (down is))))
						(list '(a1 b1)
							(let ((a-nat (fst (fst 'anr))) (both (fst (snd 'anr))))
								`(Lsyl (lwqReadOn ,name-set sxd_natvSet) (iand
									(iand (Lsyl natvNat ,a-nat)
										,(tr (sym `(Lsyl natvEq (Lsyl sx_Some_inj1 ,(tr (sym (snd both)) (down is))))) (tr (snd (snd 'anr)) (sym `(Lsyl lwqSucc (Lsyl natvNat ,a-nat))))))
									(Lsyl lwqPlaceOf (iand (iand ,(down (known (snd (fst (snd 'anr))))) ,a-nat) (iand ,(down v) ,(fst both))))))))))))
		(theorem F lwqNewPlaces ((W R K class) (x q t set) (bound w j set)) #"lwqNew W R K x q t -> lwqPlaces (lm_qArg x q) (sx_Cons (sx_Some W) K)"
			'(!! iald w (!! iald j (exp lwqNewPlace))))
		(theorem F lwqNewKept ((W R K class) (x q t set) (bound y set)) #"lwqNew W R K x q t -> lwqKept (lm_qArg x q) (lt_add t x)"
			(let ((out '(Lsyl (bi1i notor) (mtbid (La1i (lnAddAt xSetS)) anr))))
				`(!! iald y (exp (Lsyl (lwxKeepsArg xSetS) (iand ,(snd out) (Lmpd ,(fst out) (Lsyl lwqKeptOf ,(down (fst (snd (snd 'anr))))))))))))
		(theorem F lwqNewZero ((W R K class) (x q t set)) #"lwqNew W R K x q t -> ~ mz e. lt_add t x"
			`(mtbird (La1i (lnAddAt ,(tset 0))) (sylc obq_norI ,(snd (snd (snd 'anr)))
				(Lsyl inot (exp (sylc absurd (La1i (xPairNe ,(tset 10))) ,(tr (sym (down (snd 'anl))) (sym 'anr))))))))
		(theorem F lwqFitMore ((W R K class) (x q t set))
			#"lwqNew W R K x q t -> lwqFit (sx_ldPair (sx_ldSym W) R) (sx_Cons (sx_Some W) K) (lm_qArg x q) (lt_add t x)"
			'(iand (iand lwqNewParams lwqNewArity) (iand (iand (!! lwqNewOnly w1) (!! lwqNewPlaces w1 j1)) (iand (!! lwqNewKept y1) lwqNewZero))))

		# -- Each list of names is the parameters of a lambda
		(def F local lwqSome ((D L class) (dummy q t set)) wff #"E. q E. t lwqFit D L q t")
		(theorem F lwqSomeC ((D L C K class)) #"D = C /\ L = K -> (lwqSome D L <-> lwqSome C K)" (proof (by congr)))
		(theorem F lwqFitQC ((D L Q T R S class)) #"Q = R /\ T = S -> (lwqFit D L Q T <-> lwqFit D L R S)" (proof (by congr)))
		(theorem F lwqSomeIn ((D L Q T class) (hq #"xSet Q") (ht #"xSet T")) #"lwqFit D L Q T -> lwqSome D L"
			`(!! xPut q1 hq (!! xPut t1 ht (mpbird (Lsyl lwqFitQC (iand ,(at 2 1) ,(at 2 2))) ,(up 2)))))
		(theorem F lwqSomeNone ((D L class)) #"D = sx_ldNil /\ L = sx_Nil -> lwqSome D L"
			`(mpbird (Lsyl lwqSomeC Lid) (La1i (ax_mp (!! lwqFitNone w1 j1 x1) (lwqSomeIn ,(tset '(0 . 0)) ,(tset 0))))))
		(theorem F lwqSomeMore ((D L W R K class)) #"lwnSplit D L W R K /\ lwqSome R K -> lwqSome D L"
			`(mpbird (Lsyl lwqSomeC ,(fst 'anl)) ,(open 'anr
				(list '(q1 t1) `(!! opsUse x1 (La1i (xSetP ,(tset 10) sxd_spSet))
					(Lsyl (lwqSomeIn ,(tset '(2 x1 . q1)) ,add-set) (Lsyl lwqFitMore
						(iand (iand (iand ,(fst (snd (fst (up 2)))) ,(snd (snd (snd (fst (up 2)))))) anr) ,(at 2 1)))))))))
		(def F local lwqEach ((D class) (dummy l set)) wff #"A. l (lps_names D sx_Nil = sx_Some l -> lwqSome D l)")
		(def F local lwqEachAt ((D L class)) wff #"lps_names D sx_Nil = sx_Some L -> lwqSome D L")
		(theorem F lwqEachC ((D C class)) #"D = C -> (lwqEach D <-> lwqEach C)" (proof (by congr)))
		(theorem F lwqEachAtC ((D L K class)) #"L = K -> (lwqEachAt D L <-> lwqEachAt D K)" (proof (by congr)))
		(theorem F lwqEachSet ((D class) (l set)) #"lwqEach D -> lwqEachAt D l" (use-all '(l1) '(l) 'lwqEachAtC))
		(theorem F lwqEachOf ((D L class)) #"(lwqEach D /\ ws_isSet L) /\ lps_names D sx_Nil = sx_Some L -> lwqSome D L"
			`(Lmpd anr (!! opsUse l1 ,(snd 'anl) (mpbid (Lsyl lwqEachAtC anr) (Lsyl lwqEachSet ,(fst (fst 'anl)))))))
		(def F local lwqTail ((D class)) wff #"sx_head D = sym_ldPair -> lwqEach (sx_arg2 D)")
		(theorem F lwqTailOf ((D C R class)) #"lwqTail D /\ D = sx_ldPair C R -> lwqEach R"
			`(mpbid (Lsyl lwqEachC ,(tr '(Lsyl sxx_arg2Eq anr) '(La1i sx_arg2Node))) (Lmpd ,(tr '(Lsyl sx_headEq anr) '(La1i sx_headNode)) anl)))
		(theorem F lwqStep ((D L class)) #"(sx_isLDatum D /\ lwqTail D) /\ lps_names D sx_Nil = sx_Some L -> lwqSome D L"
			(open '(Lsyl lwnTops (anim1 anl))
				(list '() '(Lsyl lwqSomeNone anr))
				(list '(w1 r1 k1) `(Lsyl lwqSomeMore (iand anr (Lsyl lwqEachOf (iand
					(iand (Lsyl lwqTailOf (iand ,(snd (down 'anl)) ,(fst (fst 'anr)))) (La1i xSetS))
					,(fst (snd (snd 'anr))))))))))
		(theorem F lwqStepAll ((D class) (bound l set)) #"sx_isLDatum D /\ lwqTail D -> lwqEach D" '(!! iald l (exp lwqStep)))
		(define (in-all set datum tail) `(sylc (!! sx_abI u v lwqEachC) (La1i ,set) (Lsyl (!! lwqStepAll l1) (iand ,datum ,tail))))
		(define (leaf name set datum) (in-all set datum `(La1i (sylc absurd (La1i ,(sx-sym-ne name 'ldPair)) ,(tr (sym '(La1i sx_headNode)) 'Lid)))))
		(define (flat name) `(ax_mp tru ,(leaf name (cat "sx_" name "_set") `(La1i ,(cat "sx_isLDatum_" name)))))
		(define (made name) (leaf name `(ax_mp ws_setSet ,(cat "sx_" name "_set")) (cat "sx_isLDatum_" name)))
		(theorem F lwqAll ((D class)) #"sx_isLDatum D -> lwqEach D"
			`(Lsyl (!! sx_abE u v lwqEachC)
				(!! sx_isLDatumInd a b ,(flat 'ldNil) ,(flat 'ldTrue) ,(flat 'ldFalse) ,(made 'ldInt) ,(made 'ldNeg) ,(made 'ldSym) ,(made 'ldStr)
					(exp (exp (exp ,(in-all '(ax_mp ws_setSet (ax_mp ws_setSet sx_ldPair_set)) (mp* 'sx_isLDatum_ldPair (downs 2 'anl) (down 'anr))
						`(exp ,(down '(mpbird (Lsyl lwqEachC (La1i sx_arg2Node)) (Lsyl (!! sx_abE u v lwqEachC) (Lsyl sx_elOf anr))))))))))))
		(theorem F lwqParams ((D L class)) #"sx_isLDatum D /\ lps_names D sx_Nil = sx_Some L -> lwqSome D L"
			`(Lsyl lwqEachOf (iand (iand (Lsyl lwqAll anl) ,(is-set '(Lsyl lwnFrame (iand (iand anl (La1i sx_isList_Nil)) anr)))) anr)))

		# -- The same for classes that are sets
		(theorem F lwqKeptAt ((Q T X class) (hx #"xSet X")) #"lwqKept Q T /\ ~ X e. T -> lwxKeeps Q X"
			`(Lmpd anr (!! opsUse x1 (La1i hx) (mpbid (Lsyl lwqKeepC anr) (Lsyl lwqKeptOf ,(fst 'anl))))))
		(def F local lwqVarIs ((M Q Z X J class)) wff #"lwqGives Q X J -> lpg_var M (lpr_args Q Z) X mz J")
		(theorem F lwqVarIsC ((M Q Z X J R U Y K class)) #"Q = R /\ (Z = U /\ (X = Y /\ J = K)) -> (lwqVarIs M Q Z X J <-> lwqVarIs M R U Y K)" (proof (by congr)))
		(theorem F lwqVarAt ((M Q Z X J class) (hq #"xSet Q") (hz #"xSet Z") (hx #"xSet X") (hj #"xSet J")) #"lwqGives Q X J -> lpg_var M (lpr_args Q Z) X mz J"
			`(ax_mp tru (!! opsUse q1 (La1i hq) (!! opsUse z1 (La1i hz) (!! opsUse x1 (La1i hx) (!! opsUse j1 (La1i hj)
				(mpbid (Lsyl lwqVarIsC (iand ,(at 4 1) (iand ,(at 4 2) (iand ,(at 4 3) ,(at 4 4))))) (La1i lwqVarSet))))))))
		(def F local lwqStarts ((Q X class)) wff #"lwxKeeps Q X -> lwqGives (lm_qArg X Q) X mz")
		(theorem F lwqStartsC ((Q X P Y class)) #"Q = P /\ X = Y -> (lwqStarts Q X <-> lwqStarts P Y)" (proof (by congr)))
		(theorem F lwqStartsAt ((Q X class) (hq #"xSet Q") (hx #"xSet X")) #"lwxKeeps Q X -> lwqGives (lm_qArg X Q) X mz"
			`(ax_mp tru (!! opsUse q1 (La1i hq) (!! opsUse x1 (La1i hx)
				(mpbid (Lsyl lwqStartsC (iand ,(at 2 1) ,(at 2 2))) (La1i (!! lwqReadFirst a1 g1 h1)))))))
	))
