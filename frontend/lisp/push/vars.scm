# Which variable of the dialect a name of the machine is: `lpg_var` in a frame of arguments, in a group and behind a frame
(define-library (frontend lisp push vars)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset the)
		(only (frontend lisp source once) grows)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp push intro) close-1)
		(prefix (only (frontend lisp push args) F) frontend/lisp/push/args:)
		(prefix (only (frontend lisp push recs) F) frontend/lisp/push/recs:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/vars"))
		(import-unit F frontend/lisp/push/args:F)
		(import-unit F frontend/lisp/push/recs:F)

		# -- What the environment of a scope is made of
		(def F local lwxStep ((M S class) (i z g h set) (dummy u set)) wff #"(A. u (u es. i -> u ec. sxuOf (lpr_rule M)) /\ lprStep M i z) /\ z = lpr_isG S g h")
		(theorem F lwxInv ((M S class) (g h set) (Q wff) (bound i z set) (k #"lwxStep M S i z g h -> Q")) #"lpr_env M S g h -> Q"
			'(!! sxuInv z i u1 lprMono (Lsyl k (anim1 (anim2 (bi1i lprAt))))))
		(def F local lwxArgs ((M Q Z G H class) (dummy a c u k set)) wff
			#"E. a E. c E. u E. k (G = lm_pair (ll_args a) u /\ ((lpr_value M a c /\ lpr_env M Z u k) /\ lm_binds Q c k H))")
		(theorem F lwxArgsStep ((M class) (i z g h q r set)) #"lwxStep M (lpr_args q r) i z g h -> lwxArgs M q r g h"
			(proof (by decide lpr_plain lpr_only lm_binds (same lpiBindsC))))
		(theorem F lwxArgsOf ((M class) (g h q r set)) #"lpr_env M (lpr_args q r) g h -> lwxArgs M q r g h" '(!! lwxInv i z lwxArgsStep))
		(def F local lwxGroup ((M R T Z G H class) (dummy u k set)) wff #"E. u E. k ((G = lm_pair (ll_group R) u /\ H = lm_recEnv T k) /\ lpr_env M Z u k)")
		(theorem F lwxGroupStep ((M class) (i z g h r t o set)) #"lwxStep M (lpr_group r t o) i z g h -> lwxGroup M r t o g h"
			(proof (by decide lpr_plain lpr_only lm_binds)))
		(theorem F lwxGroupOf ((M class) (g h r t o set)) #"lpr_env M (lpr_group r t o) g h -> lwxGroup M r t o g h" '(!! lwxInv i z lwxGroupStep))

		# -- A list without its first N
		(theorem F lwxAddSet ((A B class) (ha #"xSet A") (hb #"xSet B")) #"xSet (pAdd A B)" 'lqaAddSet)
		(theorem F lwxDropMore ((r s y set) (bound z set)) #"A. z (z es. r -> z ec. s) /\ lqaStep r y -> lqaStep s y" (proof (by decide (sets lwxAddSet))))
		(theorem F lwxDropMono () #"sx_mono ll_dropRule" (grows 'lqaStepAt 'lwxDropMore))
		(def F local lwxNat ((T class) (dummy a n t set)) wff #"A. a A. n A. t (T = pr a (pr n t) -> pNat n)")
		(def F local lwxNatAt ((T A N S class)) wff #"T = pr A (pr N S) -> pNat N")
		(theorem F lwxNatAtC ((T A N S B M U class)) #"A = B /\ (N = M /\ S = U) -> (lwxNatAt T A N S <-> lwxNatAt T B M U)" (proof (by congr)))
		(theorem F lwxNatC ((T S class)) #"T = S -> (lwxNat T <-> lwxNat S)" (proof (by congr)))
		(def F local lwxNats ((dummy t set)) class #"{t | lwxNat t}")
		(theorem F lwxNatOf ((T class)) #"T e. lwxNats -> lwxNat T" '(!! sx_abE t v lwxNatC))
		(theorem F lwxNatIn ((y set)) #"lwxNat y -> y ec. lwxNats" '(bi2i (ax_mp mEqId (!! indBeta t lwxNatC))))
		(theorem F lwxNatSet ((T class) (a n t set)) #"lwxNat T -> lwxNatAt T a n t" (use-all '(a1 n1 t1) '(a n t) 'lwxNatAtC))
		(theorem F lwxNatOne ((a n t set)) #"pr a (pr n t) e. lwxNats -> pNat n" `(Lmpd ,refl (Lsyl lwxNatSet lwxNatOf)))
		(theorem F lwxNatStep ((i y a n t set) (bound z set)) #"(A. z (z es. i -> z ec. lwxNats) /\ lqaStep i y) /\ y = pr a (pr n t) -> pNat n"
			(proof (by decide (through lwxNatOne) (sets lwxAddSet))))
		(theorem F lwxNatAll ((X class)) #"sx_ind ll_dropRule X -> X e. lwxNats"
			`(!! sx_indInd2 i y z (exp (Lsyl lwxNatIn (!! iald a (!! iald n (!! iald t (exp
				(Lsyl (!! lwxNatStep z) (iand (iand ,(fst 'anl) (Lsyl (bi1i lqaStepAt) ,(snd 'anl))) anr))))))))))
		(theorem F lwxDropNat ((a n t set)) #"ll_drop a n t -> pNat n" '(Lsyl lwxNatOne lwxNatAll))
		(theorem F lwxDropUnder ((a n t set)) #"pr a (pr n t) e. sxuOf ll_dropRule -> pNat n" '(Lsyl lwxDropNat sxuOfAt))
		(def F local lwxDrops ((A N T class) (dummy v c j set)) wff
			#"(N = mz /\ T = A) \/ E. v E. c E. j ((ll_drop c j T /\ pNat j) /\ (A = lm_pair v c /\ N = pAdd j u1))")
		(theorem F lwxDropsStep ((i y a n t set) (bound z set))
			#"((A. z (z es. i -> z ec. sxuOf ll_dropRule) /\ lqaStep i y) /\ y = pr a (pr n t)) -> lwxDrops a n t"
			(proof (by decide (through lwxDropUnder) (sets lwxAddSet))))
		(theorem F lwxDropOf ((a n t set)) #"ll_drop a n t -> lwxDrops a n t"
			'(!! sxuInv y i z1 lwxDropMono (Lsyl (!! lwxDropsStep z1) (anim1 (anim2 (bi1i lqaStepAt))))))
		(theorem F lwxDropStep ((c v a n j t x z y i set))
			#"(((((c = lm_pair v a /\ n = pAdd j u1) /\ x = pr a (pr j t)) /\ z = pr a (pr j t)) /\ y = pr c (pr n t)) /\ x es. i) /\ z es. i -> lqaStep i y"
			'(:steps (by decide)))
		(theorem F lwxDropIn ((c v a n j t set)) #"(c = lm_pair v a /\ n = pAdd j u1) /\ ll_drop a j t -> ll_drop c n t"
			(close-1 'lqaStepAt 'lwxDropStep '(c n . t) 'anl 'anr))
		(theorem F lwxNoNum ((J class)) #"pNat J -> ~ mz = pAdd J u1" (proof (by lia)))
		(theorem F lwxSameNum ((I J class)) #"(pNat I /\ pNat J) /\ ms I = pAdd J u1 -> J = I" (proof (by lia :cert ((0 -1)))))
		(theorem F lwxNextNum ((I class)) #"pNat I -> ms I = pAdd I u1" (proof (by lia)))
		(theorem F lwxDropZero ((a t set)) #"ll_drop a mz t -> t = a"
			`(!! opsUse n (La1i ,(tset 0))
				,(open `(Lsyl lwxDropOf (mpbird (Lsyl lptDropC (iand ,refl (iand anr ,refl))) anl))
					(list '() (snd 'anr))
					(list '(v1 c1 j1) `(sylc absurd (Lsyl lwxNoNum ,(snd (fst 'anr))) ,(tr (sym (at 2 1)) (snd (snd 'anr))))))))
		(theorem F lwxDropZeroAt ((a set) (T class) (h #"xSet T")) #"ll_drop a mz T -> T = a"
			`(!! opsUse t1 (La1i h)
				,(tr (sym 'anr) `(Lsyl lwxDropZero (mpbird (Lsyl lptDropC (iand ,refl (iand ,refl anr))) anl)))))
		(theorem F lwxZeroArgs ((a o u set)) #"ll_drop a mz (lm_pair (ll_args o) u) -> lm_pair (ll_args o) u = a" `(lwxDropZeroAt ,(tset '(2 (0 . o) . u))))
		(theorem F lwxZeroGroup ((a o u set)) #"ll_drop a mz (lm_pair (ll_group o) u) -> lm_pair (ll_group o) u = a" `(lwxDropZeroAt ,(tset '(2 (1 . o) . u))))
		(theorem F lwxHere ((g set) (T class)) #"g = T -> g = T /\ ll_drop g mz T"
			`(iand Lid (mpbid (Lsyl lptDropC (iand ,refl (iand ,refl Lid))) (La1i lqaFirst))))
		(def F local lwxBehind ((G F U N I class)) wff #"(G = lm_pair F U /\ N = ms I) /\ pNat I")
		(theorem F lwxDropPast ((g f u n i t set)) #"lwxBehind g f u n i /\ ll_drop g n t -> ll_drop u i t"
			(open '(Lsyl lwxDropOf anr)
				(list '() `(sylc absurd (Lsyl pPeano1 ,(snd (fst 'anl))) ,(tr (sym (snd (fst (fst 'anl)))) (fst 'anr))))
				(list '(v1 c1 j1)
					(let ((is `(xInjD ,(tset 2) (xSetP xSetS xSetS) ,(tset 2) (xSetP xSetS xSetS) ,(tr (sym (fst (snd 'anr))) (fst (fst (fst 'anl)))))))
						`(mpbid (Lsyl lptDropC (iand ,(snd `(xInjD xSetS xSetS xSetS xSetS ,(snd is)))
								(iand (Lsyl lwxSameNum (iand (iand ,(snd (fst 'anl)) ,(snd (fst 'anr))) ,(tr (sym (snd (fst (fst 'anl)))) (snd (snd 'anr))))) ,refl)))
							,(fst (fst 'anr)))))))
		(theorem F lwxDropBehind ((g f u n i t set)) #"lwxBehind g f u n i -> (ll_drop g n t <-> ll_drop u i t)"
			`(ibid (exp lwxDropPast) (exp (Lsyl lwxDropIn (iand (iand ,(fst (fst 'anl)) ,(tr (snd (fst 'anl)) `(Lsyl lwxNextNum ,(snd 'anl)))) anr)))))
		(theorem F lwxDropBehindAt ((g f u n i set) (T class) (h #"xSet T")) #"lwxBehind g f u n i -> (ll_drop g n T <-> ll_drop u i T)"
			`(!! opsUse t1 (La1i h)
				(mpbid (bieqd (Lsyl lptDropC (iand ,refl (iand ,refl anr))) (Lsyl lptDropC (iand ,refl (iand ,refl anr)))) (Lsyl lwxDropBehind anl))))

		# -- The variable J of a frame that is behind another one, of a frame of arguments and of a group
		(theorem F lwxLookBehind ((g f u n i j v set)) #"lwxBehind g f u n i -> (ll_look g n j v <-> ll_look u i j v)"
			(let ((at (λ (k) `(aneq1d (lwxDropBehindAt ,(tset (ilist 2 (cons k 'x) 't)))))))
				`(!! exeqd t (oreqd (!! exeqd a (!! exeqd x ,(at 0))) (!! exeqd r (!! exeqd m (!! exeqd b ,(at 1))))))))
		(def F local lwxHas ((A J V class) (dummy x set)) wff #"E. x ll_drop A J (lm_pair V x)")
		(theorem F lwxLookArgs ((g a u j v set)) #"g = lm_pair (ll_args a) u /\ ll_look g mz j v -> lwxHas a j v"
			(proof (by decide ll_drop (through lwxZeroArgs lwxZeroGroup) (same lptDropC))))
		(theorem F lwxLookArgsBy ((g a u j v set)) #"(g = lm_pair (ll_args a) u /\ ll_drop g mz (lm_pair (ll_args a) u)) /\ lwxHas a j v -> ll_look g mz j v"
			(proof (by decide ll_drop (same lptDropC))))
		(theorem F lwxLookArgsIn ((g a u j v set)) #"g = lm_pair (ll_args a) u /\ lwxHas a j v -> ll_look g mz j v" '(Lsyl lwxLookArgsBy (anim1 lwxHere)))
		(def F local lwxMade ((R U J V class) (dummy n b set)) wff #"E. n E. b (pr J (pr n b) e. R /\ V = lm_clo n b R U)")
		(theorem F lwxLookGroup ((g r u j v set)) #"g = lm_pair (ll_group r) u /\ ll_look g mz j v -> lwxMade r u j v"
			(proof (by decide ll_drop (through lwxZeroArgs lwxZeroGroup) (same lptDropC))))
		(theorem F lwxLookGroupBy ((g r u j v set)) #"(g = lm_pair (ll_group r) u /\ ll_drop g mz (lm_pair (ll_group r) u)) /\ lwxMade r u j v -> ll_look g mz j v"
			(proof (by decide ll_drop (same lptDropC))))
		(theorem F lwxLookGroupIn ((g r u j v set)) #"g = lm_pair (ll_group r) u /\ lwxMade r u j v -> ll_look g mz j v" '(Lsyl lwxLookGroupBy (anim1 lwxHere)))

		# -- What parameters bind
		(theorem F lwxEndStep ((i y a g h set)) #"lnBind i y /\ y = lm_bind lm_qEnd a g h -> a = lm_nil /\ h = g" (proof (by decide)))
		(theorem F lwxEndOf ((a g h set)) #"lm_binds lm_qEnd a g h -> a = lm_nil /\ h = g"
			'(!! sxuInv y i z1 lnBindMono (Lsyl lwxEndStep (anim1 (Lsyl (bi1i lnBindAt) anr)))))
		(def F local lwxFirst ((Q X A G H class) (dummy v b set)) wff #"E. v E. b (A = lm_pair v b /\ lm_binds Q b (yb_set G X v) H)")
		(theorem F lwxFirstStep ((i y q x a g h set) (bound z set))
			#"(A. z (z es. i -> z ec. sxuOf lm_bindRule) /\ lnBind i y) /\ y = lm_bind (lm_qArg x q) a g h -> lwxFirst q x a g h" (proof (by decide lm_binds)))
		(theorem F lwxFirstOf ((q x a g h set)) #"lm_binds (lm_qArg x q) a g h -> lwxFirst q x a g h"
			'(!! sxuInv y i z1 lnBindMono (Lsyl (!! lwxFirstStep z1) (anim1 (anim2 (bi1i lnBindAt))))))
		(def F local lwxStill ((X G H class) (dummy w set)) wff #"A. w (pr X w e. G -> pr X w e. H)")
		(def F local lwxStillAt ((X G H W class)) wff #"pr X W e. G -> pr X W e. H")
		(theorem F lwxStillAtC ((X G H V W class)) #"V = W -> (lwxStillAt X G H V <-> lwxStillAt X G H W)" (proof (by congr)))
		(theorem F lwxStillOf ((X G H class) (w set)) #"lwxStill X G H -> lwxStillAt X G H w" (use-all '(w1) '(w) 'lwxStillAtC))
		# the parameters Q leave the name X as it is
		(def F local lwxKeep ((Q X A G H class)) wff #"lm_binds Q A G H -> lwxStill X G H")
		(def F local lwxKeeps ((Q X class) (dummy a g h set)) wff #"A. a A. g A. h lwxKeep Q X a g h")
		(theorem F lwxKeepC ((Q X A G H B K L class)) #"A = B /\ (G = K /\ H = L) -> (lwxKeep Q X A G H <-> lwxKeep Q X B K L)" (proof (by congr)))
		(theorem F lwxKeepSet ((Q X class) (a g x v h set)) #"lwxKeeps Q X -> lwxKeep Q X a (yb_set g x v) h"
			(use-all '(a1 g1 h1) `(a ,(the '(yb_set g x v) '(smSetSet xSetS (xSetP xSetS xSetS))) h) 'lwxKeepC))
		(theorem F lwxKeepOf ((Q X class) (a g h set)) #"lwxKeeps Q X -> lwxKeep Q X a g h" (use-all '(a1 g1 h1) '(a g h) 'lwxKeepC))
		(theorem F lwxKeepsEnd ((X class)) #"lwxKeeps lm_qEnd X"
			`(!! ax_gen a (!! ax_gen g (!! ax_gen h (!! iald w (exp (sylc xElR ,(sym '(Lsyl anr (Lsyl lwxEndOf anl))) anr)))))))
		(theorem F lwxKeepsArg ((X class) (y q set) (hx #"xSet X")) #"~ X = y /\ lwxKeeps q X -> lwxKeeps (lm_qArg y q) X"
			`(!! iald a (!! iald g (!! iald h (exp (!! iald w (exp
				,(open '(Lsyl lwxFirstOf (Lsyl anr anl))
					(list '(v1 b1)
						`(Lmpd (Lsyl (bi2i (smSetAt hx xSetS)) (orrd (iand ,(fst (fst (fst 'anl))) ,(snd 'anl))))
							(Lsyl lwxStillOf (Lmpd ,(snd 'anr) (Lsyl lwxKeepSet ,(snd (fst (fst 'anl))))))))))))))))

		(def F local lwxKeepsMore ((Q X Y class)) wff #"~ X = Y /\ lwxKeeps Q X -> lwxKeeps (lm_qArg Y Q) X")
		(theorem F lwxKeepsMoreC ((Q R X Y class)) #"Q = R -> (lwxKeepsMore Q X Y <-> lwxKeepsMore R X Y)" (proof (by congr)))
		(theorem F lwxKeeps1 ((X class) (y set) (hx #"xSet X")) #"~ X = y -> lwxKeeps (lm_qArg y lm_qEnd) X"
			`(Lsyl (ax_mp tru (!! opsUse q1 (La1i ,(tset '(0 . 0))) (mpbid (Lsyl lwxKeepsMoreC anr) (La1i (lwxKeepsArg hx))))) (iand Lid (La1i lwxKeepsEnd))))

		# -- A name is where it was, 1 frame further, if this frame does not have it
		(theorem F lwxHasStill ((M X class) (v g h set)) #"lwxStill X g h /\ lpoHas M v X g -> lpoHas M v X h"
			(open 'anr (list '(w1) (ex '(w1) `(iand ,(fst 'anr) (Lmpd ,(snd 'anr) (Lsyl lwxStillOf ,(fst 'anl))))))))
		(def F local lwxAt ((M X I J G H class)) wff #"lpoLooks G I J /\ lpoVarsOf M X I J G H")
		(theorem F lwxAtC ((M X I J G H K class)) #"I = K -> (lwxAt M X I J G H <-> lwxAt M X K J G H)" (proof (by congr)))
		(theorem F lwxAtIn ((M S X I J class) (G wff) (bound g h set) (k #"G -> lpr_env M S g h -> lwxAt M X I J g h")) #"G -> lpg_var M S X I J"
			(with-dummies (v1 w1) '(!! iald g (!! iald h k))))
		(theorem F lwxAtOf ((M S X I J class) (g h set)) #"lpg_var M S X I J /\ lpr_env M S g h -> lwxAt M X I J g h" '(imp lpoVarAll))
		(theorem F lwxAtBehind ((M X class) (g f u n i j h k set)) #"(lwxBehind g f u n i /\ lwxStill X k h) /\ lwxAt M X i j u k -> lwxAt M X n j g h"
			`(iand (mpbird (!! exeqd v (Lsyl lwxLookBehind ,(fst 'anl))) ,(fst 'anr))
				(!! iald v (exp (Lsyl lwxHasStill (iand ,(snd (fst 'anl))
					(Lmpd (mpbid (Lsyl lwxLookBehind ,(fst (fst 'anl))) anr) (Lsyl lpoVarOfAll ,(snd (snd 'anl))))))))))
		(theorem F lwxAtPast ((M X F class) (g u i j h k set) (hf #"xSet F"))
			#"((g = lm_pair F u /\ pNat i) /\ lwxStill X k h) /\ lwxAt M X i j u k -> lwxAt M X (ms i) j g h"
			`(!! opsUse f1 (La1i hf) (!! opsUse n1 (La1i smMsSet)
				(mpbid (Lsyl lwxAtC anr) (Lsyl lwxAtBehind (iand
					(iand
						(iand (iand ,(tr (fst (fst (fst (up 2)))) `(sylc xPairEq ,refl (sylc xPairEq ,(sym (at 2 1)) ,refl))) anr) ,(snd (fst (fst (up 2)))))
						,(snd (fst (up 2))))
					,(snd (up 2))))))))
		(theorem F lwxVarArgs0 ((M X class) (q z i j set)) #"(pNat i /\ lwxKeeps q X) /\ lpg_var M z X i j -> lpg_var M (lpr_args q z) X (ms i) j"
			`(!! lwxAtIn g h (exp ,(open '(Lsyl lwxArgsOf anr)
				(list '(a1 c1 u1 k1)
					`(Lsyl (lwxAtPast ,(tset '(0 . a))) (iand
						(iand (iand ,(fst 'anr) ,(fst (fst (fst 'anl)))) (Lmpd ,(snd (snd 'anr)) (Lsyl lwxKeepOf ,(snd (fst (fst 'anl))))))
						(Lsyl lwxAtOf (iand ,(snd (fst 'anl)) ,(snd (fst (snd 'anr))))))))))))
		(theorem F lwxStillGroup ((x t k h set)) #"h = lm_recEnv t k /\ ~ x e. lt_names t -> lwxStill x k h"
			(with-dummies (q1 b1)
				`(!! iald w (exp (sylc xElR ,(sym (fst 'anl)) (Lsyl (bi2i lmrPartAt) (orrd (iand (mtbid (La1i (!! lnNamesAt v xSetS)) ,(snd 'anl)) anr))))))))
		(theorem F lwxVarGroup0 ((M class) (r t z x i j set)) #"(pNat i /\ ~ x e. lt_names t) /\ lpg_var M z x i j -> lpg_var M (lpr_group r t z) x (ms i) j"
			`(!! lwxAtIn g h (exp ,(open '(Lsyl lwxGroupOf anr)
				(list '(u1 k1)
					`(Lsyl (lwxAtPast ,(tset '(1 . r))) (iand
						(iand (iand ,(fst (fst 'anr)) ,(fst (fst (fst 'anl)))) (Lsyl lwxStillGroup (iand ,(snd (fst 'anr)) ,(snd (fst (fst 'anl))))))
						(Lsyl lwxAtOf (iand ,(snd (fst 'anl)) ,(snd 'anr))))))))))

		# -- The variable J of a group, for a name of it
		(def F local lwxOnlyAt ((J R V W class)) wff #"pr J W e. R <-> W = V")
		(theorem F lwxOnlyAtC ((J R V W U class)) #"W = U -> (lwxOnlyAt J R V W <-> lwxOnlyAt J R V U)" (proof (by congr)))
		(def F local lwxOnly ((J R V class) (dummy k set)) wff #"A. k lwxOnlyAt J R V k")
		(theorem F lwxOnlyOf ((J R V class) (n b set)) #"lwxOnly J R V -> lwxOnlyAt J R V (pr n b)" (use-all '(k1) '((n . b)) 'lwxOnlyAtC))
		(def F local lwxLambda ((M R T X J Z N B Q E class)) wff #"lwxOnly J R (pr N B) /\ (lwxOnly X T (pr Q E) /\ lpr_only M B (lpr_lambda N Q E Z))")
		(theorem F lwxGroupLooks ((M Z class) (g r u t x j n b q e set)) #"g = lm_pair (ll_group r) u /\ lwxLambda M r t x j Z n b q e -> lpoLooks g mz j"
			`(!! xPut v ,(tset '(3 (n . b) r . u)) (Lsyl lwxLookGroupIn (iand ,(fst 'anl)
				(!! xPut n1 xSetS (!! xPut b1 xSetS (iand
					(mpbird (Lsyl lwxOnlyOf ,(fst (snd (up 3)))) (sylc xPairEq ,(at 2 1) ,(at 2 2)))
					,(tr (at 3 1) `(sylc xPairEq ,refl (sylc xPairEq (sylc xPairEq ,(sym (at 2 1)) ,(sym (at 2 2))) ,refl))))))))))
		(theorem F lwxGroupIs ((M Z class) (g r u t x j n b q e v set))
			#"(g = lm_pair (ll_group r) u /\ lwxLambda M r t x j Z n b q e) /\ ll_look g mz j v -> ~ r = mz /\ v = lm_clo n b r u"
			(open `(Lsyl lwxLookGroup (iand ,(fst 'anl) anr))
				(list '(n1 b1)
					`(iand (Lsyl inot (exp (Lsyl xNone (iand anr ,(fst (snd 'anl))))))
						,(tr (snd 'anr) `(sylc xPairEq ,refl (sylc xPairEq (mpbid (Lsyl lwxOnlyOf ,(fst (snd (fst 'anl)))) ,(fst 'anr)) ,refl)))))))
		(theorem F lwxValueC ((M V W X Y class)) #"V = X /\ W = Y -> (lpr_value M V W <-> lpr_value M X Y)" (proof (by congr)))
		(theorem F lwxInGroup ((x t k h w q e set)) #"(h = lm_recEnv t k /\ pr x (pr q e) e. t) /\ w = lm_clo q e t k -> pr x w e. h"
			(with-dummies (p1)
				`(sylc xElR ,(sym (fst 'anl)) (Lsyl (bi2i lmrPartAt) (orld
					(!! xPut q1 xSetS (!! xPut b1 xSetS (iand
						(sylc xElL (sylc xPairEq ,refl (sylc xPairEq ,(sym (at 2 1)) ,(sym (at 2 2)))) ,(snd (fst (up 2))))
						,(tr (snd (up 2)) `(sylc xPairEq ,refl (sylc xPairEq (sylc xPairEq ,(sym (at 2 1)) ,(sym (at 2 2))) ,refl)))))))))))
		(theorem F lwxVarHere0 ((M class) (r t z x j n b q e set)) #"lwxLambda M r t x j (lpr_group r t z) n b q e -> lpg_var M (lpr_group r t z) x mz j"
			(lets ((lam (fst (fst 'anl))) (scope (snd 'anl))
					(is `(Lsyl lwxGroupIs (iand (iand ,(fst (fst scope)) ,lam) anr))))
				`(!! lwxAtIn g h (exp ,(open '(Lsyl lwxGroupOf anr)
					(list '(u1 k1)
						`(iand (Lsyl lwxGroupLooks (iand ,(fst (fst 'anr)) ,(fst 'anl)))
							(!! iald v (exp (!! xPut w ,(tset '(3 (q . e) t . k1)) (iand
								(mpbird (Lsyl lwxValueC (iand ,(down (snd is)) anr))
									(Lsyl lpiCloG (iand (iand ,(down (snd (snd lam))) ,(down (fst is))) ,(down (snd scope)))))
								(Lsyl lwxInGroup (iand (iand ,(down (snd (fst scope)))
									(mpbird (Lsyl lwxOnlyOf ,(down (fst (snd lam)))) ,refl)) anr)))))))))))))

		# -- The same for classes that are sets
		(define (of-sets congr p) `(ax_mp tru (!! opsUse x1 (La1i ha) (!! opsUse x2 (La1i hb) (!! opsUse x3 (La1i hc)
			(mpbid (Lsyl ,congr (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) (La1i ,p)))))))
		(def F local lwxHereGroup ((M R T Z X J N B Q E class)) wff #"lwxLambda M R T X J (lpr_group R T Z) N B Q E -> lpg_var M (lpr_group R T Z) X mz J")
		(theorem F lwxHereGroupC ((M R T Z X J N B Q E Y K class)) #"X = Y /\ J = K -> (lwxHereGroup M R T Z X J N B Q E <-> lwxHereGroup M R T Z Y K N B Q E)" (proof (by congr)))
		(theorem F lwxVarHere ((M X J class) (r t z n b q e set) (ha #"xSet X") (hb #"xSet J"))
			#"lwxLambda M r t X J (lpr_group r t z) n b q e -> lpg_var M (lpr_group r t z) X mz J"
			`(ax_mp tru (!! opsUse x1 (La1i ha) (!! opsUse x2 (La1i hb) (mpbid (Lsyl lwxHereGroupC (iand ,(at 2 1) ,(at 2 2))) (La1i lwxVarHere0))))))
		(def F local lwxBehindArgs ((M X Z Q I J class)) wff #"(pNat I /\ lwxKeeps Q X) /\ lpg_var M Z X I J -> lpg_var M (lpr_args Q Z) X (ms I) J")
		(theorem F lwxBehindArgsC ((M X Z Q I J R K L class)) #"Q = R /\ (I = K /\ J = L) -> (lwxBehindArgs M X Z Q I J <-> lwxBehindArgs M X Z R K L)" (proof (by congr)))
		(theorem F lwxVarArgs ((M X Q I J class) (z set) (ha #"xSet Q") (hb #"xSet I") (hc #"xSet J"))
			#"(pNat I /\ lwxKeeps Q X) /\ lpg_var M z X I J -> lpg_var M (lpr_args Q z) X (ms I) J" (of-sets 'lwxBehindArgsC 'lwxVarArgs0))
		(def F local lwxBehindGroup ((M R T Z X I J class)) wff
			#"(pNat I /\ ~ X e. lt_names T) /\ lpg_var M Z X I J -> lpg_var M (lpr_group R T Z) X (ms I) J")
		(theorem F lwxBehindGroupC ((M R T Z X I J Y K L class)) #"X = Y /\ (I = K /\ J = L) -> (lwxBehindGroup M R T Z X I J <-> lwxBehindGroup M R T Z Y K L)" (proof (by congr)))
		(theorem F lwxVarGroup ((M X I J class) (r t z set) (ha #"xSet X") (hb #"xSet I") (hc #"xSet J"))
			#"(pNat I /\ ~ X e. lt_names t) /\ lpg_var M z X I J -> lpg_var M (lpr_group r t z) X (ms I) J" (of-sets 'lwxBehindGroupC 'lwxVarGroup0))))
