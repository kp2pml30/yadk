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
		(def F local lwxStep ((M class) (i z s g h set) (dummy u set)) wff #"(A. u (u es. i -> u ec. sxuOf (lpr_rule M)) /\ lprStep M i z) /\ z = lpr_isG s g h")
		(theorem F lwxInv ((M class) (s g h set) (G Q wff) (bound i z set) (k #"G /\ lwxStep M i z s g h -> Q")) #"G /\ lpr_env M s g h -> Q"
			'(imp (Lcom12 (!! sxuInv z i u1 lprMono (Lcom12 (exp (Lsyl k (iand anl (Lsyl (anim1 (anim2 (bi1i lprAt))) anr)))))))))
		(def F local lwxArgs ((M Q Z G H class) (dummy a c u k set)) wff
			#"E. a E. c E. u E. k (G = lm_pair (ll_args a) u /\ ((lpr_value M a c /\ lpr_env M Z u k) /\ lm_binds Q c k H))")
		(theorem F lwxArgsStep ((M class) (i z s g h q r set)) #"s = lpr_args q r /\ lwxStep M i z s g h -> lwxArgs M q r g h"
			(proof (by decide lpr_plain lpr_only lm_binds (same lpiBindsC))))
		(theorem F lwxArgsOf ((M class) (s g h q r set)) #"s = lpr_args q r /\ lpr_env M s g h -> lwxArgs M q r g h" '(!! lwxInv i z lwxArgsStep))
		(def F local lwxGroup ((M R T Z G H class) (dummy u k set)) wff #"E. u E. k ((G = lm_pair (ll_group R) u /\ H = lm_recEnv T k) /\ lpr_env M Z u k)")
		(theorem F lwxGroupStep ((M class) (i z s g h r t o set)) #"s = lpr_group r t o /\ lwxStep M i z s g h -> lwxGroup M r t o g h"
			(proof (by decide lpr_plain lpr_only lm_binds)))
		(theorem F lwxGroupOf ((M class) (s g h r t o set)) #"s = lpr_group r t o /\ lpr_env M s g h -> lwxGroup M r t o g h" '(!! lwxInv i z lwxGroupStep))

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
		))
