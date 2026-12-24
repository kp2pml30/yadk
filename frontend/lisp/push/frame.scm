# A body with 1 name more, and the names that a frame keeps
(define-library (frontend lisp push frame)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) at-of inst meet the tset)
		(only (frontend lisp push ops) use-all)
		(prefix (only (frontend lisp push spine) F) frontend/lisp/push/spine:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/frame"))
		(import-unit F frontend/lisp/push/spine:F)
		# -- 1 name more
		(define (stays name set new p) `(Lsyl (lpnStays ,name ,set) (iand ,new ,p)))
		(define typed (λ (k) `(xSetP ,(tset (cons k 0)) xSetS)))
		(theorem F lpfEnvStays ((M D F V g class) (s h set) (bound a set) (hg #"xSet g"))
			#"lpm_new D F /\ E. a (yb_at D g ll_env a /\ lpr_env M s a h) -> E. a (yb_at (yb_set D F V) g ll_env a /\ lpr_env M s a h)"
			`(imp (!! eximd a (exp (iand ,(stays 'hg (typed 4) 'anl (fst 'anr)) ,(snd 'anr))))))
		(theorem F lpfNames ((M D F V g k class) (s u h set) (hg #"xSet g") (hk #"xSet k")) #"lpm_names M D s g k F u h -> lpm_names M (yb_set D F V) s g k (ms F) u h"
			(let ((new '(Lsyl lpnFreshNew anr)))
				(with-dummies (a1 a2 a3 a4 a5)
					`(iand (iand
							(Lsyl (lpfEnvStays hg) (iand ,new (Lsyl anl anl)))
							,(stays 'hk (typed 5) new '(Lsyl anr anl)))
						(Lsyl lpnFreshSet anr)))))
		(theorem F lpfNewSetNo ((D X A V class) (y set) (hx #"xSet X")) #"(lpm_new D X /\ ~ X = A) /\ pr X y e. yb_set D A V -> mz = u1"
			(cases* '(Lsyl (lpnSetOf hx xSetS) anr)
				`(sylc absurd ,(snd (up 2)) ,(fst 'anr))
				`(sylc absurd (Lsyl (lpnNewNot xSetS) ,(fst (up 2))) ,(snd 'anr))))
		(theorem F lpfNewSet ((D X A V class) (hx #"xSet X")) #"lpm_new D X /\ ~ X = A -> lpm_new (yb_set D A V) X"
			`(Lsyl inot (exp (sylc absurd (La1i ,(ne 0 1)) (imp (Lcom12 (!! eex y1 (Lcom12 (exp (lpfNewSetNo hx))))))))))

		# -- 2 names in the other order
		(theorem F lpfSwapTo ((D A B V W class) (i v set))
			#"~ A = B -> (i = B /\ v = W \/ ~ i = B /\ pr i v e. yb_set D A V) -> (i = A /\ v = V \/ ~ i = A /\ pr i v e. yb_set D B W)"
			`(exp ,(cases* 'anr
				`(orrd (iand (Lsyl inot (exp (sylc absurd ,(up 3) ,(tr (sym 'anr) (fst (at 2 1)))))) (Lsyl (lpnSetIn xSetS xSetS) (orld anr))))
				(cases* `(Lsyl (lpnSetOf xSetS xSetS) ,(snd 'anr))
					'(orld anr)
					`(orrd (iand ,(fst 'anr) (Lsyl (lpnSetIn xSetS xSetS) (orrd (iand ,(fst (at 2 1)) ,(snd 'anr))))))))))
		(theorem F lpfSwap ((D A B V W class)) #"~ A = B -> yb_set (yb_set D A V) B W = yb_set (yb_set D B W) A V"
			'(!! mAbsCond p (!! exeqd i1 (!! exeqd v1 (aneq2d (ibid lpfSwapTo (Lsyl lpfSwapTo (con3 Teqcom))))))))

		# -- The types: with a value for `mz` they are those of the block
		(def F local lpfTyped ((D N class)) wff #"yb_set (yb_types D) mz ll_value = lpg_rest N")
		(theorem F lpfNotFirst ((N class)) #"paLT u2 N -> ~ N = mz"
			`(Lsyl inot (exp (sylc absurd (La1i (sxrLtAsym ,(nat 0) ,(lt 0 2))) (mpbid (Lsyl ordLtCongR anr) anl)))))
		(theorem F lpfTypedMore ((D N class) (w set)) #"(pNat N /\ paLT u2 N) /\ lpfTyped D N -> lpfTyped (yb_set D N (pr ll_value w)) (ms N)"
			(tr `(La1i (ax_mp (iani (iani (lpoTypesSet ,(tset '(3 . 0)) xSetS) mEqId) mEqId) smSetC))
				(tr '(Lsyl lpfSwap (Lsyl lpfNotFirst (Lsyl anr anl)))
					(tr `(Lsyl smSetC (iand (iand anr ,refl) ,refl)) (sym '(Lsyl lpsTypes anl))))))
		(theorem F lpfBetween ((I class)) #"pNat I /\ paLT u2 I -> ~ paLT I (Tb1 u1)" (proof (by lia :cert ((0 1)))))
		(theorem F lpfTypedOf ((D N T class)) #"yb_types D = T -> yb_set T mz ll_value = lpg_rest N -> lpfTyped D N"
			`(exp ,(tr `(Lsyl smSetC (iand (iand anl ,refl) ,refl)) 'anr)))
		(theorem F lpfRest3At ((i t set))
			#"i = mz /\ t = ll_value \/ ~ i = mz /\ pr i t e. yb_set (yb_set mz u1 ll_env) u2 ll_cont <-> (i = mz /\ t = ll_value \/ i = u1 /\ t = ll_env) \/ (i = u2 /\ t = ll_cont \/ (pNat i /\ (paLT u2 i /\ paLT i (Tb1 u1))) /\ t = ll_value)"
			(lets ((of (λ (p) `(Lsyl (lpnSetOf xSetS xSetS) ,p)))
					(in (λ (p) `(Lsyl (lpnSetIn xSetS xSetS) ,p)))
					(not (λ (k n) `(mtd (La1i ,(ne k n)) (exp ,(tr (sym (down (fst 'anr))) 'anr))))))
				`(ibii
					,(cases* 'Lid '(orld (orld anr))
						(cases* (of (snd 'anr)) '(orrd (orld anr))
							(cases* (of (snd 'anr)) '(orld (orrd anr)) '(Lsyl xNone (iand (La1i mEqId) (Lsyl anr anr))))))
					,(cases* 'Lid
						(cases* 'anr '(orld anr) `(orrd (iand ,(not 1 0) ,(in `(orrd (iand ,(not 1 2) ,(in '(orld anr))))))))
						(cases* 'anr `(orrd (iand ,(not 2 0) ,(in '(orld anr))))
							`(sylc absurd (Lsyl lpfBetween (iand ,(fst (fst 'anr)) ,(fst (snd (fst 'anr))))) ,(snd (snd (fst 'anr)))))))))
		(theorem F lpfRest3 () #"yb_set (yb_set (yb_set mz u1 ll_env) u2 ll_cont) mz ll_value = lpg_rest (Tb1 u1)"
			'(ax_mp tru (!! mAbsCond p (!! exeqd i1 (!! exeqd t1 (aneq2d (La1i lpfRest3At)))))))
		(theorem F lpfTypesOne ((A T V class) (ht #"xSet T") (hv #"xSet V")) #"yb_types (yb_set mz A (pr T V)) = yb_set mz A T"
			(let ((none '(Lsyl xNone (iand (La1i mEqId) Lid))))
				`(ax_mp tru (!! mAbsCond p @ !! exeqd a @ !! exeqd v @ aneq2d @ La1i
					(bitr (!! lpoTypesAt x y ht hv) (oreqi biid (aneq2i (ibii (!! eex y ,none) ,none))))))))
		(theorem F lpfTypedFirst ((g k set)) #"lpfTyped (yb_set (yb_set mz u1 (pr ll_env g)) u2 (pr ll_cont k)) (Tb1 u1)"
			(let ((same (λ (g) `(ax_mp (iani (iani ,g mEqId) mEqId) smSetC))))
				`(ax_mp lpfRest3
					(ax_mp (ax_mp tru ,(tr `(La1i (lpoTypesSet ,(tset '(5 . 0)) xSetS))
						`(La1i ,(same `(lpfTypesOne ,(tset '(4 . 0)) xSetS)))))
						lpfTypedOf))))

		# -- The frame that keeps the names A of D: its names E
		(define none '(Lsyl xNone (iand (La1i mEqId) Lid)))
		(theorem F lpfArgsNone ((D class)) #"yb_args D mz = mz"
			`(ax_mp tru (Lsyl (bi2i (!! df_cleq x)) (!! iald x (ibid
				(exp (Lsyl (!! eex a (!! eex b (Lsyl (!! eex c (Lsyl ,none anl)) anr))) (Lsyl (bi1i relationBit) anr)))
				(exp (sylc absurd (La1i mNoBits) anr)))))))
		(theorem F lpfNewNone ((X class)) #"lpm_new mz X"
			`(ax_mp tru (Lsyl inot (exp (sylc absurd (La1i ,(ne 0 1)) (Lsyl (!! eex y1 ,none) anr))))))
		(theorem F lpfOkNone ((D class)) #"yb_argsOk D mz"
			(with-dummies (d1)
				`(ax_mp tru (iand (!! iald i1 (!! iald x1 (La1i ,none))) (!! iald i1 (!! iald x1 (!! iald y1 (La1i ,none))))))))
		(theorem F lpfOkHasC ((D A class) (i x j y set) (bound v set)) #"i = j /\ x = y -> ((pr i x e. A -> E. v pr x v e. D) <-> (pr j y e. A -> E. v pr y v e. D))"
			(proof (by congr)))
		(theorem F lpfOkOneC ((A class) (i x y j z w set)) #"i = j /\ (x = z /\ y = w) -> ((pr i x e. A -> pr i y e. A -> x = y) <-> (pr j z e. A -> pr j w e. A -> z = w))"
			(proof (by congr)))
		(theorem F lpfOkHas ((D A class) (i x set) (bound v set)) #"yb_argsOk D A -> pr i x e. A -> E. v pr x v e. D"
			(with-dummies (d1)
				(inst '(i1 x1) '(i x) 'anl (λ (p) `(mpbid (Lsyl lpfOkHasC (iand ,(at 2 1) ,(at 2 2))) ,p)))))
		(theorem F lpfOkOne ((D A class) (i x y set)) #"yb_argsOk D A -> pr i x e. A -> pr i y e. A -> x = y"
			(with-dummies (d1)
				(inst '(i1 x1 y1) '(i x y) 'anr (λ (p) `(mpbid (Lsyl lpfOkOneC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) ,p)))))
		(define set-of '(lpnSetOf xSetS xSetS))
		(theorem F lpfOkMoreHas ((D A N W class) (k i x set) (bound v set) (hw #"xSet W"))
			#"(yb_argsOk D A /\ pr k W e. D) /\ pr i x e. yb_set A N k -> E. v pr x v e. D"
			(cases* `(Lsyl ,set-of anr)
				`(!! xPut v hw (sylc xElL (sylc xPairEq ,(sym (snd (at 2 1))) ,(sym 'anr)) ,(snd (up 3))))
				`(Lmpd ,(snd 'anr) (Lsyl lpfOkHas ,(fst (up 2))))))
		(theorem F lpfOkMoreOne ((D A N class) (k i x y set))
			#"(yb_argsOk D A /\ pr i x e. yb_set A N k) /\ pr i y e. yb_set A N k -> x = y"
			(cases* `(Lsyl ,set-of ,(at 2 1))
				(cases* `(Lsyl ,set-of ,(at 2 1)) (tr (snd (at 2 1)) (sym (snd 'anr))) `(sylc absurd ,(fst 'anr) ,(fst (at 2 1))))
				(cases* `(Lsyl ,set-of ,(at 2 1)) `(sylc absurd ,(fst (at 2 1)) ,(fst 'anr))
					`(Lmpd ,(snd 'anr) (Lmpd ,(snd (at 2 1)) (Lsyl lpfOkOne ,(up 4)))))))
		(theorem F lpfOkMore ((D A N W class) (k set) (hw #"xSet W")) #"yb_argsOk D A /\ pr k W e. D -> yb_argsOk D (yb_set A N k)"
			(with-dummies (d1)
				`(iand (!! iald i1 (!! iald x1 (exp (lpfOkMoreHas hw))))
					(!! iald i1 (!! iald x1 (!! iald y1 (exp (exp (Lsyl lpfOkMoreOne (iand (iand ,(fst (up 2)) ,(at 2 1)) anr))))))))))
		(def F local lpfKept ((D A E class)) wff #"(yb_args D A = E /\ yb_argsOk D A) /\ lpm_new A mz")
		(theorem F lpfKeptNone ((D class)) #"lpfKept D mz mz" '(iani (iani lpfArgsNone lpfOkNone) lpfNewNone))
		(theorem F lpfKeptMore ((D F A E N W class) (k set) (hw #"xSet W"))
			#"(lpm_fresh D F /\ pr k W e. D) /\ (lpfKept D A E /\ ~ mz = N) -> lpfKept D (yb_set A N k) (yb_set E N W)"
			(let ((kept (fst 'anr)))
				`(iand (iand
						,(tr '(Lsyl (lpsMore hw) anl) `(Lsyl smSetC (iand (iand ,(fst (fst kept)) ,refl) ,refl)))
						(Lsyl (lpfOkMore hw) (iand ,(snd (fst kept)) ,(snd 'anl))))
					(Lsyl (lpfNewSet ,(tset 0)) (iand ,(snd kept) ,(snd 'anr))))))

		# What the body behind a frame has: the names E below N, with the values of the names R waiting in C
		(def F local lpfHolds ((M S U H K C E N R class)) wff
			#"(lpm_names M E S u1 u2 N U H /\ (paLT u2 N /\ lpm_new E mz)) /\ (lpfTyped E N /\ lpm_waits M E R K C)")
		(theorem F lpfHoldsMore ((M class) (s u h k c e n r v w set))
			#"lpr_value M v w /\ lpfHolds M s u h k c e n r -> lpfHolds M s u h k (pr (lm_kRest w) c) (yb_set e n (pr ll_value v)) (ms n) (pr r n)"
			(lets ((names (fst (fst 'anr))) (past (fst (snd (fst 'anr)))) (fresh (snd names)) (n-nat `(Lsyl lpnFreshNat ,fresh)) (value (typed 3)))
				(with-dummies (d1 d2 d3) `(iand
					(iand (Lsyl (lpfNames ,(tset 1) ,(tset 2)) ,names)
						(iand (Lsyl lpnLtS (iand (iand (La1i ,(nat 2)) ,n-nat) ,past))
							(Lsyl (lpfNewSet ,(tset 0)) (iand ,(snd (snd (fst 'anr))) (Lsyl (con3 Teqcom) (Lsyl lpfNotFirst ,past))))))
					(iand (Lsyl lpfTypedMore (iand (iand ,n-nat ,past) ,(fst (snd 'anr))))
						(Lsyl lpwIn (iand (iand (La1i (lpnHere xSetS ,value)) anl)
							(Lsyl lpwGrow (iand ,(snd (snd 'anr)) (Lsyl lpnFreshNew ,fresh))))))))))
		(theorem F lpfFreshNone () #"lpm_fresh mz u1"
			(with-dummies (z1) `(ax_mp tru (iand (La1i ,(nat 1)) (!! iald x1 (!! iald y1 (La1i ,none)))))))
		(theorem F lpfFreshC ((D F G class)) #"F = G -> (lpm_fresh D F <-> lpm_fresh D G)" (proof (by congr)))
		(define (fresh-to n p) `(mpbi (ax_mp ,(suc n) lpfFreshC) (ax_mp ,p lpnFreshSet)))
		(theorem F lpfHoldsFirst ((M class) (s u h k a set))
			#"lpr_env M s a h -> lpfHolds M s u h k (pr lm_kCall k) (yb_set (yb_set mz u1 (pr ll_env a)) u2 (pr ll_cont u)) (Tb1 u1) mz"
			(lets ((env (typed 4)) (cont (typed 5)) (one-two (ne 1 2)))
				`(iand
					(iand
						(iand (iand
								(!! xPut g1 xSetS (iand
									(sylc xElL (sylc xPairEq ,refl (sylc xPairEq ,refl ,(sym 'anr)))
										(La1i (ax_mp (iani (ax_mp (iani lpfNewNone ,(ne 2 1)) (lpfNewSet ,(tset 2))) (lpnHere ,(tset 1) ,env)) (lpnStays ,(tset 1) ,env))))
									(mpbird (Lsyl lpoEnvC (iand ,refl (iand ,refl (iand anr ,refl)))) anl)))
								(La1i (lpnHere ,(tset 2) ,cont)))
							(La1i ,(fresh-to 2 (fresh-to 1 'lpfFreshNone))))
						(La1i (iani ,(lt 2 3)
							(ax_mp (iani (ax_mp (iani lpfNewNone ,(ne 0 1)) (lpfNewSet ,(tset 0))) ,(ne 0 2)) (lpfNewSet ,(tset 0))))))
					(La1i (iani lpfTypedFirst lpwNone)))))

		# -- The same for the names that a frame keeps
		(def F local lpfHas ((M D S U H K A N R C class) (dummy e set)) wff #"E. e (lpfKept D A e /\ lpfHolds M S U H K C e N R)")
		(theorem F lpfHasC ((M D S U H K A N R C B O T E class))
			#"A = B /\ (N = O /\ (R = T /\ C = E)) -> (lpfHas M D S U H K A N R C <-> lpfHas M D S U H K B O T E)" (proof (by congr)))
		(theorem F lpfBothC ((M D S U H K A N R C E F class))
			#"E = F -> (lpfKept D A E /\ lpfHolds M S U H K C E N R <-> lpfKept D A F /\ lpfHolds M S U H K C F N R)" (proof (by congr)))
		(theorem F lpfPut ((M D S U H K A N R C E class) (he #"xSet E")) #"lpfKept D A E /\ lpfHolds M S U H K C E N R -> lpfHas M D S U H K A N R C"
			'(!! xPut e1 he (mpbird (Lsyl lpfBothC anr) anl)))
		(theorem F lpfFirst ((M D F class) (s g k u h w set))
			#"lpm_names M D s g k F u h -> lpfHas M D s u h w (yb_set (yb_set mz u1 g) u2 k) (Tb1 u1) mz (pr lm_kCall w)"
			(with-dummies (d1 d2 d3) (el '(Lsyl anl anl) (el-ex '(a) (leaf
				(let ((fresh (snd (up 1))))
					`(Lsyl (lpfPut (smSetSet (smSetSet ,(tset 0) ,(tset '(1 (4 . 0) . a))) ,(tset '(2 (5 . 0) . u))))
						(iand
							(Lsyl (lpfKeptMore ,(typed 5)) (iand (iand ,fresh ,(snd (fst (up 1))))
								(iand (Lsyl (lpfKeptMore ,(typed 4)) (iand (iand ,fresh ,(fst 'anr)) (La1i (iani lpfKeptNone ,(ne 0 1))))) (La1i ,(ne 0 2)))))
							(Lsyl lpfHoldsFirst ,(snd 'anr))))))))))
		(theorem F lpfMore ((M D F class) (s u h k a n r c x v w set))
			#"(lpm_fresh D F /\ (yb_at D x ll_value v /\ lpr_value M v w)) /\ lpfHas M D s u h k a n r c -> lpfHas M D s u h k (yb_set a n x) (ms n) (pr r n) (pr (lm_kRest w) c)"
			(el 'anr (el-ex '(e) (leaf
				`(Lsyl (lpfPut (smSetSet xSetS ,(tset '(n (3 . 0) . v))))
					(iand
						(Lsyl (lpfKeptMore ,(typed 3)) (iand (iand ,(fst (fst (up 1))) ,(fst (snd (fst (up 1)))))
							(iand ,(fst 'anr) (Lsyl (con3 Teqcom) (Lsyl lpfNotFirst ,(fst (snd (fst (snd 'anr)))))))))
						(Lsyl lpfHoldsMore (iand ,(snd (snd (fst (up 1)))) ,(snd 'anr)))))))))

		# by induction on what the frame saves
		(def F local lpfTake ((M D S U H K T L A N R C class)) wff #"T = pr L (pr A (pr N R)) -> lpm_waits M D L K C -> lpfHas M D S U H K A N R C")
		(def F local lpfAll ((M D S U H K T class) (dummy l a n r c set)) wff #"A. l A. a A. n A. r A. c lpfTake M D S U H K T l a n r c")
		(def F local lpfAlls ((M D S U H K class) (dummy t set)) class #"{t | lpfAll M D S U H K t}")
		(theorem F lpfAllC ((M D S U H K T V class)) #"T = V -> (lpfAll M D S U H K T <-> lpfAll M D S U H K V)" (proof (by congr)))
		(theorem F lpfTakeC ((M D S U H K T L A N R C I E O V G class))
			#"L = I /\ (A = E /\ (N = O /\ (R = V /\ C = G))) -> (lpfTake M D S U H K T L A N R C <-> lpfTake M D S U H K T I E O V G)" (proof (by congr)))
		(theorem F lpfAt ((M D S U H K T class)) #"T e. lpfAlls M D S U H K -> lpfAll M D S U H K T" '(!! sx_abE t v lpfAllC))
		(theorem F lpfIn ((M D S U H K class) (y set)) #"lpfAll M D S U H K y -> y ec. lpfAlls M D S U H K" '(bi2i (ax_mp mEqId (!! indBeta t lpfAllC))))
		(theorem F lpfUse ((M D S U H K T class) (l a n r c set)) #"lpfAll M D S U H K T -> lpfTake M D S U H K T l a n r c"
			(use-all '(l1 a1 n1 r1 c1) '(l a n r c) 'lpfTakeC))
		(def F local lpfStep ((g k i y set) (dummy l x a n r set)) wff
			#"y = pr mz (pr (yb_set (yb_set mz u1 g) u2 k) (pr (Tb1 u1) mz)) \/ E. l E. x E. a E. n E. r (pr l (pr a (pr n r)) e. i /\ y = pr (pr l x) (pr (yb_set a n x) (pr (ms n) (pr r n))))")
		(theorem F lpfStepC ((g k i y j x set)) #"i = j /\ y = x -> (lpfStep g k i y <-> lpfStep g k j x)" (proof (by congr)))
		(theorem F lpfStepAt ((g k i y set)) #"iterEdge i y (lpg_savesRule g k) <-> lpfStep g k i y"
			(with-dummies (d1 d2 d3 d4 d5) `(!! relationAt i1 y1 @ exp @ Lsyl lpfStepC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(theorem F lpfNamesFresh ((M D F class) (s g k u h set)) #"lpm_names M D s g k F u h -> lpm_fresh D F" (with-dummies (d1) 'anr))
		(theorem F lpfNext ((M D F class) (s g u h k q l x a n r c set))
			#"(lpfAll M D s u h k (pr l (pr a (pr n r))) /\ lpm_waits M D (pr l x) k c) /\ lpm_names M D s g q F u h -> lpfHas M D s u h k (yb_set a n x) (ms n) (pr r n) c"
			(el `(Lsyl lpwOut ,(snd 'anl))
				(el-ex '(d v w)
					(leaf
						(let ((held `(Lmpd ,(snd (snd 'anr)) (Lmpd ,refl (Lsyl lpfUse ,(fst (fst 'anl)))))))
							`(mpbird (Lsyl lpfHasC (iand ,refl (iand ,refl (iand ,refl ,(fst 'anr)))))
								(Lsyl lpfMore (iand (iand ,(down `(Lsyl lpfNamesFresh ,(snd 'Lid))) ,(fst (snd 'anr))) ,held))))))))
		(theorem F lpfWaitsFirst ((M D class) (s g k u h w c l set) (F class))
			#"(lpm_names M D s g k F u h /\ l = mz) /\ lpm_waits M D l w c -> lpfHas M D s u h w (yb_set (yb_set mz u1 g) u2 k) (Tb1 u1) mz c"
			`(mpbird (Lsyl lpfHasC (iand ,refl (iand ,refl (iand ,refl
					(Lsyl lpwFirst (mpbid (Lsyl lpeWaitsC (iand ,(snd 'anl) (iand ,refl ,refl))) anr))))))
				(Lsyl lpfFirst ,(fst 'anl))))
		(theorem F lpfOne ((M D F class) (s g h k u w i y l a n r c set) (bound z set))
			#"(((A. z (z es. i -> z ec. lpfAlls M D s u h w) /\ lpfStep g k i y) /\ y = pr l (pr a (pr n r))) /\ lpm_names M D s g k F u h) /\ lpm_waits M D l w c -> lpfHas M D s u h w a n r c"
			(lets ((first (the 'e0 `(smSetSet (smSetSet ,(tset 0) (xSetP ,(tset 1) xSetS)) (xSetP ,(tset 2) xSetS))))
					(more (the 'e1 '(smSetSet xSetS (xSetP xSetS xSetS))))
					(has (λ (a n r) `(Lsyl lpfHasC (iand ,a (iand ,n (iand ,r ,refl)))))))
				`(Lmpd ,(snd (fst (fst 'anl))) (eord
					(exp ,(let ((is (at-of (meet '(l a n . r) `(0 ,first 3 . 0) (tr (sym (snd (fst (up 2)))) 'anr)))))
						`(mpbird ,(has (is 'a) (is 'n) (is 'r)) (Lsyl lpfWaitsFirst (iand (iand ,(snd (up 2)) ,(is 'l)) ,(snd (up 1)))))))
					(Lcom12 ,(el-ex '(l1 x1 a1 n1 r1) (leaf
						(let ((is (at-of (meet '(l a n . r) `(,(the 'l0 '(xSetP xSetS xSetS)) ,more ,(the 'n0 'smMsSet) . ,(the 'r0 '(xSetP xSetS xSetS)))
								(tr (sym (snd (fst (up 2)))) (snd 'anr))))))
							`(mpbird ,(has (is 'a) (is 'n) (is 'r))
								(Lsyl lpfNext (iand (iand
										(Lsyl lpfAt (sylc (!! sxuSub z) ,(fst (fst (fst (up 2)))) ,(fst 'anr)))
										(mpbid (Lsyl lpeWaitsC (iand ,(is 'l) (iand ,refl ,refl))) ,(snd (up 1))))
									,(snd (up 2)))))))))))))
		(theorem F lpfOneAll ((M D F class) (s g h k u w i y set) (bound z set))
			#"(A. z (z es. i -> z ec. lpfAlls M D s u h w) /\ lpfStep g k i y) /\ lpm_names M D s g k F u h -> lpfAll M D s u h w y"
			(foldr (λ (x p) `(!! iald ,x ,p))
				`(exp (exp (Lsyl (!! lpfOne z) (iand (iand (iand ,(fst (up 2)) ,(at 2 1)) ,(snd (up 2))) anr))))
				'(l1 a1 n1 r1 c1)))
		(def F local lpfTo ((G wff) (M D S U H K class) (dummy t set)) class #"{t | G -> lpfAll M D S U H K t}")
		(theorem F lpfToAll ((G wff) (M D S U H K class) (i set) (bound z w set))
			#"A. z (z es. i -> z ec. lpfTo G M D S U H K) /\ G -> A. w (w es. i -> w ec. lpfAlls M D S U H K)"
			`(!! iald w (exp (Lsyl lpfIn (Lmpd ,(snd (up 1))
				(Lsyl (bi1i (ax_mp mEqId (!! indBeta t (imeq2d lpfAllC)))) (sylc (!! sx_hypAt z) ,(fst (up 1)) anr)))))))
		(theorem F lpfSavesAll ((M D F class) (s g k u h w x set))
			#"sx_ind (lpg_savesRule g k) x /\ lpm_names M D s g k F u h -> lpfAll M D s u h w x"
			`(imp (Lsyl (!! sx_abE t v (imeq2d lpfAllC)) (!! sx_indInd2 i y z
				(exp (Lsyl (bi2i (ax_mp mEqId (!! indBeta t (imeq2d lpfAllC))))
					(exp (Lsyl (!! lpfOneAll z1) (iand (iand (Lsyl (!! lpfToAll z z1) (iand ,(fst 'anl) anr)) (Lsyl (bi1i lpfStepAt) ,(snd 'anl))) anr)))))))))
		(theorem F lpfSaves ((M D F class) (s g k u h w l a n r c set))
			#"lpm_names M D s g k F u h /\ (lpm_waits M D l w c /\ lpg_saves g k l a n r) -> lpfHas M D s u h w a n r c"
			`(!! opsUse x1 (La1i (xSetP xSetS (xSetP xSetS (xSetP xSetS xSetS))))
				(Lmpd ,(fst (snd 'anl)) (Lmpd anr (Lsyl lpfUse (Lsyl lpfSavesAll (iand
					(mpbird (Lsyl sx_indCong anr) ,(snd (snd 'anl))) ,(fst 'anl))))))))))
