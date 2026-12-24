# A body with 1 name more, and the names that a frame keeps
(define-library (frontend lisp push frame)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(prefix (only (frontend lisp push spine) F) frontend/lisp/push/spine:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/frame"))
		(import-unit F frontend/lisp/push/spine:F)
		# -- 1 name more
		(define (stays set new p) `(Lsyl (lpnStays ,set) (iand ,new ,p)))
		(define typed (λ (k) `(xSetP ,(tset (cons k 0)) xSetS)))
		(theorem F lpfEnvStays ((M D F V class) (s g h set) (bound a set))
			#"lpm_new D F /\ E. a (yb_at D g ll_env a /\ lpr_env M s a h) -> E. a (yb_at (yb_set D F V) g ll_env a /\ lpr_env M s a h)"
			`(imp (!! eximd a (exp (iand ,(stays (typed 4) 'anl (fst 'anr)) ,(snd 'anr))))))
		(theorem F lpfNames ((M D F V class) (s g k u h set)) #"lpm_names M D s g k F u h -> lpm_names M (yb_set D F V) s g k (ms F) u h"
			(let ((new '(Lsyl lpnFreshNew anr)))
				(with-dummies (a1 a2 a3 a4 a5)
					`(iand (iand
							(Lsyl lpfEnvStays (iand ,new (Lsyl anl anl)))
							,(stays (typed 5) new '(Lsyl anr anl)))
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
						lpfTypedOf))))))
