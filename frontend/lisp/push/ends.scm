# The end of a spine is a call: a list of names has 1 list of values, which are those that wait
(define-library (frontend lisp push ends)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset the)
		(only (frontend lisp source once) grows same-out use-in same-in)
		(only (frontend lisp push intro) close-0)
		(only (frontend lisp push runs) given)
		(prefix (only (frontend lisp push runs) F) frontend/lisp/push/runs:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/ends"))
		(import-unit F frontend/lisp/push/runs:F)
		(theorem F lplSole ((D F class) (x y v w set)) #"((yb_at D x ll_value v /\ yb_at D y ll_value w) /\ lpm_fresh D F) /\ x = y -> v = w"
			(let ((typed (tset '((3 . 0) . v))) (typed2 (tset '((3 . 0) . w))))
				(snd `(xInjD ,(tset '(3 . 0)) xSetS ,(tset '(3 . 0)) xSetS (Lsyl (lpnFreshOne ,typed ,typed2) (iand ,(snd 'anl)
					(iand (sylc xElL (sylc xPairEq anr ,refl) ,(fst (fst 'anl))) ,(snd (fst 'anl)))))))))
		(theorem F lplMoreOf ((D class) (r s y set) (bound z set)) #"A. z (z es. r -> z ec. s) /\ lplStep D r y -> lplStep D s y"
			'(:steps (by decide yb_at (same lptAtC))))
		(theorem F lplMono ((D class)) #"sx_mono (ll_listRule D)" (grows 'lplAt 'lplMoreOf))
		(def F local lplSame ((D F Y X class) (dummy l a b set)) wff #"A. l A. a A. b (Y = pr l a /\ X = pr l b -> lpm_fresh D F -> a = b)")
		(theorem F lplSameC ((D F Y X Z W class)) #"Y = Z /\ X = W -> (lplSame D F Y X <-> lplSame D F Z W)" (proof (by congr)))
		(def F local lplSames ((D F class) (dummy y x set)) class #"relationClass y x (lplSame D F y x)")
		(theorem F lplSamesAt ((D F class) (y x set) (bound l a b set))
			#"pr y x e. lplSames D F <-> A. l A. a A. b (y = pr l a /\ x = pr l b -> lpm_fresh D F -> a = b)" (same-in 'lplSameC))
		(theorem F lplUse ((D F class) (l m a b set))
			#"((pr l a e. loWith seq_univ (ll_listRule D) (lplSames D F) /\ sx_ind (ll_listRule D) (pr m b)) /\ lpm_fresh D F) /\ l = m -> a = b"
			(use-in '(bi1i (!! lplSamesAt l1 a1 b1))
				`(Lsyl loUse (iand ,(fst (fst 'anl)) (mpbird (Lsyl sx_indCong (sylc xPairEq anr ,refl)) ,(snd (fst 'anl)))))
				'(l1 a1 b1) '((La1i xSetS) (La1i xSetS) (La1i xSetS)) '(l1 . a1) '(l1 . b1)
				(λ (p is) (tr (sym (is 'a1)) (tr `(Lmpd ,(downs 5 (snd 'anl)) ,p) (is 'b1))))))
		(theorem F lplTwo ((D F class) (i j y x set) (bound l a b o u set))
			#"(((A. o (o es. i -> o ec. loWith seq_univ (ll_listRule D) (lplSames D F)) /\ lplStep D i y) /\ (A. u (u es. j -> u ec. sxuOf (ll_listRule D)) /\ lplStep D j x)) /\ (y = pr l a /\ x = pr l b)) /\ lpm_fresh D F -> a = b"
			(proof (by decide lplUse lplSole yb_at lpm_fresh)))
		(theorem F lplOnce ((D F Y class)) #"sx_ind (ll_listRule D) Y -> Y e. loWith seq_univ (ll_listRule D) (lplSames D F)"
			`(!! loOnce i j x y o u lplMono (La1i seq_univAt) ,(same-out 'lplAt '(bi2i (!! lplSamesAt l a b)) '(l a b) '(exp (!! lplTwo l a b o u)))))
		(theorem F lplOne ((D F class) (l a b set)) #"(ll_list D l a /\ ll_list D l b) /\ lpm_fresh D F -> a = b"
			`(Lsyl lplUse (iand (anim1 (anim1 lplOnce)) ,refl)))

		# -- The call
		(theorem F lplNoneStep ((D class) (y i set)) #"mz = mz /\ y = pr mz lm_nil -> lplStep D i y" '(:steps (by decide yb_at)))
		(theorem F lplNone ((D class)) #"ll_list D mz lm_nil" `(ax_mp mEqId ,(close-0 'lplAt 'lplNoneStep '(0 0 . 0))))
		(theorem F lpyNilPair ((a set)) #"a = lm_nil /\ lpr_holds a -> mz = u1" (proof (by decide)))
		(theorem F lpyNilProc ((a set)) #"a = lm_nil /\ lp_isProc a -> mz = u1" (proof (by decide)))
		(theorem F lpyNilPlain ((a set)) #"a = lm_nil -> lpr_plain a"
			(let ((no (λ (p) `(sylc absurd (La1i ,(ne 0 1)) ,p))))
				(with-dummies (d1) `(iand (Lsyl inot (exp ,(no 'lpyNilPair))) (exp ,(no 'lpyNilProc))))))
		(theorem F lpyRtC ((A B K class)) #"A = B -> lm_rt (lm_one A) K = lm_rt (lm_one B) K" (proof (by congr)))
		(theorem F lpyEndRun ((Q O M D Y class) (h x n a b set))
			#"(n = mz /\ (a = lm_nil /\ b = lm_nil)) /\ lpuTo Q O Y (lm_ev lm_end h x) -> lpeRun Q O M D Y n a b x"
			(let ((a-is (fst (snd 'anl))) (b-is (snd (snd 'anl))))
				`(iand (mpbird (Lsyl lptListC (iand ,refl (iand ,(fst 'anl) ,a-is))) (La1i lplNone))
					(iand (mpbird (Lsyl lpoValueC (iand ,refl (iand ,refl ,(to b-is a-is)))) (Lsyl lpiPlain (Lsyl lpyNilPlain ,a-is)))
						(mpbird (Lsyl lpuToC (iand ,refl (Lsyl lpyRtC ,b-is))) (Lsyl lpuEnd (iand anr ,refl)))))))
		(def F local lpyIsAp ((P M T Y class) (v w a b u k set)) wff #"T = lm_ap v a u /\ (Y = lm_ap w b k /\ ((lpr_value M v w /\ lpr_value M a b) /\ lpm_cont P M u k))")
		(theorem F lpyIsApC ((P M T Y class) (v w a b u k p q c d e f set))
			#"v = p /\ (w = q /\ (a = c /\ (b = d /\ (u = e /\ k = f)))) -> (lpyIsAp P M T Y v w a b u k <-> lpyIsAp P M T Y p q c d e f)" (proof (by congr)))
		(theorem F lpyAp ((P M class) (t v w a b u k set))
			#"t = lm_ap v a u /\ ((lpr_value M v w /\ lpr_value M a b) /\ lpm_cont P M u k) -> pr t (lm_ap w b k) e. lpm_states P M"
			`(!! opsUse y1 (La1i ,(tset '(2 w b . k))) (mpbid (Lsyl lpkPairC anr) (Lsyl lpjOfAp
				,(foldr (λ (x p) `(!! xPut ,x xSetS ,p))
					`(mpbird (Lsyl lpyIsApC ,(given 6 1)) (iand ,(fst (up 7)) (iand ,(at 7 1) ,(snd (up 7)))))
					'(v1 w1 a1 b1 u1 k1))))))
		(theorem F lpyEnds ((Q O M D Y class) (h x l r c set))
			#"(lpm_waits M D l c x /\ lpuTo Q O Y (lm_ev lm_end h x)) /\ lpg_order l mz r -> lpeEnds Q O M D Y r c"
			`(!! opsUse n1 (La1i ,(tset 0)) (!! opsUse a1 (La1i ,(tset '(0 . 0))) (!! opsUse b1 (La1i ,(tset '(0 . 0)))
				(Lsyl lpeOrder (iand (mpbird (Lsyl lpqOrderC (iand ,refl (iand ,(at 3 1) ,refl))) ,(snd (up 3)))
					(iand ,(fst (fst (up 3))) (Lsyl lpyEndRun (iand (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3))) ,(snd (fst (up 3))))))))))))
		(theorem F lpyCaseEnd ((Q O P M Y class) (d s g k f u h c x l e i r t set))
			#"(((lpm_names M d s g k f u h /\ lpm_cont P M u c) /\ (lpm_waits M d l c x /\ lpuTo Q O Y (lm_ev e h x))) /\ (e = lm_end /\ lpg_order l mz (pr i r))) /\ lpt_apply t d i r k -> lpkMeets Q O P M Y t"
			(let ((names (fst (fst (fst 'anl)))) (cont (snd (fst (fst 'anl)))) (waits (fst (snd (fst 'anl)))) (runs (snd (snd (fst 'anl))))
					(is (fst (snd 'anl))) (order (snd (snd 'anl))))
				(open 'anr
					(list '(k1 v1 a1)
						`(!! opsUse r1 (La1i (xSetP xSetS xSetS))
							,(open `(Lsyl lpyEnds (iand (iand ,(downs 2 waits) (mpbid (Lsyl lpyEvC ,(downs 2 is)) ,(downs 2 runs)))
									(mpbird (Lsyl lpqOrderC (iand ,refl (iand ,refl anr))) ,(downs 2 order))))
								(list '(a2 b2)
									(let ((pair
												`(!! opsUse a3 (La1i ,(tset '(2 v1 . a1)))
													,(tr
														`(Lsyl lplOne (iand (iand ,(fst (at 2 1)) (mpbird (Lsyl lptListC (iand ,refl (iand ,(at 3 1) anr)))
																(Lsyl lplMore (iand ,(fst (snd (fst (at 4 1)))) ,(snd (snd (fst (at 4 1))))))))
															(Lsyl lpfNamesFresh ,(downs 4 names))))
														'anr))))
										(open `(Lsyl (!! lpr_valuePair a4 b4) (iand ,pair ,(fst (snd 'anr))))
											(list '(a4 b4)
												`(Lsyl (lpkMeet ,(tset '(2 a4 b4 . c))) (iand
													(Lsyl lpuRtCall (iand (mpbid (Lsyl lpuToC (iand ,refl (Lsyl lpyRtC ,(fst 'anr)))) ,(snd (snd (at 2 1)))) ,refl))
													(Lsyl lpyAp (iand ,(snd (at 4 1)) (iand ,(snd 'anr)
														(mpbird (Lsyl lpkContC (Lsyl lpoIsOne (iand (Lsyl lpyNamesCont ,(downs 4 names)) ,(fst (fst (at 4 1)))))) ,(downs 4 cont)))))))))))))))))))
