# A call of a lambda: both machines are at its body, with environments that are related
(define-library (frontend lisp push calls)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset the)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp push values) last-step by)
		(only (frontend lisp push runs) given)
		(prefix (only (frontend lisp push args) F) frontend/lisp/push/args:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/calls"))
		(import-unit F frontend/lisp/push/args:F)
		# -- What a closure is in the meaning
		(def F local lqcSingle ((M N B R G W class) (dummy q e s h set)) wff
			#"E. q E. e E. s E. h ((lpr_only M B (lpr_lambda N q e s) /\ lpr_env M s G h) /\ (R = mz /\ W = lm_clo q e mz h))")
		(def F local lqcGroup ((M N B R G W class) (dummy q e t s h set)) wff
			(str #"E. q E. e E. t E. s E. h ((lpr_only M B (lpr_lambda N q e (lpr_group R t s)) /\ lpr_env M s G h) /\ "
				#"(~ R = mz /\ W = lm_clo q e t h))"))
		(theorem F lqcOutStep ((M class) (v w n b r g set) (bound i u z set))
			(last-step "v = lm_clo n b r g" #"lqcSingle M n b r g w \/ lqcGroup M n b r g w")
			(proof (by decide lpr_only lpr_plain lm_binds (through lprPlainClo) (same lpiOnlyC))))
		(theorem F lqcOut ((M class) (v w n b r g set)) #"v = lm_clo n b r g /\ lpr_value M v w -> lqcSingle M n b r g w \/ lqcGroup M n b r g w"
			(by 'lqcOutStep))
		# H is the environment of the body but for the arguments, for the scope of the lambda, which may be in a group
		(def F local lqcBody ((M N B H W class) (dummy q e t s h j set)) wff
			#"E. q E. e E. t E. s E. h E. j ((lpr_only M B (lpr_lambda N q e s) /\ lpr_env M s H j) /\ (W = lm_clo q e t h /\ j = lm_recEnv t h))")
		(define (parts q e t s h j)
			(str "(lpr_only M B (lpr_lambda N " q " " e " " s ") /\\ lpr_env M " s " H " j ") /\\ (W = lm_clo " q " " e " " t " " h " /\\ " j " = lm_recEnv " t " " h ")"))
		(theorem F lqcPartsC ((M N B H W class) (q e t s h j a b c d f g set))
			(str #"a = q /\ (b = e /\ (c = t /\ (d = s /\ (f = h /\ g = j)))) -> (" (parts "a" "b" "c" "d" "f" "g") " <-> " (parts "q" "e" "t" "s" "h" "j") ")")
			(proof (by congr)))
		(theorem F lqcPut ((M N B H W class) (q e t s h j set)) (str (parts "q" "e" "t" "s" "h" "j") " -> lqcBody M N B H W")
			(foldr (λ (x p) `(!! xPut ,x xSetS ,p)) `(mpbird (Lsyl lqcPartsC ,(given 6 1)) ,(up 6)) '(q1 e1 t1 s1 h1 j1)))
		(define (lambda-is s) `(Lsyl lpiOnlyC (iand ,refl (iand ,refl (sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,refl ,s)))))))
		(theorem F lqcWithin ((M class) (v w n b r g h set)) #"(v = lm_clo n b r g /\ lpr_value M v w) /\ ll_within r g h -> lqcBody M n b h w"
			(open '(Lsyl lqcOut anl)
				(list '(q0 e0 s0 h0)
					(cases* (snd (up 1))
						`(!! opsUse t1 (La1i ,(tset 0)) (Lsyl lqcPut (iand
							(iand ,(fst (fst (at 3 1))) (mpbird (Lsyl lpoEnvC (iand ,refl (iand ,refl (iand ,(snd (at 3 2)) ,refl)))) ,(snd (fst (at 3 1)))))
							(iand
								,(tr (snd (snd (at 3 1))) `(sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,(sym 'anr) ,refl))))
								,(tr (sym `(Lsyl lqrEnv ,(snd (fst (at 3 1))))) `(Lsyl ldRecEnvC (iand ,(sym 'anr) ,refl)))))))
						`(sylc absurd ,(fst 'anr) ,(fst (snd (at 2 1))))))
				(list '(q2 e2 t2 s2 h2)
					(cases* (snd (up 1))
						`(sylc absurd ,(fst (snd (at 2 1))) ,(fst 'anr))
						`(!! opsUse j1 (La1i lpbSet) (!! opsUse s1 (La1i ,(tset '((1 r . t2) . s2))) (Lsyl lqcPut (iand
							(iand (mpbird ,(lambda-is 'anr) ,(fst (fst (at 4 1))))
								(mpbird (Lsyl lpoEnvC (iand ,refl (iand anr (iand ,(snd (at 4 2)) ,refl)))) (Lsyl lpiGroup (iand ,(at 4 3) ,(snd (fst (at 4 1)))))))
							(iand ,(snd (snd (at 4 1))) ,(at 4 3))))))))))

		# -- The names of the body
		(theorem F lqcFreshC ((D F G class)) #"F = G -> (lpm_fresh D F <-> lpm_fresh D G)" (proof (by congr)))
		(theorem F lqcFreshNone () #"lpm_fresh mz mz"
			(let ((none `(sylc absurd (La1i ,(ne 0 1)) (Lsyl xNone (iand ,refl anr)))))
				`(ax_mp tru (!! lpnFreshIn x y z (La1i pZeroNat) ,none ,none))))
		(theorem F lqcFreshOne ((V class)) #"lpm_fresh (yb_set mz mz V) u1" `(ax_mp (ax_mp lqcFreshNone lpnFreshSet) (bi1i (ax_mp ,(suc 0) lqcFreshC))))
		(theorem F lqcFresh ((V W class)) #"lpm_fresh (yb_set (yb_set mz mz V) u1 W) u2" `(ax_mp (ax_mp lqcFreshOne lpnFreshSet) (bi1i (ax_mp ,(suc 1) lqcFreshC))))
		(theorem F lqcEntry ((M class) (s g u h set)) #"lpr_env M s g h -> lpm_names M (ll_entry g u) s mz u1 u2 u h"
			`(iand (iand
					(!! xPut g1 xSetS (iand
						(Lsyl (lpnStays ,(tset 0) ,(tset '((4 . 0) . g1))) (iand (La1i (ax_mp lqcFreshOne lpnFreshNew))
							(sylc xElL (sylc xPairEq ,refl (sylc xPairEq ,refl ,(sym 'anr))) (La1i (lpnHere ,(tset 0) ,(tset '((4 . 0) . g)))))))
						(mpbird (Lsyl lpoEnvC (iand ,refl (iand ,refl (iand anr ,refl)))) anl)))
					(La1i (lpnHere ,(tset 1) ,(tset '((5 . 0) . u)))))
				(La1i lqcFresh)))
		(theorem F lqcDoes ((P M D J t class) (s u h k e set))
			#"(lpm_names M D s mz u1 u2 u h /\ lpm_cont P M u k) /\ (lpg_expr P M e s mz u1 u2 J /\ t = lm_ev e h k) -> lpm_does P M D J t"
			'(:steps (by decide lpm_names lpm_cont lpm_waits lpg_spine lpg_expr (same lpcNamesC lpcContC lpcWaitsC lpcSpineC lpoExprC))))
		(theorem F lqcEntersSame ((P D class) (b j k set) (hd #"xSet D")) #"lpg_only P /\ (ll_enters P b D j /\ ll_enters P b D k) -> j = k"
			(let ((typed (λ (p) `(sylc xElL (sylc xPairEq ,refl (sylc xPairEq ,(sym 'anr) ,refl)) ,p))))
				`(!! opsUse t1 (La1i (lpaTypesSet hd)) (Lmpd (iand ,(typed (snd (fst (snd (up 1))))) ,(typed (snd (snd (snd (up 1)))))) (Lsyl lpaBodySets ,(fst (up 1)))))))

		# -- The call
		(def F local lqcTakes ((Q N C G class) (dummy h set)) wff #"E. h lm_binds Q C G h")
		(def F local lqcAr ((Q N A G class)) wff #"ll_drop A N lm_nil <-> lqcTakes Q N A G")
		(theorem F lqcArC ((Q N A B G H class)) #"A = B /\ G = H -> (lqcAr Q N A G <-> lqcAr Q N B H)" (proof (by congr)))
		(theorem F lqcArity ((Q N class) (a g set)) #"lpg_arity Q N -> lqcAr Q N a g" (use-all '(a1 g1) '(a g) 'lqcArC))
		(def F local lqcGoodBody ((P M B E S class) (dummy j set)) wff #"E. j (lpg_block P B lpd_body j /\ lpg_expr P M E S mz u1 u2 j)")
		(theorem F lqcGood ((P M class) (b n q e s set)) #"lpg_lambdas P M /\ lpr_only M b (lpr_lambda n q e s) -> lpg_arity q n /\ lqcGoodBody P M b e (lpr_args q s)"
			'lpoGoodAt)
		(theorem F lqcEntryC ((G H K class)) #"G = H -> ll_entry G K = ll_entry H K" (proof (by congr)))
		(define closure (str #"(lpg_only P /\ lpg_lambdas P M) /\ (((v = lm_clo n b r g /\ lpr_value M v w) /\ lpr_value M a c) /\ lpm_cont P M u k)"))
		(theorem F lqcCall ((Q O P M class) (v w n b r g a c u k t set))
			(str closure #" /\ lpt_enter P t n b r g a u -> lpkMeets Q O P M (lm_ap w c k) t")
			(let* ((held (snd 'anl)) (value (fst (fst held))) (args (snd (fst held))) (cont (snd held)))
				(open 'anr
					(list '(h1 j1)
						(open `(Lsyl lqcWithin (iand ,(down value) ,(snd (fst 'anr))))
							(list '(q2 e2 t2 s2 h2 j2)
								(let ((good `(Lsyl lqcGood (iand ,(snd (fst (fst (up 2)))) ,(fst (fst 'anr))))))
									(open `(mpbid (Lsyl lqcArity ,(fst good)) (mpbid (Lsyl lqaSame ,(downs 2 args)) ,(fst (fst (at 2 1)))))
										(list '(h3)
											(open (down (snd good))
												(list '(j3)
													(let ((to '(0 e2 h3 . k))
															(entry `(smSetSet (smSetSet ,(tset 0) ,(tset '(0 (4 . 0) . g3))) ,(tset '(1 (5 . 0) . u))))
															(entry-is `(Lsyl lqcEntryC ,(sym (at 6 5)))))
														`(!! opsUse g3 (La1i ,(tset '(2 (0 . a) . h1))) (!! opsUse s3 (La1i ,(tset '((0 . q2) . s2)))
															(mpbird (Lsyl lpkMeetsC (sylc xPairEq ,refl (sylc xPairEq ,(fst (snd (at 6 2))) ,refl)))
																(Lsyl (lpkMeet ,(tset to)) (iand
																	(Lsyl lpuClo (iand (La1i (lpkHere ,(tset '(2 (3 (q2 . e2) t2 . h2) c . k)))) (iand ,(snd (snd (at 6 2))) ,(at 6 3))))
																	(Lsyl (lpkRunTo ,entry xSetS ,(tset to)) (iand
																		,(tr (snd (snd (at 6 1))) `(sylc xPairEq ,refl (sylc xPairEq ,entry-is
																			(Lsyl (lqcEntersSame ,entry) (iand ,(fst (fst (fst (up 6)))) (iand
																				(mpbid (Lsyl lptEntersC (iand ,refl (iand ,refl (iand ,entry-is ,refl)))) ,(fst (snd (at 6 1))))
																				(Lsyl (lpoEnters xSetS xSetS) ,(fst (at 6 4)))))))))
																		(Lsyl lqcDoes (iand
																			(iand
																				(Lsyl lqcEntry (mpbird (Lsyl lpoEnvC (iand ,refl (iand ,(at 6 6) (iand ,(at 6 5) ,refl))))
																					(Lsyl lpiArgs (iand (iand ,(downs 6 args) ,(snd (fst (at 6 2)))) ,(at 6 3)))))
																				,(downs 6 cont))
																			(iand (mpbird (Lsyl lpoExprC (iand ,refl (iand ,(at 6 6) (iand ,refl (iand ,refl (iand ,refl ,refl)))))) ,(snd (at 6 4)))
																				,refl))))))))))))))))))))))))
