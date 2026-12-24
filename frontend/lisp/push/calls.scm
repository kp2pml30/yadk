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
		(def F local lqcCan ((Q N A G class) (dummy h c set)) wff #"E. h lm_binds Q A G h -> E. c ll_takes A N c")
		(theorem F lqcCanC ((Q N A B G H class)) #"A = B /\ G = H -> (lqcCan Q N A G <-> lqcCan Q N B H)" (proof (by congr)))
		(def F local lqcCans ((Q N class) (dummy a g set)) wff #"A. a A. g lqcCan Q N a g")
		(theorem F lqcCansOf ((Q N T class)) #"lpg_takes Q N T -> lqcCans Q N" (with-dummies (a1 g1 h1 c1) 'anl))
		(theorem F lqcCansAt ((Q N class) (a g set)) #"lqcCans Q N -> lqcCan Q N a g" (use-all '(a1 g1) '(a g) 'lqcCanC))
		(theorem F lqcCanAll ((Q N T class) (a g set)) #"lpg_takes Q N T -> lqcCan Q N a g" '(Lsyl lqcCansAt lqcCansOf))
		(theorem F lqcCanCall ((Q N T class) (a g h set) (bound c set)) #"lpg_takes Q N T /\ lm_binds Q a g h -> E. c ll_takes a N c"
			`(Lmpd (!! xPut h1 xSetS (mpbird (Lsyl lpiBindsC (iand ,refl (iand ,refl (iand ,refl anr)))) ,(snd 'anl))) (Lsyl lqcCanAll anl)))
		(def F local lqcBinds ((Q T A C G class) (dummy h set)) wff #"E. h (lm_binds Q A G h /\ lm_binds T C G h)")
		(def F local lqcSame ((Q N T A C G class)) wff #"ll_takes A N C -> lqcBinds Q T A C G")
		(theorem F lqcSameC ((Q N T A B C D G H class)) #"A = B /\ (C = D /\ G = H) -> (lqcSame Q N T A C G <-> lqcSame Q N T B D H)" (proof (by congr)))
		(def F local lqcSames ((Q N T class) (dummy a c g set)) wff #"A. a A. c A. g lqcSame Q N T a c g")
		(theorem F lqcSamesOf ((Q N T class)) #"lpg_takes Q N T -> lqcSames Q N T" (with-dummies (a1 g1 h1 c1) 'anr))
		(theorem F lqcSamesAt ((Q N T class) (a c g set)) #"lqcSames Q N T -> lqcSame Q N T a c g" (use-all '(a1 c1 g1) '(a c g) 'lqcSameC))
		(theorem F lqcSameAll ((Q N T class) (a c g set)) #"lpg_takes Q N T /\ ll_takes a N c -> lqcBinds Q T a c g" '(imp (Lsyl lqcSamesAt lqcSamesOf)))
		(theorem F lqcGood ((P M class) (b n q e s set) (bound t j set))
			#"lpg_lambdas P M /\ lpr_only M b (lpr_lambda n q e s) -> E. t E. j (lpg_takes q n t /\ (lpg_block P b lpd_body j /\ lpg_expr P M e (lpr_args t s) mz u1 u2 j))"
			'lpoGoodAt)
		(theorem F lqcEntryC ((G H K class)) #"G = H -> ll_entry G K = ll_entry H K" (proof (by congr)))
		(define closure (str #"(lpg_only P /\ lpg_lambdas P M) /\ (((v = lm_clo n b r g /\ lpr_value M v w) /\ lpr_value M a c) /\ lpm_cont P M u k)"))
		(theorem F lqcCall ((Q O P M class) (v w n b r g a c u k t set))
			(str closure #" /\ lpt_enter P t n b r g a u -> lpkMeets Q O P M (lm_ap w c k) t")
			(let* ((held (snd 'anl)) (value (fst (fst held))) (args (snd (fst held))) (cont (snd held)))
				(open 'anr
					(list '(c1 h1 j1)
						(open `(Lsyl lqcWithin (iand ,(down value) ,(snd (fst 'anr))))
							(list '(q2 e2 t2 s2 h2 j2)
								(open `(Lsyl (!! lqcGood p2 j3) (iand ,(snd (fst (fst (up 2)))) ,(fst (fst 'anr))))
									(list '(p2 j3)
										(open `(Lsyl lqaTakesOn (iand ,(fst (fst (at 3 1))) ,(downs 3 args)))
											(list '(d2)
												(open `(Lsyl lqcSameAll (iand ,(fst (at 4 3)) ,(fst 'anr)))
													(list '(h3)
														(let ((to '(0 e2 h3 . k))
																(entry `(smSetSet (smSetSet ,(tset 0) ,(tset '(0 (4 . 0) . g3))) ,(tset '(1 (5 . 0) . u))))
																(entry-is `(Lsyl lqcEntryC ,(sym (at 7 6)))))
															`(!! opsUse g3 (La1i ,(tset '(2 (0 . c1) . h1))) (!! opsUse s3 (La1i ,(tset '((0 . p2) . s2)))
																(mpbird (Lsyl lpkMeetsC (sylc xPairEq ,refl (sylc xPairEq ,(fst (snd (at 7 2))) ,refl)))
																	(Lsyl (lpkMeet ,(tset to)) (iand
																		(Lsyl lpuClo (iand (La1i (lpkHere ,(tset '(2 (3 (q2 . e2) t2 . h2) c . k)))) (iand ,(snd (snd (at 7 2))) ,(fst (at 7 5)))))
																		(Lsyl (lpkRunTo ,entry xSetS ,(tset to)) (iand
																			,(tr (snd (snd (at 7 1))) `(sylc xPairEq ,refl (sylc xPairEq ,entry-is
																				(Lsyl (lqcEntersSame ,entry) (iand ,(fst (fst (fst (up 7)))) (iand
																					(mpbid (Lsyl lptEntersC (iand ,refl (iand ,refl (iand ,entry-is ,refl)))) ,(fst (snd (at 7 1))))
																					(Lsyl (lpoEnters xSetS xSetS) ,(fst (snd (at 7 3))))))))))
																			(Lsyl lqcDoes (iand
																				(iand
																					(Lsyl lqcEntry (mpbird (Lsyl lpoEnvC (iand ,refl (iand ,(at 7 7) (iand ,(at 7 6) ,refl))))
																						(Lsyl lpiArgs (iand (iand ,(snd (at 7 4)) ,(snd (fst (at 7 2)))) ,(snd (at 7 5))))))
																					,(downs 7 cont))
																				(iand (mpbird (Lsyl lpoExprC (iand ,refl (iand ,(at 7 7) (iand ,refl (iand ,refl (iand ,refl ,refl)))))) ,(snd (snd (at 7 3))))
																					,refl)))))))))))))))))))))))))
