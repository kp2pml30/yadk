# Any step of the dialect that is no error, from any state that is related
(define-library (frontend lisp push match)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset the)
		(prefix (only (frontend lisp push applies) F) frontend/lisp/push/applies:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/match"))
		(import-unit F frontend/lisp/push/applies:F)
		# -- A body
		(def F local lqtExprs ((P M D J T class) (dummy e s g k f u h c set)) wff
			#"E. e E. s E. g E. k E. f E. u E. h E. c ((lpm_names M D s g k f u h /\ lpm_cont P M u c) /\ (lpg_expr P M e s g k f J /\ T = lm_ev e h c))")
		(def F local lqtSpines ((P M D J T class) (dummy e s g k f u h c l w set)) wff
			(str #"E. e E. s E. g E. k E. f E. u E. h E. c E. l E. w ((lpm_names M D s g k f u h /\ lpm_cont P M u c) /\ "
				#"((lpm_waits M D l c w /\ lpg_spine P M e s g k f l J) /\ T = lm_ev e h w))"))
		(theorem F lqtDoes ((P M class) (d j t set)) #"lpm_does P M d j t -> lqtExprs P M d j t \/ lqtSpines P M d j t"
			(proof (by decide lpm_names lpm_cont lpm_waits lpg_spine lpg_expr (same lpcNamesC lpcContC lpcWaitsC lpcSpineC lpoExprC))))
		(theorem F lqtRun ((Q O P M class) (x y e t set)) #"lpjRun P M x y /\ ll_go Q O P x e t -> e = mz /\ lpkMeets Q O P M y t"
			(open 'anl
				(list '(d0 j0)
					(let ((runs `(iand ,(fst (at 2 1)) ,(snd (up 2)))) (here `(Lsyl (!! lpxAll s2 xSetS) ,(snd (snd 'anr)))))
						(open '(Lsyl lqtDoes (Lsyl anr anr))
							(list '(e1 s1 g1 k1 f1 u0 h1 c1)
								`(Lsyl lpzExpr (iand (iand (iand ,(fst 'anr) ,here) ,(fst (snd 'anr))) ,runs)))
							(list '(e1 s1 g1 k1 f1 u0 h1 c1 l1 w1)
								`(Lsyl lpzSpine (iand (iand (iand ,(fst 'anr) (iand ,(fst (fst (snd 'anr))) ,here)) ,(snd (fst (snd 'anr)))) ,runs))))))))

		# -- All forms
		(theorem F lqtSilent ((Q O P M Y T E class)) #"E = mz /\ lpkMeets Q O P M Y T -> lqsMatch Q O P M Y E T" 'orl)
		(theorem F lqtStep ((P M class) (x y e t set))
			#"((lpg_only P /\ lpg_lambdas P M) /\ pr x y e. lpm_states P M) /\ ll_go lp_table lp_operations P x e t -> lqsMatch lp_table lp_operations P M y e t"
			(let* ((form (λ (lemma) (λ (d) `(Lsyl lqtSilent (Lsyl ,lemma (iand anr ,(snd (up d))))))))
					(cases (list (form 'lqtRun) (form 'lpxReturn) (form 'lpxChoose) (form 'lpxBranch)
							(λ (d) `(Lsyl lqsRt (iand (iand ,(fst (fst (fst (up d)))) anr) ,(snd (up d)))))
							(λ (d) `(Lsyl lqsAp (iand (iand ,(fst (fst (up d))) anr) ,(snd (up d)))))
							(λ (d) `(sylc absurd (La1i ,(ne 0 1)) (Lsyl lptEnd (iand ,(fst 'anr) ,(snd (up d))))))
							(form 'lpxBefore) (form 'lpxLost)
							(λ (d) `(Lsyl lqtSilent (Lsyl lpxCut (iand (iand ,(fst (fst (fst (up d)))) anr) ,(snd (up d)))))))))
				(split (fold cons 1 (iota 2 1 11)) `(Lsyl lpjCases ,(snd 'anl)) (λ (i p d) ((list-ref cases (- i 1)) d)))))))
