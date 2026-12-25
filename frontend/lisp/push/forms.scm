# The 10 forms of a state of the dialect, each with the state of the meaning
(define-library (frontend lisp push forms)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp push rets) F) frontend/lisp/push/rets:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/forms"))
		(import-unit F frontend/lisp/push/rets:F)
		(def F local lpjRun ((P M X Y class) (dummy d j set)) wff #"E. d E. j (X = ll_run d j /\ lpm_does P M d j Y)")
		(def F local lpjReturn ((P M X Y class) (dummy d k f u v w c b set)) wff
			(flat #"E. d E. k E. f E. u E. v E. w E. c (X = ll_run d (ll_return k f) /\ (((yb_at d k ll_cont u /\ A. b (yb_at d k ll_cont b -> b = u)) /\
				(yb_at d f ll_value v /\ A. b (yb_at d f ll_value b -> b = v))) /\ (Y = lm_rt (lm_one w) c /\ (lpr_value M v w /\ lpm_cont P M u c))))"))
		(def F local lpjChoose ((P M X Y class) (dummy d z f j k v w b set)) wff
			(flat #"E. d E. z E. f E. j E. k E. v (X = ll_run d (lpg_choose z f j k) /\ ((yb_at d z ll_value v /\ A. b (yb_at d z ll_value b -> b = v)) /\
				A. w lpm_chosen P M (yb_set d f (pr (yb_bv u1) w)) v j k Y))"))
		(def F local lpjBranch ((P M X Y class) (dummy d z j k v w set)) wff
			(flat #"E. d E. z E. j E. k E. v (X = ll_run d (yb_branch z k j) /\ ((yb_at d z (yb_bv u1) v /\ A. w (yb_at d z (yb_bv u1) w -> w = v)) /\
				((v = u1 /\ lpm_does P M d k Y) \/ (v = mz /\ lpm_does P M d j Y))))"))
		(def F local lpjRt ((P M X Y class) (dummy v w u k set)) wff
			#"E. v E. w E. u E. k (X = lm_rt (lm_one v) u /\ (Y = lm_rt (lm_one w) k /\ (lpr_value M v w /\ lpm_cont P M u k)))")
		(def F local lpjAp ((P M X Y class) (dummy v w a b u k set)) wff
			#"E. v E. w E. a E. b E. u E. k (X = lm_ap v a u /\ (Y = lm_ap w b k /\ ((lpr_value M v w /\ lpr_value M a b) /\ lpm_cont P M u k)))")
		(def F local lpjEnd ((X Y class)) wff #"X = mz /\ Y = mz")
		(def F local lpjBefore ((P M X Y class) (dummy d f o j v set)) wff
			(flat #"E. d E. f E. o E. j (X = ll_run d (yb_let f o j) /\ (E. v ll_op P d o v /\
				A. v (ll_op P d o v -> lpm_does P M (yb_set d f v) j Y \/ lpm_lost P M (yb_set d f v) j Y)))"))
		(def F local lpjLost ((P M X Y class) (dummy d j set)) wff #"E. d E. j (X = ll_run d j /\ lpm_lost P M d j Y)")
		(def F local lpjCut ((P M X Y class) (dummy v u set)) wff #"E. v E. u (X = lm_rt (lm_one v) u /\ lpm_cut P M u Y)")
		(def F local lpjIs ((P M X Y class)) wff
			(str #"lpjRun P M X Y \/ lpjReturn P M X Y \/ lpjChoose P M X Y \/ lpjBranch P M X Y \/ lpjRt P M X Y \/ lpjAp P M X Y \/ lpjEnd X Y \/ "
				#"lpjBefore P M X Y \/ lpjLost P M X Y \/ lpjCut P M X Y"))
		(theorem F lpjIsC ((P M X Y V W class)) #"X = V /\ Y = W -> (lpjIs P M X Y <-> lpjIs P M V W)" (proof (by congr)))
		(theorem F lpjAt ((P M class) (x y set)) #"iterEdge x y (lpm_states P M) <-> lpjIs P M x y"
			(with-dummies (d1 d2 d3 d4 d5 d6 d7 d8 d9 e1 e2 e3)
				`(!! relationAt x1 y1 @ exp @ Lsyl lpjIsC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		# the related state of each form: lpjOfRun and so on
		(define F
			(fold
				(λ (u form)
					(lets ((i (car form)) (name (cdr form)))
						(add-theorem u (string->symbol (str "lpjOf" name)) '((P M class) (x y set))
							(str "lpj" name (if (= i 7) " x y" " P M x y") " -> pr x y e. lpm_states P M")
							`(Lsyl (bi1i xEdge) (Lsyl (bi2i lpjAt)
								,(let loop ((n 10)) (if (= n 1) 'Lid (if (= n i) '(orrd Lid) `(orld ,(loop (- n 1)))))))))))
				F (zip cons (iota 1 1 11) '(Run Return Choose Branch Rt Ap End Before Lost Cut))))
		(theorem F lpjCases ((P M class) (x y set)) #"pr x y e. lpm_states P M -> lpjIs P M x y" '(Lsyl (bi1i lpjAt) (bi2i xEdge)))))
