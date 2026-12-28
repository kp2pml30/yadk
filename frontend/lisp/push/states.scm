# Which states of the machine of the meaning a state of the dialect stands for
(define-library (frontend lisp push states)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp push good) F) frontend/lisp/push/good:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/states"))
		(import-unit F frontend/lisp/push/good:F)
		(def F lpm_fresh ((D F class) (dummy x y z set)) wff
			#"pNat F /\ A. x A. y (pr x y e. D -> (pNat x /\ paLT x F) /\ A. z (pr x z e. D -> y = z))")
		(def F lpm_new ((D X class) (dummy y set)) wff #"~ E. y pr X y e. D")
		(def F lpm_names ((M D S G K F U H class) (dummy g set)) wff
			#"(E. g (yb_at D G ll_env g /\ lpr_env M S g H) /\ yb_at D K ll_cont U) /\ lpm_fresh D F")
		(def F lpm_waitsRule ((M D K class) (dummy i y l c x v w set)) class
			(flat #"relationClass i y (y = pr mz (pr lm_kCall K) \/
				E. l E. c E. x E. v E. w ((pr l c e. i /\ (yb_at D x ll_value v /\ lpr_value M v w)) /\ y = pr (pr l x) (pr (lm_kRest w) c)))"))
		(def F lpm_waits ((M D L K C class)) wff #"sx_ind (lpm_waitsRule M D K) (pr L C)")
		(def F lpm_goesOn ((P B D F J class) (dummy v set)) wff
			#"(lpg_block P B (lpg_rest F) J /\ (lpm_new D mz /\ paLT mz F)) /\ A. v (yb_types (ll_resume D v) = lpg_rest F /\ xSet (ll_resume D v))")
		(def F lpm_contRule ((P M class) (dummy i x y a b c d e f g h j k l m s u set)) class
			(flat #"relationClass i y (y = pr mz mz \/
				E. b E. d E. f E. j E. u E. k E. e E. s E. h E. l E. c (((pr u k e. i /\ lpm_goesOn P b d f j) /\
						((lpm_names M d s u1 u2 f u h /\ lpm_waits M d l k c) /\ lpg_spine P M e s u1 u2 f (pr l mz) j)) /\
					y = pr (pr b d) (pr (lm_kArg e h) c)) \/
				E. b E. d E. j E. m E. u E. k E. a E. e E. s E. h (((pr u k e. i /\ lpm_goesOn P b d (Tb1 u1) (lpg_choose mz (Tb1 u1) j m)) /\
						(lpm_names M d s u1 u2 (Tb1 u1) u h /\ (lpg_expr P M a s u1 u2 u4 j /\ lpg_expr P M e s u1 u2 u4 m))) /\
					y = pr (pr b d) (pr (lm_kIf a e h) k)) \/
				E. b E. d E. j E. u E. k E. e E. s E. h (((pr u k e. i /\ lpm_goesOn P b d (Tb1 u1) j) /\
						(lpm_names M d s u1 u2 (Tb1 u1) u h /\ lpg_expr P M e s u1 u2 (Tb1 u1) j)) /\
					y = pr (pr b d) (pr (lm_kSeq e h) k)) \/
				E. u E. k (pr u k e. i /\ y = pr (pr lm_kRun u) (pr lm_kRun k)) \/
				E. f E. g E. u E. k ((pr u k e. i /\ lpr_value M f g) /\ y = pr (pr (lm_kThen f) u) (pr (lm_kThen g) k)) \/
				E. b E. d E. j E. u E. k E. x E. e E. s E. h (((pr u k e. i /\ lpm_goesOn P b d (Tb1 u1) (yb_let (Tb1 u1) (ll_bind u1 mz) j)) /\
						(lpm_names M d s u1 u2 (Tb1 u1) u h /\ lpg_expr P M e (lpr_args (lm_qArg x lm_qEnd) s) (Tb1 u1) u2 u4 j)) /\
					y = pr (pr b d) (pr (lm_kArg lm_end h) (pr (lm_kRest (lm_clo (lm_qArg x lm_qEnd) e mz h)) (pr lm_kCall k)))))"))
		(def F lpm_cont ((P M U K class)) wff #"sx_ind (lpm_contRule P M) (pr U K)")
		(def F lpm_does ((P M D J T class) (dummy e s g k f u h c l w set)) wff
			(flat #"E. e E. s E. g E. k E. f E. u E. h E. c ((lpm_names M D s g k f u h /\ lpm_cont P M u c) /\
				(lpg_expr P M e s g k f J /\ T = lm_ev e h c \/
					E. l E. w ((lpm_waits M D l c w /\ lpg_spine P M e s g k f l J) /\ T = lm_ev e h w)))"))
		(def F lpm_chosen ((P M D V J K T class)) wff #"V = lm_false /\ lpm_does P M D K T \/ ~ V = lm_false /\ lpm_does P M D J T")
		(def F lpm_cut ((P M U T class) (dummy b d j v set)) wff
			#"E. b E. d E. j (U = pr b d /\ (lpm_goesOn P b d (Tb1 u1) j /\ A. v lpm_does P M (ll_resume d v) j T))")
		(def F lpm_lost ((P M D J T class) (dummy k f u v b set)) wff
			(flat #"E. k E. f E. u E. v (J = ll_return k f /\
				(((yb_at D k ll_cont u /\ A. b (yb_at D k ll_cont b -> b = u)) /\ yb_at D f ll_value v) /\ lpm_cut P M u T))"))
		(def F lpm_states ((P M class) (dummy x y d j k f v z w a c u b o set)) class
			(flat #"relationClass x y (E. d E. j (x = ll_run d j /\ lpm_does P M d j y) \/
				E. d E. k E. f E. u E. v E. w E. c (x = ll_run d (ll_return k f) /\ (((yb_at d k ll_cont u /\ A. b (yb_at d k ll_cont b -> b = u)) /\
					(yb_at d f ll_value v /\ A. b (yb_at d f ll_value b -> b = v))) /\ (y = lm_rt (lm_one w) c /\ (lpr_value M v w /\ lpm_cont P M u c)))) \/
				E. d E. z E. f E. j E. k E. v (x = ll_run d (lpg_choose z f j k) /\ ((yb_at d z ll_value v /\ A. b (yb_at d z ll_value b -> b = v)) /\
					A. w lpm_chosen P M (yb_set d f (pr (yb_bv u1) w)) v j k y)) \/
				E. d E. z E. j E. k E. v (x = ll_run d (yb_branch z k j) /\ ((yb_at d z (yb_bv u1) v /\ A. w (yb_at d z (yb_bv u1) w -> w = v)) /\
					((v = u1 /\ lpm_does P M d k y) \/ (v = mz /\ lpm_does P M d j y)))) \/
				E. v E. w E. u E. k (x = lm_rt (lm_one v) u /\ (y = lm_rt (lm_one w) k /\ (lpr_value M v w /\ lpm_cont P M u k))) \/
				E. v E. w E. a E. b E. u E. k (x = lm_ap v a u /\ (y = lm_ap w b k /\ ((lpr_value M v w /\ lpr_value M a b) /\ lpm_cont P M u k))) \/
				x = mz /\ y = mz \/
				E. d E. f E. o E. j (x = ll_run d (yb_let f o j) /\ (E. v ll_op P d o v /\
					A. v (ll_op P d o v -> lpm_does P M (yb_set d f v) j y \/ lpm_lost P M (yb_set d f v) j y))) \/
				E. d E. j (x = ll_run d j /\ lpm_lost P M d j y) \/
				E. v E. u (x = lm_rt (lm_one v) u /\ lpm_cut P M u y))"))))
