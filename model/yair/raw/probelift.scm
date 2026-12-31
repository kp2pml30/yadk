(define-library (model yair raw probelift)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw probechange) F) model/yair/raw/probechange:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/probelift"))
		(import-unit F model/yair/raw/probechange:F)
		# W has the actions before the step, v those of its target u
		(def F local yc_probe ((P T M W N class) (u v k set)) wff
			#"ym_wf P T M ∧ yc_shape W N ∧ yq_target u v k")
		(theorem F yc_probe_def ((P T M W N class) (u v k set))
			#"yc_probe P T M W N u v k ↔ ym_wf P T M ∧ yc_shape W N ∧ yq_target u v k" 'Lbiid)
		(theorem F yc_probe_wf ((P T M W N class) (u v k set))
			#"yc_probe P T M W N u v k → ym_wf P T M" 'anll)
		(theorem F yc_probe_shape ((P T M W N class) (u v k set))
			#"yc_probe P T M W N u v k → yc_shape W N" 'anlr)
		(theorem F yc_probe_target ((P T M W N class) (u v k set))
			#"yc_probe P T M W N u v k → yq_target u v k" 'anr)
		(theorem F yc_probe_seq ((P T M W N class) (u v k set))
			#"yc_probe P T M W N u v k → seq_of W N seq_univ" '(Lsyl yc_shape_seq yc_probe_shape))
		# The alternative keeps the witnesses, guards and choice of case around the target
		(theorem F yc_probe_ex ((bound x a set) (H wff) (A (wff x)) (B (wff x a)) (D (wff a)) (h #"H → A → ∃ a (B ∧ D)"))
			#"H → ∃ x A → ∃ a ((∃ x B) ∧ D)"
			'(syl6 (!! eximi a (iand (!! eximi x anl) (!! eex x anr)))
				(syl6 (!! excom x a) (!! eximd x h))))
		(theorem F yc_probe_or ((bound a set) (H A C wff) (B E D (wff a)) (h #"H → A → ∃ a (B ∧ D)") (j #"H → C → ∃ a (E ∧ D)"))
			#"H → A ∨ C → ∃ a ((B ∨ E) ∧ D)"
			'(eord (syl6 (!! eximi a (iand (orld anl) anr)) h) (syl6 (!! eximi a (iand (orrd anl) anr)) j)))
		(theorem F yc_probe_and ((bound a set) (H G A wff) (B D (wff a)) (h #"H → A → ∃ a (B ∧ D)"))
			#"H → G ∧ A → ∃ a ((G ∧ B) ∧ D)"
			'(exp (sylc (!! eximd a (exp (iand (iand anl anrl) anrr))) anrl (sylc h anl anrr))))
		(theorem F yc_probe_same ((bound a set) (H wff) (M W N S class) (u v k set) (h #"H → u = S → yc_alternate M W N v k u"))
			#"H → u = S → ∃ a (a = S ∧ yc_alternate M W N v k a)"
			(proof
				(p #"H ∧ u = S → u = S ∧ yc_alternate M W N v k u" (iand anr (imp h)))
				(q #"H ∧ u = S → ∃ a (a = S ∧ yc_alternate M W N v k a)" (by exi p u))
				(exp q)))
	))
