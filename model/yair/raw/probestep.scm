(define-library (model yair raw probestep)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw probecases) F) model/yair/raw/probecases:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/probestep"))
		(import-unit F model/yair/raw/probecases:F)
		# The alternate step starts at the same state and the same cut in the actions
		(theorem F yc_probe_step ((P T L M R class) (s w n u v k set) (bound a set))
			#"ym_wf P T M → yq_target s w n → yq_target u v k → yc_shape w n → related (ym_step P L R) s u → ∃ a (related (ym_step P L R) s a ∧ yc_alternate M w n v k a)"
			(proof
				(src #"related (ym_step P L R) s u ↔ ∃ g ∃ d ∃ c ∃ e ∃ t ∃ i ∃ l (s = ym_state g d c e t i l ∧ q_cases P L R g d c e t i l u)" (!! yq_raw_step_is g d c e t i l))
				(dst #"related (ym_step P L R) s a ↔ ∃ g ∃ d ∃ c ∃ e ∃ t ∃ i ∃ l (s = ym_state g d c e t i l ∧ q_cases P L R g d c e t i l a)" (!! yq_raw_step_is g d c e t i l))
				(align #"yq_target s w n → s = ym_state g d c e t i l → t = w ∧ i = n" (yq_target_align set_is_set))
				(shape #"t = w ∧ i = n → (yc_shape t i ↔ yc_shape w n)" (by congr))
				(ctx #"yc_probe P T M t i u v k ↔ ym_wf P T M ∧ yc_shape t i ∧ yq_target u v k" yc_probe_def)
				(go #"yc_probe P T M t i u v k → s = ym_state g d c e t i l ∧ q_cases P L R g d c e t i l u → ∃ a ((s = ym_state g d c e t i l ∧ q_cases P L R g d c e t i l a) ∧ yc_alternate M t i v k a)" (!! yc_probe_and a (!! yc_probe_cases a)))
				(move #"t = w ∧ i = n → ∃ a ((s = ym_state g d c e t i l ∧ q_cases P L R g d c e t i l a) ∧ yc_alternate M t i v k a) → ∃ a ((s = ym_state g d c e t i l ∧ q_cases P L R g d c e t i l a) ∧ yc_alternate M w n v k a)" (!! eximd a (anim2d (bi1d yc_alternate_congr))))
				(one #"ym_wf P T M ∧ yq_target s w n ∧ yq_target u v k ∧ yc_shape w n → s = ym_state g d c e t i l ∧ q_cases P L R g d c e t i l u → ∃ a ((s = ym_state g d c e t i l ∧ q_cases P L R g d c e t i l a) ∧ yc_alternate M w n v k a)" (by taut align shape ctx go move))
				(all #"ym_wf P T M ∧ yq_target s w n ∧ yq_target u v k ∧ yc_shape w n → ∃ g ∃ d ∃ c ∃ e ∃ t ∃ i ∃ l (s = ym_state g d c e t i l ∧ q_cases P L R g d c e t i l u) → ∃ a ((∃ g ∃ d ∃ c ∃ e ∃ t ∃ i ∃ l (s = ym_state g d c e t i l ∧ q_cases P L R g d c e t i l a)) ∧ yc_alternate M w n v k a)"
					(!! yc_probe_ex g a (!! yc_probe_ex d a (!! yc_probe_ex c a (!! yc_probe_ex e a (!! yc_probe_ex t a (!! yc_probe_ex i a (!! yc_probe_ex l a one))))))))
				(exp (exp (exp (syl5 (bi1i src) (syl6 (!! eximi a (iand (Lsyl (bi2i dst) anl) anr)) all)))))))
	))
