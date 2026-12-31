(define-library (model yair raw canonicalstep)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw alternateforce) F) model/yair/raw/alternateforce:)
		(prefix (only (model yair raw probestep) F) model/yair/raw/probestep:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/canonicalstep"))
		(import-unit F model/yair/raw/alternateforce:F)
		(import-unit F model/yair/raw/probestep:F)
		# A quiet step keeps the old list; otherwise compare the two paths
		(theorem F yc_alternate_force ((P M class) (l t b s w n m h u v k a set) (hm #"is_set M"))
			#"yc_step_from P l M t b s w n m h u v k → related (ym_step P l m) s a ∧ yc_alternate M w n v k a → yc_canonical M v k"
			(proof
				(d #"yc_alternate M w n v k a ↔ ∃ z ∃ p (yq_target a z p ∧ ((v = w ∧ k = n) ∨ yc_shift M w n v k z p))" (!! yc_alternate_def z p))
				(c #"yc_cut P l M b s w n → yc_canonical M w n" yc_cut_canonical)
				(q #"v = w ∧ k = n → (yc_canonical M v k ↔ yc_canonical M w n)" (by congr))
				(f #"yc_step_from P l M t b s w n m h u v k → related (ym_step P l m) s a → yq_target a z p → yc_shift M w n v k z p → yc_canonical M v k" (yc_shift_force hm))
				(e #"yc_step_from P l M t b s w n m h u v k ∧ related (ym_step P l m) s a → yq_target a z p ∧ ((v = w ∧ k = n) ∨ yc_shift M w n v k z p) → yc_canonical M v k" (by taut c q f (yc_step_from P l M t b s w n m h u v k)))
				(impd (exp (syl5bi d (!! opsElim z (!! opsElim p e)))))))
		(theorem F yc_canonical_step ((P M class) (l t b s w n m h u v k set) (hm #"is_set M"))
			#"yc_step_from P l M t b s w n m h u v k → yc_canonical M v k"
			(proof
				(y #"yc_safe P l M t b → ym_wf P (adjoin_class empty_class (pair t b)) M" yc_safe_wf)
				(r #"ym_wf P (adjoin_class empty_class (pair t b)) M → yq_target s w n → yq_target u v k → yc_shape w n → related (ym_step P l m) s u → ∃ a (related (ym_step P l m) s a ∧ yc_alternate M w n v k a)" (!! yc_probe_step a))
				(e #"yc_step_from P l M t b s w n m h u v k → ∃ a (related (ym_step P l m) s a ∧ yc_alternate M w n v k a)" (by taut y r (yc_step_from P l M t b s w n m h u v k) (yc_cut P l M b s w n)))
				(Lmpd e (!! opsElim a (yc_alternate_force hm)))))
		(theorem F yc_cut_step ((P M class) (l t b s w n m h u v k set) (hm #"is_set M"))
			#"yc_safe P l M t b → yc_cut P l M b s w n → yq_at P l b M s m h → yq_target u v k → related (ym_step P l m) s u → yc_path v n m h k → yc_cut P l M b u v k"
			(proof
				(c #"yc_step_from P l M t b s w n m h u v k → yc_canonical M v k" (yc_canonical_step hm))
				(r #"yc_safe P l M t b → yc_cut P l M b s w n → yq_at P l b M s m h → yq_target u v k → related (ym_step P l m) s u → yc_canonical M v k → yc_cut P l M b u v k" (yc_cut_next hm))
				(by taut c r (yc_step_from P l M t b s w n m h u v k))))
	))
