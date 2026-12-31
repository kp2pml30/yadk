(define-library (model yair raw replay)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw covers) F) model/yair/raw/covers:)
		(prefix (only (model yair raw widen) F) model/yair/raw/widen:)
		(prefix (only (model yair raw simulate) F) model/yair/raw/simulate:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/replay"))
		(import-unit F model/yair/raw/covers:F)
		(import-unit F model/yair/raw/widen:F)
		(import-unit F model/yair/raw/simulate:F)
		# The state is reachable with the mappings of any graph that covers the prefix
		(def F local yc_replay ((P L M B class) (s set) (W class) (dummy g set)) wff
			#"∀ g (yc_covers g W → ym_at P L (ym_ever g M) B s)")
		(theorem F yc_replay_at ((P L M B W class) (s g set))
			#"yc_replay P L M B s W → yc_covers g W → ym_at P L (ym_ever g M) B s"
			(proof
				(h #"yc_replay P L M B s W → ∀ x (yc_covers x W → ym_at P L (ym_ever x M) B s)" Lid)
				(by inst h g)))
		(theorem F yc_replay_start ((P L M B W class) (k s set))
			#"pr B (pr mz k) ∈ P → s = ym_start k → yc_replay P L M B s W"
			(proof
				(h #"pr B (pr mz k) ∈ P ∧ s = ym_start k → yc_covers g W → ym_at P L (ym_ever g M) B s" (exp (anwl ym_at_start)))
				(exp (!! iald g h))))
		(theorem F yc_replay_step ((P L M B U class) (s w n u v k set))
			#"yq_functional M → yq_target s w n → yq_target u v k → seq_of w n seq_univ → yc_last M w n ym_space (ym_domain U) → yc_replay P L M B s w → related (ym_step P L U) s u → yc_replay P L M B u v"
			(proof
				(i #"yq_target s w n → yq_target u v k → related (ym_step P L U) s u → yq_included w v" yq_target_keeps)
				(c #"yq_included w v → yc_covers g v → yc_covers g w" yc_covers_included)
				(r #"yc_replay P L M B s w → yc_covers g w → ym_at P L (ym_ever g M) B s" yc_replay_at)
				(d #"yq_functional M → yc_covers g w → seq_of w n seq_univ → yc_last M w n ym_space (ym_domain U) → ym_domain U ⊆ ym_domain (ym_ever g M)" yc_covers_domain)
				(t #"ym_domain U ⊆ ym_domain (ym_ever g M) → related (ym_step P L U) s u → related (ym_step P L (ym_ever g M)) s u" yc_widen_step)
				(a #"ym_at P L (ym_ever g M) B s ∧ related (ym_step P L (ym_ever g M)) s u → ym_at P L (ym_ever g M) B u" ym_at_step)
				(h #"yq_functional M ∧ yq_target s w n ∧ yq_target u v k ∧ seq_of w n seq_univ ∧ yc_last M w n ym_space (ym_domain U) ∧ yc_replay P L M B s w ∧ related (ym_step P L U) s u → yc_covers g v → ym_at P L (ym_ever g M) B u" (by taut i c r d t a))
				(exp (exp (exp (exp (exp (exp (!! iald g h)))))))))
	))
