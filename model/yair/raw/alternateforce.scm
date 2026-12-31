(define-library (model yair raw alternateforce)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw probeexecute) F) model/yair/raw/probeexecute:)
		(prefix (only (model yair raw blockforce) F) model/yair/raw/blockforce:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/alternateforce"))
		(import-unit F model/yair/raw/probeexecute:F)
		(import-unit F model/yair/raw/blockforce:F)
		(def F local yc_step_from ((P class) (l set) (M class) (t b s w n m h u v k set)) wff
			#"yc_safe P l M t b ∧ yc_cut P l M b s w n ∧ yq_at P l b M s m h ∧ yq_target u v k ∧ related (ym_step P l m) s u ∧ yc_path v n m h k")
		# The alternate list admits a graph, so its path checks the reads of the original list
		(theorem F yc_shift_force ((P M class) (l t b s w n m h u v k a z p set) (hm #"is_set M"))
			#"yc_step_from P l M t b s w n m h u v k → related (ym_step P l m) s a → yq_target a z p → yc_shift M w n v k z p → yc_canonical M v k"
			(proof
				(x #"yc_safe P l M t b → yc_cut P l M b s w n → yq_at P l b M s m h → yc_special M w n m h" (yc_cut_special hm))
				(d #"yq_target s w n → yq_target u v k → yc_shape w n → related (ym_step P l m) s u → yc_shape v k" yc_shape_step)
				(e #"yq_target s w n → yq_target a z p → yc_shape w n → related (ym_step P l m) s a → yc_shape z p" yc_shape_step)
				(r #"yc_shape w n → yc_canonical M w n → yc_special M w n m h → yc_shift M w n v k z p → yc_shape v k → yc_shape z p → yc_path v n m h k → yc_canonical M z p" yc_force_r)
				(q #"yc_safe P l M t b → yc_cut P l M b s w n → yq_at P l b M s m h → yq_target a z p → related (ym_step P l m) s a → yc_canonical M z p → yc_path z n m h p" (yc_probe_execute hm))
				(f #"yc_shape w n → yc_canonical M w n → yc_special M w n m h → yc_shift M w n v k z p → yc_shape v k → yc_shape z p → yc_path v n m h k → yc_path z n m h p → yc_canonical M v k" yc_force_l)
				(by taut x d e r q f (yc_step_from P l M t b s w n m h u v k) (yc_cut P l M b s w n))))
	))
