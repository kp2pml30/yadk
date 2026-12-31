(define-library (model yair raw probeexecute)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw probematch) F) model/yair/raw/probematch:)
		(prefix (only (model yair raw leadpath) F) model/yair/raw/leadpath:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/probeexecute"))
		(import-unit F model/yair/raw/probematch:F)
		(import-unit F model/yair/raw/leadpath:F)
		(theorem F yc_done_path ((G F S I U H J class))
			#"yq_done G F S I U H J → yc_path S I U H J"
			(proof
				(r #"yq_path G F S I U H J v j → ∃ q ∃ x (q = pair I (pair U H) ∧ x = pair J (pair v j) ∧ reaches (yq_acts S) q x)" (!! yq_path_reaches q x))
				(a #"q = pair I (pair U H) ∧ x = pair J (pair v j) ∧ reaches (yq_acts S) q x → yc_path S I U H J" (imp (imp yc_path_intro)))
				(p #"yq_path G F S I U H J v j → yc_path S I U H J" (Lsyl (!! eex q (!! eex x a)) r))
				(!! eex v (!! eex j p))))
		# The prefix of the alternate graph gives the invariant at entry to the step
		(theorem F yc_probe_graph ((P M G F class) (l t b s w n m h a z p set) (hm #"is_set M"))
			#"yc_safe P l M t b → yc_cut P l M b s w n → yq_at P l b M s m h → yq_target a z p → related (ym_step P l m) s a → yq_graph G M z p F → yc_path z n m h p"
			(proof
				(q #"yc_cut P l M b s w n → yq_target s w n" yc_cut_target)
				(d #"yc_cut P l M b s w n → pNat n" (Lsyl seq_nat yc_cut_seq))
				(k #"yq_target s w n → yq_target a z p → related (ym_step P l m) s a → yq_included w z" yq_target_keeps)
				(i #"yc_safe P l M t b → yc_cut P l M b s w n → yq_at P l b M s m h → yq_graph G M z p F → yq_included w z → yq_inv G F n m h" (yc_cut_match hm))
				(j #"yq_included z z" yq_included_refl)
				(r #"yq_graph G M z p F → yq_included z z → pNat n → yq_inv G F n m h → yq_ready G M z p F z n m h" yq_ready_of)
				(f #"yq_ready G M z p F z n m h → yq_target a z p → yq_from G M z p F n m h a z p" yq_from_intro)
				(u #"yq_target s w n → yq_from G M z p F n m h a z p → related (ym_step P l m) s a → related (ym_step P l m) s a ∧ yq_done G F z n m h p" yq_from_step)
				(x #"yq_done G F z n m h p → yc_path z n m h p" yc_done_path)
				(by taut q d k i j r f u x)))
		(theorem F yc_probe_execute ((P M class) (l t b s w n m h a z p set) (hm #"is_set M"))
			#"yc_safe P l M t b → yc_cut P l M b s w n → yq_at P l b M s m h → yq_target a z p → related (ym_step P l m) s a → yc_canonical M z p → yc_path z n m h p"
			(proof
				(c #"yc_safe P l M t b → yc_cut P l M b s w n → yq_at P l b M s m h → yq_target a z p → related (ym_step P l m) s a → yc_canonical M z p → yc_cut P l M b a z p" (yc_cut_next hm))
				(e #"yc_safe P l M t b → yc_cut P l M b a z p → ∃ g ∃ f (ym_runs P l (adjoin_class empty_class (pair t b)) M g ∧ ym_at P l (ym_ever g M) b a ∧ yq_graph g M z p f)" (!! yc_cut_graph g f))
				(r #"yc_safe P l M t b → yc_cut P l M b s w n → yq_at P l b M s m h → yq_target a z p → related (ym_step P l m) s a → yq_graph g M z p f → yc_path z n m h p" (yc_probe_graph hm))
				(u #"ym_runs P l (adjoin_class empty_class (pair t b)) M g ∧ ym_at P l (ym_ever g M) b a ∧ yq_graph g M z p f → yc_safe P l M t b → yc_cut P l M b s w n → yq_at P l b M s m h → yq_target a z p → related (ym_step P l m) s a → yc_path z n m h p" (by taut r))
				(v #"∃ g ∃ f (ym_runs P l (adjoin_class empty_class (pair t b)) M g ∧ ym_at P l (ym_ever g M) b a ∧ yq_graph g M z p f) → yc_safe P l M t b → yc_cut P l M b s w n → yq_at P l b M s m h → yq_target a z p → related (ym_step P l m) s a → yc_path z n m h p" (!! eex g (!! eex f u)))
				(by taut c e v)))
	))
