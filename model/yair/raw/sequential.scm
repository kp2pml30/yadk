(define-library (model yair raw sequential)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw simulate) F) model/yair/raw/simulate:)
		(prefix (only (model yair raw cutinduction) F) model/yair/raw/cutinduction:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/sequential"))
		(import-unit F model/yair/raw/simulate:F)
		(import-unit F model/yair/raw/cutinduction:F)
		# At the last cut the invariant gives the trace of the graph
		(theorem F yq_match_end ((P L B M G W N F class) (s set) (bound m h set))
			#"yq_graph G M W N F → yq_match P L B M G F s N → ∃ m ∃ h (yq_at P L B M s m h ∧ ym_trace G h)"
			(proof
				(t #"yq_graph G M W N F → yq_inv G F N m h → ym_trace G h" yq_inv_end)
				(p #"yq_graph G M W N F → yq_at P L B M s m h ∧ yq_inv G F N m h → yq_at P L B M s m h ∧ ym_trace G h" (by taut t))
				(!! eximd m (!! eximd h p))))
		(theorem F yq_graph_sequential ((P L R B M G T F class) (s w n set) (bound m h set) (hm #"is_set M"))
			#"ym_wf P T M → yq_graph G M w n F → ym_at P L R B s → yq_target s w n → ∃ m ∃ h (yq_at P L B M s m h ∧ ym_trace G h)"
			(proof
				(z #"yq_graph G M w n F → ym_wf P T M → yq_inv G F mz M mz" yq_inv_zero)
				(i #"yq_included w w" yq_included_refl)
				(r #"yq_graph G M w n F → yq_inv G F mz M mz → ym_at P L R B s → yq_target s w n → yq_included w w → yq_match P L B M G F s n" (yq_simulate hm))
				(e #"yq_graph G M w n F → yq_match P L B M G F s n → ∃ m ∃ h (yq_at P L B M s m h ∧ ym_trace G h)" (!! yq_match_end m h))
				(by taut z i r e)))
		(theorem F pub yq_sequential ((P L M G class) (t b s set) (bound m h set) (hm #"is_set M"))
			#"ym_wf P (adjoin_class empty_class (pair t b)) M → ym_runs P L (adjoin_class empty_class (pair t b)) M G → ¬ raw_reuse G ym_shared → ¬ ym_loose G M → ym_thread_at P L (ym_ever G M) G t b s → ∃ m ∃ h (yq_at P L b M s m h ∧ ym_trace G h)"
			(proof
				(a #"ym_thread_at P L (ym_ever G M) G t b s → ym_at P L (ym_ever G M) b s ∧ ∃ g ∃ d ∃ c ∃ e ∃ w ∃ n ∃ k ∃ f (s = ym_state g d c e w n k ∧ ym_fits G t w n f)" Lid)
				(q #"ym_at P L (ym_ever G M) b s → s = ym_state g d c e w n k → seq_of w n seq_univ" yq_state_seq)
				(r #"ym_runs P L (adjoin_class empty_class (pair t b)) M G → ¬ raw_reuse G ym_shared → ¬ ym_loose G M → ym_fits G t w n f → seq_of w n seq_univ → yq_graph G M w n f" yq_runs_graph)
				(u #"s = ym_state g d c e w n k → yq_target s w n" yq_target_of)
				(p #"ym_wf P (adjoin_class empty_class (pair t b)) M → yq_graph G M w n f → ym_at P L (ym_ever G M) b s → yq_target s w n → ∃ m ∃ h (yq_at P L b M s m h ∧ ym_trace G h)" (!! yq_graph_sequential m h hm))
				(one #"ym_wf P (adjoin_class empty_class (pair t b)) M ∧ ym_runs P L (adjoin_class empty_class (pair t b)) M G ∧ ¬ raw_reuse G ym_shared ∧ ¬ ym_loose G M ∧ ym_at P L (ym_ever G M) b s → s = ym_state g d c e w n k ∧ ym_fits G t w n f → ∃ m ∃ h (yq_at P L b M s m h ∧ ym_trace G h)" (by taut q r u p))
				(all #"ym_wf P (adjoin_class empty_class (pair t b)) M ∧ ym_runs P L (adjoin_class empty_class (pair t b)) M G ∧ ¬ raw_reuse G ym_shared ∧ ¬ ym_loose G M ∧ ym_at P L (ym_ever G M) b s → ∃ g ∃ d ∃ c ∃ e ∃ w ∃ n ∃ k ∃ f (s = ym_state g d c e w n k ∧ ym_fits G t w n f) → ∃ m ∃ h (yq_at P L b M s m h ∧ ym_trace G h)"
					(!! opsElim g (!! opsElim d (!! opsElim c (!! opsElim e (!! opsElim w (!! opsElim n (!! opsElim k (!! opsElim f one)))))))))
				(by taut a all)))
		(theorem F pub yq_converse ((P M class) (L t b s m h set) (hm #"is_set M"))
			#"ym_wf P (adjoin_class empty_class (pair t b)) M ∧ yb_layout P L → yq_at P L b M s m h → h ∈ ym_traces P (adjoin_class empty_class (pair t b)) M ∨ ym_ub P (adjoin_class empty_class (pair t b)) M"
			(proof
				(r #"yc_safe P L M t b → yq_at P L b M s m h → h ∈ ym_traces P (adjoin_class empty_class (pair t b)) M" (yc_safe_trace hm))
				(casesda (a1d (orrd anr)) (exp (orld (imp (Lsyl r yc_safe_of)))))))
	))
