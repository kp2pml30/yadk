(define-library (model yair raw sequential)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw simulate) F) model/yair/raw/simulate:)
		(prefix (only (model yair raw cutinduction) F) model/yair/raw/cutinduction:)
		(prefix (only (model yair raw traceunique) F) model/yair/raw/traceunique:)
		(prefix (only (model yair raw tracethread) F) model/yair/raw/tracethread:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/sequential"))
		(import-unit F model/yair/raw/simulate:F)
		(import-unit F model/yair/raw/cutinduction:F)
		(import-unit F model/yair/raw/traceunique:F)
		(import-unit F model/yair/raw/tracethread:F)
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
		# The trace from simulation is the given trace of the run
		(theorem F yc_trace_at ((P M class) (l t b g h set) (bound s m set) (hm #"is_set M"))
			#"yc_safe P l M t b ∧ ym_runs P l (adjoin_class empty_class (pair t b)) M g ∧ ym_trace g h → ∃ s ∃ m (yb_layout P l ∧ yq_at P l b M s m h)"
			(proof
				(w #"yc_safe P l M t b → ym_wf P (adjoin_class empty_class (pair t b)) M" yc_safe_wf)
				(r #"yc_safe P l M t b → ym_runs P l (adjoin_class empty_class (pair t b)) M g → ¬ raw_reuse g ym_shared ∧ ¬ ym_loose g M" yc_safe_run)
				(x #"ym_wf P (adjoin_class empty_class (pair t b)) M → ym_runs P l (adjoin_class empty_class (pair t b)) M g → ¬ raw_reuse g ym_shared → ¬ ym_loose g M → ym_thread_at P l (ym_ever g M) g t b s → ∃ m ∃ j (yq_at P l b M s m j ∧ ym_trace g j)" (!! yq_sequential m j hm))
				(p #"yc_safe P l M t b ∧ ym_runs P l (adjoin_class empty_class (pair t b)) M g ∧ ym_trace g h → ym_thread_at P l (ym_ever g M) g t b s → ∃ m ∃ j (yq_at P l b M s m j ∧ ym_trace g j)" (by taut w r x))
				(a #"yc_safe P l M t b → yb_layout P l" yc_safe_layout)
				(u #"ym_runs P l (adjoin_class empty_class (pair t b)) M g → ym_trace g j → ym_trace g h → j = h" yc_trace_unique)
				(c #"j = h → (yq_at P l b M s m j ↔ yq_at P l b M s m h)" (by congr))
				(k #"yc_safe P l M t b ∧ ym_runs P l (adjoin_class empty_class (pair t b)) M g ∧ ym_trace g h → yq_at P l b M s m j ∧ ym_trace g j → yb_layout P l ∧ yq_at P l b M s m h" (by taut a u c))
				(e #"ym_runs P l (adjoin_class empty_class (pair t b)) M g → ∃ s ym_thread_at P l (ym_ever g M) g t b s" (!! yc_trace_thread s))
				(Lmpd (Lsyl e anlr) (!! eximd s (syld p (!! eximd m (!! opsElim j k)))))))
		(theorem F pub yq_trace_iff ((P M class) (t b h set) (bound l s m set) (hm #"is_set M"))
			#"ym_wf P (adjoin_class empty_class (pair t b)) M → ¬ ym_ub P (adjoin_class empty_class (pair t b)) M → (h ∈ ym_traces P (adjoin_class empty_class (pair t b)) M ↔ ∃ l ∃ s ∃ m (yb_layout P l ∧ yq_at P l b M s m h))"
			(proof
				(i #"h ∈ ym_traces P (adjoin_class empty_class (pair t b)) M ↔ ∃ l ∃ g ((yb_layout P l ∧ ym_runs P l (adjoin_class empty_class (pair t b)) M g) ∧ ym_trace g h)" (!! yc_traces_is l g))
				(a #"ym_wf P (adjoin_class empty_class (pair t b)) M ∧ yb_layout P l ∧ ¬ ym_ub P (adjoin_class empty_class (pair t b)) M → yc_safe P l M t b" yc_safe_of)
				(r #"yc_safe P l M t b ∧ ym_runs P l (adjoin_class empty_class (pair t b)) M g ∧ ym_trace g h → ∃ s ∃ m (yb_layout P l ∧ yq_at P l b M s m h)" (!! yc_trace_at s m hm))
				(p #"ym_wf P (adjoin_class empty_class (pair t b)) M ∧ ¬ ym_ub P (adjoin_class empty_class (pair t b)) M → (yb_layout P l ∧ ym_runs P l (adjoin_class empty_class (pair t b)) M g) ∧ ym_trace g h → ∃ s ∃ m (yb_layout P l ∧ yq_at P l b M s m h)" (by taut a r))
				(c #"ym_wf P (adjoin_class empty_class (pair t b)) M ∧ yb_layout P l → yq_at P l b M s m h → h ∈ ym_traces P (adjoin_class empty_class (pair t b)) M ∨ ym_ub P (adjoin_class empty_class (pair t b)) M" (yq_converse hm))
				(q #"ym_wf P (adjoin_class empty_class (pair t b)) M ∧ ¬ ym_ub P (adjoin_class empty_class (pair t b)) M → yb_layout P l ∧ yq_at P l b M s m h → h ∈ ym_traces P (adjoin_class empty_class (pair t b)) M" (by taut c))
				(exp (ibid (syl5bi i (!! eximd l (!! opsElim g p))) (!! opsElim l (!! opsElim s (!! opsElim m q)))))))
	))
