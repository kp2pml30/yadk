(define-library (model yair raw batchrun)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw batchimm) F) model/yair/raw/batchimm:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/batchrun"))
		(import-unit F model/yair/raw/batchimm:F)
		(theorem F yg_wf_not_init ((P M T class) (p t b set))
			#"p = pair t b → ym_wf P T M → p ∈ T → ¬ t = tid_init"
			(proof
				(w #"ym_wf P T M → ∀ q (q ∈ T → ∃ u ∃ v (q = pair u v ∧ ¬ u = tid_init ∧ value T u = v ∧ value_defined T u ∧ ∃ k pr v (pr mz k) ∈ P)) ∧ ∀ q (q ∈ M → ∃ a ∃ z (q = pair a z ∧ word_below word_mod64 a ∧ word_below word_mod8 z ∧ value_defined M a)) ∧ ∃ l yb_layout P l" Lid)
				(h #"ym_wf P T M → ∀ q (q ∈ T → ∃ u ∃ v (q = pair u v ∧ ¬ u = tid_init ∧ value T u = v ∧ value_defined T u ∧ ∃ k pr v (pr mz k) ∈ P))" (Lsyl anll w))
				(i #"ym_wf P T M → p ∈ T → ∃ u ∃ v (p = pair u v ∧ ¬ u = tid_init ∧ value T u = v ∧ value_defined T u ∧ ∃ k pr v (pr mz k) ∈ P)" (by inst h p))
				(e #"p = pair t b → p = pair u v → t = u" (syl6 ym_pair_left Teqtr3))
				(c #"t = u → (t = tid_init ↔ u = tid_init)" Teqeq1)
				(r #"p = pair t b → p = pair u v ∧ ¬ u = tid_init ∧ value T u = v ∧ value_defined T u ∧ ∃ k pr v (pr mz k) ∈ P → ¬ t = tid_init" (by taut e c))
				(j #"p = pair t b → ∃ u ∃ v (p = pair u v ∧ ¬ u = tid_init ∧ value T u = v ∧ value_defined T u ∧ ∃ k pr v (pr mz k) ∈ P) → ¬ t = tid_init" (!! opsElim u (!! opsElim v r)))
				(by taut i j)))
		(theorem F yg_solo_not_init ((P M class) (t b set)) #"ym_wf P (adjoin_class empty_class (pair t b)) M → ¬ t = tid_init"
			(proof
				(m #"p ∈ adjoin_class empty_class (pair t b) ↔ p ∈ empty_class ∨ p = pair t b" in_adjoin)
				(i #"p = pair t b → ym_wf P (adjoin_class empty_class (pair t b)) M → p ∈ adjoin_class empty_class (pair t b) → ¬ t = tid_init" yg_wf_not_init)
				(k #"p = pair t b → ym_wf P (adjoin_class empty_class (pair t b)) M → ¬ t = tid_init" (by taut i m))
				(ax_mp ym_pair_set (!! eex p k))))
		(theorem F yg_solo_base ((P M W N class) (t b set) (bound g set))
			#"ym_wf P (adjoin_class empty_class (pair t b)) M ∧ yc_shape W N ∧ yc_canonical M W N → ∃ g yg_base g t M W N"
			(proof
				(n #"yc_shape W N → is_set (yg_graph t M W N)" (Lsyl yg_graph_set (Lsyl seq_nat yc_shape_seq)))
				(i #"ym_wf P (adjoin_class empty_class (pair t b)) M → ¬ t = tid_init" yg_solo_not_init)
				(o #"g = yg_graph t M W N → ¬ t = tid_init → yc_shape W N → yc_canonical M W N → ym_wf P (adjoin_class empty_class (pair t b)) M → yg_base g t M W N" (Lsyl yg_base_of yg_batch_of))
				(k #"ym_wf P (adjoin_class empty_class (pair t b)) M ∧ yc_shape W N ∧ yc_canonical M W N → g = yg_graph t M W N → yg_base g t M W N" (by taut i o))
				(Lmpd (Lsyl n anlr) (!! eximd g k))))
		# Each non-init event belongs to the sole thread, even if the prefix has no loads
		(theorem F yg_solo_events ((G M W N class) (t b set) (bound u x v set))
			#"yg_base G t M W N → ∀ u (¬ u = tid_init ∧ (∃ x x ∈ ex_thread G u) → ∃ v pair u v ∈ adjoin_class empty_class (pair t b))"
			(proof
				(a #"yg_base G t M W N → (x ∈ ex_thread G u ↔ x ∈ ex_E G ∧ yc_left x = u)" yg_base_in_thread)
				(p #"yg_base G t M W N → x ∈ ex_E G → yc_left x = t ∨ yc_left x = tid_init" (syl6 anr yg_base_parts))
				(c #"yc_left x = u → (yc_left x = t ∨ yc_left x = tid_init ↔ u = t ∨ u = tid_init)" (by congr))
				(k #"yg_base G t M W N → x ∈ ex_thread G u → u = t ∨ u = tid_init" (by taut a p c))
				(h #"yg_base G t M W N → ∃ x x ∈ ex_thread G u → u = t ∨ u = tid_init" (!! opsElim x k))
				(e #"u = t → pair u b = pair t b" (by congr))
				(m #"u = t → pair u b ∈ adjoin_class empty_class (pair t b)" (Lsyl (bi2i yq_only_pair) e))
				(j #"u = t → ∃ v pair u v ∈ adjoin_class empty_class (pair t b)" (by exi m b))
				(r #"yg_base G t M W N → ¬ u = tid_init ∧ (∃ x x ∈ ex_thread G u) → ∃ v pair u v ∈ adjoin_class empty_class (pair t b)" (by taut h j))
				(!! iald u r)))
		(theorem F yg_solo_thread ((P L R G class) (t b s set) (bound u v y set))
			#"¬ t = tid_init ∧ ym_thread_at P L R G t b s → ∀ u ∀ v (pair u v ∈ adjoin_class empty_class (pair t b) → ¬ u = tid_init ∧ ∃ y ym_thread_at P L R G u v y)"
			(proof
				(m #"pair u v ∈ adjoin_class empty_class (pair t b) → u = t ∧ v = b" (Lsyl pair_inj_set (bi1i yq_only_pair)))
				(n #"u = t → (u = tid_init ↔ t = tid_init)" Teqeq1)
				(c #"u = t ∧ v = b → (ym_thread_at P L R G u v s ↔ ym_thread_at P L R G t b s)" (by congr))
				(h #"(u = t ∧ v = b) ∧ ym_thread_at P L R G t b s → ym_thread_at P L R G u v s" (mpbird (anwl c) anr))
				(e #"(u = t ∧ v = b) ∧ ym_thread_at P L R G t b s → ∃ y ym_thread_at P L R G u v y" (by exi h s))
				(r #"¬ t = tid_init ∧ ym_thread_at P L R G t b s → pair u v ∈ adjoin_class empty_class (pair t b) → ¬ u = tid_init ∧ ∃ y ym_thread_at P L R G u v y" (by taut m n e))
				(!! iald u (!! iald v r))))
		(theorem F yg_solo_runs ((G P L M W N class) (t b s set))
			#"yg_base G t M W N → ym_wf P (adjoin_class empty_class (pair t b)) M → imm_wf G → ym_thread_at P L (ym_ever G M) G t b s → ym_runs P L (adjoin_class empty_class (pair t b)) M G"
			(proof
				(c #"yg_base G t M W N ∧ imm_wf G → raw_consistent G" (Lsyl single_raw (iand (anwl yg_base_consistent) anr)))
				(i #"yg_base G t M W N → ym_wf P (adjoin_class empty_class (pair t b)) M → ym_init G M" yg_base_init)
				(n #"yg_base G t M W N → ym_no_strong G" (Lsyl yg_batch_no_strong yg_base_batch))
				(d #"yg_base G t M W N → ¬ t = tid_init" yg_base_not_init)
				(a #"yg_base G t M W N → ∀ u (¬ u = tid_init ∧ (∃ x x ∈ ex_thread G u) → ∃ v pair u v ∈ adjoin_class empty_class (pair t b))" (!! yg_solo_events u x v))
				(h #"¬ t = tid_init ∧ ym_thread_at P L (ym_ever G M) G t b s → ∀ u ∀ v (pair u v ∈ adjoin_class empty_class (pair t b) → ¬ u = tid_init ∧ ∃ y ym_thread_at P L (ym_ever G M) G u v y)" (!! yg_solo_thread u v y))
				(r #"(raw_consistent G ∧ ym_init G M) ∧ ym_no_strong G ∧ ∀ u (¬ u = tid_init ∧ (∃ x x ∈ ex_thread G u) → ∃ v pair u v ∈ adjoin_class empty_class (pair t b)) ∧ ∀ u ∀ v (pair u v ∈ adjoin_class empty_class (pair t b) → ¬ u = tid_init ∧ ∃ y ym_thread_at P L (ym_ever G M) G u v y) → ym_runs P L (adjoin_class empty_class (pair t b)) M G" Lid)
				(by taut c i n d a h r)))
	))
