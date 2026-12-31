(define-library (model yair raw order)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw fits) F) model/yair/raw/fits:)
		(prefix (only (model memory single raw) F) model/memory/single/raw:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/order"))
		(import-unit F model/yair/raw/fits:F)
		(import-unit F model/memory/single/raw:F)
		(theorem F pub yq_seen_po ((G class) (a b set)) #"single_consistent G ∧ imm_wf G → related (raw_seen G) a b → related (ex_po G) a b"
			(proof
				(within_union sr_hb (!! within_left z sr_t sr_po
					(!! within_both w sr_t within_identity (!! within_star x y sr_t (within_weak (within_union sr_ar sr_addr))))))))
		(theorem F pub yq_po_seen ((G class) (a b set)) #"related (ex_po G) a b → related (raw_seen G) a b" '(Lsyl raw_seen_hb imm_hb_po))
		(theorem F yq_only_pair ((t b u v set)) #"pair u v ∈ adjoin_class empty_class (pair t b) ↔ pair u v = pair t b"
			(proof
				(m #"q ∈ adjoin_class empty_class (pair t b) ↔ q ∈ empty_class ∨ q = pair t b" in_adjoin)
				(n #"¬ q ∈ empty_class" in_empty)
				(c #"q = pair u v → (q ∈ adjoin_class empty_class (pair t b) ↔ pair u v ∈ adjoin_class empty_class (pair t b))" (by congr))
				(d #"q = pair u v → (q = pair t b ↔ pair u v = pair t b)" (by congr))
				(k #"q = pair u v → (pair u v ∈ adjoin_class empty_class (pair t b) ↔ pair u v = pair t b)" (by taut m n c d))
				(ax_mp ym_pair_set (!! eex q k))))
		(theorem F yq_runs_threads ((P L T M G class) (bound u y v s set))
			#"ym_runs P L T M G → ∀ u (¬ u = tid_init ∧ (∃ y y ∈ ex_thread G u) → ∃ v pair u v ∈ T) ∧ ∀ u ∀ v (pair u v ∈ T → ¬ u = tid_init ∧ ∃ s ym_thread_at P L (ym_ever G M) G u v s)"
			(proof
				(h #"ym_runs P L T M G → (raw_consistent G ∧ ym_init G M) ∧ ym_no_strong G ∧ ∀ u (¬ u = tid_init ∧ (∃ y y ∈ ex_thread G u) → ∃ v pair u v ∈ T) ∧ ∀ u ∀ v (pair u v ∈ T → ¬ u = tid_init ∧ ∃ s ym_thread_at P L (ym_ever G M) G u v s)" Lid)
				(by taut h)))
		(theorem F yq_runs_tid_at ((P L M G class) (t b x u set))
			#"ym_runs P L (adjoin_class empty_class (pair t b)) M G → x ∈ ex_thread G u → u = tid_init ∨ u = t"
			(proof
				(h #"ym_runs P L (adjoin_class empty_class (pair t b)) M G → ∀ z (¬ z = tid_init ∧ (∃ y y ∈ ex_thread G z) → ∃ v pair z v ∈ adjoin_class empty_class (pair t b)) ∧ ∀ z ∀ v (pair z v ∈ adjoin_class empty_class (pair t b) → ¬ z = tid_init ∧ ∃ s ym_thread_at P L (ym_ever G M) G z v s)" (!! yq_runs_threads z y v s))
				(f #"ym_runs P L (adjoin_class empty_class (pair t b)) M G → ∀ z (¬ z = tid_init ∧ (∃ y y ∈ ex_thread G z) → ∃ v pair z v ∈ adjoin_class empty_class (pair t b))" (by taut h))
				(g #"ym_runs P L (adjoin_class empty_class (pair t b)) M G → (¬ u = tid_init ∧ (∃ y y ∈ ex_thread G u) → ∃ v pair u v ∈ adjoin_class empty_class (pair t b))" (by inst f u))
				(m #"pair u v ∈ adjoin_class empty_class (pair t b) ↔ pair u v = pair t b" yq_only_pair)
				(p #"pair u v = pair t b → u = t" ym_pair_left)
				(k #"pair u v ∈ adjoin_class empty_class (pair t b) → u = t" (by taut m p))
				(q #"∃ v pair u v ∈ adjoin_class empty_class (pair t b) → u = t" (!! eex v k))
				(i #"x ∈ ex_thread G u → x ∈ ex_thread G u" Lid)
				(e #"x ∈ ex_thread G u → ∃ y y ∈ ex_thread G u" (by exi i x))
				(by taut g q e)))
		(theorem F pub yq_runs_tid ((P L M G class) (t b set) (bound x set))
			#"ym_runs P L (adjoin_class empty_class (pair t b)) M G → ∀ x (x ∈ ex_E G → ex_tid G x = tid_init ∨ ex_tid G x = t)"
			(proof
				(r #"ym_runs P L (adjoin_class empty_class (pair t b)) M G → imm_wf G ∧ raw_consistent G" ym_runs_wf)
				(i #"imm_wf G → ex_wf G" imm_wf_ex)
				(w #"wf_labels G → label_on G (ex_tids G) ∧ label_on G (ex_kinds G) ∧ label_on G (ex_locs G) ∧ label_on G (ex_ords G) ∧ label_on G (ex_vals G) ∧ label_on G (ex_excls G)" Lid)
				(m #"label_on G (ex_tids G) → function_on (ex_E G) (ex_tids G) ∧ domain_in (ex_E G) (ex_tids G)" Lid)
				(f #"function_on (ex_E G) (ex_tids G) → x ∈ ex_E G → value_defined (ex_tids G) x" function_on_at)
				(s #"value_defined (ex_tids G) x → is_set (ex_tid G x)" value_is_set)
				(z #"ex_wf G → wf_labels G" ex_labels)
				(d #"ex_wf G → x ∈ ex_E G → is_set (ex_tid G x)" (by taut w m f s z))
				(a #"ym_runs P L (adjoin_class empty_class (pair t b)) M G → x ∈ ex_thread G u → u = tid_init ∨ u = t" yq_runs_tid_at)
				(e #"x ∈ ex_thread G u ↔ x ∈ ex_E G ∧ ex_tid G x = u" in_ex_thread)
				(c #"u = ex_tid G x → ex_tid G x = u" Teqcom)
				(c1 #"u = ex_tid G x → u = tid_init → ex_tid G x = tid_init" Teqtr3)
				(c2 #"u = ex_tid G x → u = t → ex_tid G x = t" Teqtr3)
				(k #"u = ex_tid G x → ym_runs P L (adjoin_class empty_class (pair t b)) M G → x ∈ ex_E G → ex_tid G x = tid_init ∨ ex_tid G x = t" (by taut a e c c1 c2))
				(l #"is_set (ex_tid G x) → ym_runs P L (adjoin_class empty_class (pair t b)) M G → x ∈ ex_E G → ex_tid G x = tid_init ∨ ex_tid G x = t" (!! eex u k))
				(o #"ym_runs P L (adjoin_class empty_class (pair t b)) M G → x ∈ ex_E G → ex_tid G x = tid_init ∨ ex_tid G x = t" (by taut r i d l))
				(!! iald x o)))
		(theorem F pub yq_runs_not_init ((P L M G class) (t b set)) #"ym_runs P L (adjoin_class empty_class (pair t b)) M G → ¬ t = tid_init"
			(proof
				(h #"ym_runs P L (adjoin_class empty_class (pair t b)) M G → ∀ u (¬ u = tid_init ∧ (∃ y y ∈ ex_thread G u) → ∃ v pair u v ∈ adjoin_class empty_class (pair t b)) ∧ ∀ u ∀ v (pair u v ∈ adjoin_class empty_class (pair t b) → ¬ u = tid_init ∧ ∃ s ym_thread_at P L (ym_ever G M) G u v s)" (!! yq_runs_threads u y v s))
				(f #"ym_runs P L (adjoin_class empty_class (pair t b)) M G → ∀ u ∀ v (pair u v ∈ adjoin_class empty_class (pair t b) → ¬ u = tid_init ∧ ∃ s ym_thread_at P L (ym_ever G M) G u v s)" (by taut h))
				(g #"ym_runs P L (adjoin_class empty_class (pair t b)) M G → (pair t b ∈ adjoin_class empty_class (pair t b) → ¬ t = tid_init ∧ ∃ s ym_thread_at P L (ym_ever G M) G t b s)" (by inst f t b))
				(m #"pair t b ∈ adjoin_class empty_class (pair t b) ↔ pair t b = pair t b" yq_only_pair)
				(e #"pair t b = pair t b" mEqId)
				(by taut g m e)))
		(theorem F pub yq_runs_thread ((P L M G class) (t b x set))
			#"ym_runs P L (adjoin_class empty_class (pair t b)) M G → x ∈ ex_E G ∧ ¬ x ∈ ex_init G → x ∈ ex_thread G t"
			(proof
				(h #"ym_runs P L (adjoin_class empty_class (pair t b)) M G → ∀ y (y ∈ ex_E G → ex_tid G y = tid_init ∨ ex_tid G y = t)" (!! yq_runs_tid y))
				(i #"ym_runs P L (adjoin_class empty_class (pair t b)) M G → (x ∈ ex_E G → ex_tid G x = tid_init ∨ ex_tid G x = t)" (by inst h x))
				(n #"x ∈ ex_init G ↔ x ∈ ex_E G ∧ ex_tid G x = tid_init" in_ex_init)
				(e #"x ∈ ex_thread G t ↔ x ∈ ex_E G ∧ ex_tid G x = t" in_ex_thread)
				(by taut i n e)))))
