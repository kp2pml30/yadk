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
				(by taut i n e)))
		(theorem F yq_compose_optional ((R S class) (a b set)) #"related R a b → related (compose R (optional S)) a b"
			(proof
				(c #"related (compose R (optional S)) a b ↔ ∃ z (related R a z ∧ related (optional S) z b)" (!! related_compose z))
				(o #"related (optional S) b b ↔ b = b ∨ related S b b" related_optional)
				(e #"b = b" mEqId)
				(k #"related R a b → related R a b ∧ related (optional S) b b" (by taut o e))
				(x #"related R a b → ∃ z (related R a z ∧ related (optional S) z b)" (by exi k b))
				(by taut c x)))
		# Coherence forbids a step of `rf`, `mo` or `fr` against `po`
		(theorem F yq_not_back ((G class) (a b set))
			#"imm_consistent G → related (ex_rf G) a b ∨ related (ex_mo G) a b ∨ related (ex_fr G) a b → ¬ related (ex_po G) b a"
			(proof
				(u2 #"related (imm_eco G) a b ↔ related (union_class (ex_rf G) (compose (ex_mo G) (optional (ex_rf G)))) a b ∨ related (compose (ex_fr G) (optional (ex_rf G))) a b" related_union)
				(u1 #"related (union_class (ex_rf G) (compose (ex_mo G) (optional (ex_rf G)))) a b ↔ related (ex_rf G) a b ∨ related (compose (ex_mo G) (optional (ex_rf G))) a b" related_union)
				(m #"related (ex_mo G) a b → related (compose (ex_mo G) (optional (ex_rf G))) a b" yq_compose_optional)
				(f #"related (ex_fr G) a b → related (compose (ex_fr G) (optional (ex_rf G))) a b" yq_compose_optional)
				(p #"related (ex_po G) b a → related (imm_hb G) b a" imm_hb_po)
				(c #"imm_consistent G → related (imm_hb G) b a → ¬ a = b ∧ ¬ related (imm_eco G) a b" imm_coherent_at)
				(by taut u2 u1 m f p c)))
		(theorem F yq_ordered ((G class) (a b set))
			#"ex_wf G ∧ single_thread G → (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ¬ a = b ∧ ex_loc G a = ex_loc G b → related (ex_po G) a b ∨ related (ex_po G) b a"
			(proof
				(s #"single_thread G ↔ ∃ t ∀ x (x ∈ ex_E G → ex_tid G x = tid_init ∨ ex_tid G x = t)" Lbiid)
				(l #"ex_wf G ∧ ∀ x (x ∈ ex_E G → ex_tid G x = tid_init ∨ ex_tid G x = t) → (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ¬ a = b ∧ ex_loc G a = ex_loc G b → related (ex_po G) a b ∨ related (ex_po G) b a" (!! sr_ordered x))
				(e #"ex_wf G → (∃ t ∀ x (x ∈ ex_E G → ex_tid G x = tid_init ∨ ex_tid G x = t) → ((a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ¬ a = b ∧ ex_loc G a = ex_loc G b → related (ex_po G) a b ∨ related (ex_po G) b a))" (!! opsElim t (exp l)))
				(by taut s e)))
		(theorem F yq_order_along ((G class) (a b set))
			#"imm_consistent G ∧ single_thread G → related (single_order G) a b → related (ex_po G) a b"
			(proof
				(so #"related (single_order G) a b ↔ related (ex_po G) a b ∨ related (ex_rf G) a b ∨ related (ex_mo G) a b ∨ related (ex_fr G) a b" related_single_order)
				(rf #"ex_wf G → related (ex_rf G) a b → (a ∈ ex_W G ∧ b ∈ ex_R G) ∧ (ex_loc G a = ex_loc G b ∧ ex_val G a = ex_val G b)" ex_rf_at)
				(fr #"ex_wf G → related (ex_fr G) a b → (a ∈ ex_R G ∧ b ∈ ex_W G) ∧ ex_loc G a = ex_loc G b" ex_fr_at)
				(mo #"ex_wf G → strict_order (ex_W G) (ex_mo G)" ex_mo_order)
				(mn #"strict_order (ex_W G) (ex_mo G) → related (ex_mo G) a b → a ∈ ex_W G ∧ b ∈ ex_W G" strict_order_on)
				(mi #"strict_order (ex_W G) (ex_mo G) → ¬ related (ex_mo G) b b" strict_order_irrefl)
				(ml #"ex_wf G → related (ex_mo G) a b → ex_loc G a = ex_loc G b" ex_mo_loc)
				(wa #"a ∈ ex_W G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_write" in_ex_W)
				(wb #"b ∈ ex_W G ↔ b ∈ ex_E G ∧ ex_kind G b = kind_write" in_ex_W)
				(ra #"a ∈ ex_R G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_read" in_ex_R)
				(rb #"b ∈ ex_R G ↔ b ∈ ex_E G ∧ ex_kind G b = kind_read" in_ex_R)
				(na #"a ∈ ex_R G → ¬ a ∈ ex_W G" ex_R_not_W)
				(nb #"b ∈ ex_R G → ¬ b ∈ ex_W G" ex_R_not_W)
				(e1 #"a = b → (a ∈ ex_W G ↔ b ∈ ex_W G)" (by congr))
				(e2 #"a = b → (related (ex_mo G) a b ↔ related (ex_mo G) b b)" (by congr))
				(kr #"ex_wf G → related (ex_rf G) a b → (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ¬ a = b ∧ ex_loc G a = ex_loc G b" (by taut rf wa rb nb e1))
				(kf #"ex_wf G → related (ex_fr G) a b → (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ¬ a = b ∧ ex_loc G a = ex_loc G b" (by taut fr ra wb na e1))
				(km #"ex_wf G → related (ex_mo G) a b → (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ¬ a = b ∧ ex_loc G a = ex_loc G b" (by taut mo mn mi ml wa wb e2))
				(o #"ex_wf G ∧ single_thread G → (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ¬ a = b ∧ ex_loc G a = ex_loc G b → related (ex_po G) a b ∨ related (ex_po G) b a" yq_ordered)
				(n #"imm_consistent G → related (ex_rf G) a b ∨ related (ex_mo G) a b ∨ related (ex_fr G) a b → ¬ related (ex_po G) b a" yq_not_back)
				(w #"imm_consistent G → ex_wf G" (Lsyl imm_wf_ex imm_consistent_wf))
				(by taut so kr kf km o n w)))
		(theorem F yq_single ((G class)) #"imm_consistent G ∧ single_thread G → single_consistent G"
			(proof
				(w #"imm_consistent G → ex_wf G" (Lsyl imm_wf_ex imm_consistent_wf))
				(c #"imm_consistent G → ex_complete G" imm_consistent_complete)
				(o #"ex_wf G → strict_order (ex_E G) (ex_po G)" ex_po_order)
				(i #"strict_order (ex_E G) (ex_po G) → ¬ related (ex_po G) z z" strict_order_irrefl)
				(t #"imm_consistent G ∧ single_thread G → transitive (ex_po G)" (by taut w o (strict_order (ex_E G) (ex_po G))))
				(l #"imm_consistent G ∧ single_thread G → related (closure (single_order G)) z z → related (ex_po G) z z" (!! within_closure x y t yq_order_along))
				(n #"imm_consistent G ∧ single_thread G → ¬ related (closure (single_order G)) z z" (by taut w o i l))
				(a #"imm_consistent G ∧ single_thread G → acyclic (single_order G)" (!! iald z n))
				(by taut w c a (single_consistent G))))
		(theorem F pub yq_runs_single ((P L M G class) (t b set))
			#"ym_runs P L (adjoin_class empty_class (pair t b)) M G → single_consistent G ∧ imm_wf G"
			(proof
				(h #"ym_runs P L (adjoin_class empty_class (pair t b)) M G → ∀ x (x ∈ ex_E G → ex_tid G x = tid_init ∨ ex_tid G x = t)" (!! yq_runs_tid x))
				(e #"ym_runs P L (adjoin_class empty_class (pair t b)) M G → single_thread G" (by exi h t))
				(r #"ym_runs P L (adjoin_class empty_class (pair t b)) M G → imm_wf G ∧ raw_consistent G" ym_runs_wf)
				(i #"raw_consistent G → imm_consistent G" raw_consistent_imm)
				(s #"imm_consistent G ∧ single_thread G → single_consistent G" yq_single)
				(by taut e r i s)))))
