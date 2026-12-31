(define-library (model yair raw pairs)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw effects) F) model/yair/raw/effects:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/pairs"))
		(import-unit F model/yair/raw/effects:F)
		(theorem F yq_fenced ((G M W N F S I C class) (m h o set))
			#"yq_ready G M W N F S I m h → yq_part S I (bytes_one (ym_action (ym_label_fence o) empty_class empty_class C)) → yq_same G F S I m h (pAdd I u1)"
			(proof
				(n #"yq_ready G M W N F S I m h → pNat I" yq_ready_nat)
				(p #"pNat I → yq_part S I (bytes_one (ym_action (ym_label_fence o) empty_class empty_class C)) → pair I (ym_action (ym_label_fence o) empty_class empty_class C) ∈ S" (ax_mp ym_action_set (Lcom12 yq_part_one)))
				(f #"yq_ready G M W N F S I m h → pair I (ym_action (ym_label_fence o) empty_class empty_class C) ∈ S → yq_same G F S I m h (ms I)" yq_perform_fence)
				(e #"pNat I → pAdd I u1 = ms I" yq_add_one)
				(c #"pAdd I u1 = ms I → (yq_same G F S I m h (pAdd I u1) ↔ yq_same G F S I m h (ms I))" (by congr))
				(by taut n p f e c)))
		(theorem F yq_space_one ((G M W N F S I A C class) (m h y set))
			#"yq_ready G M W N F S I m h → yq_part S I (bytes_one (ym_space_load y A C)) → yq_same G F S I m h (pAdd I u1)"
			(proof
				(n #"yq_ready G M W N F S I m h → pNat I" yq_ready_nat)
				(p #"pNat I → yq_part S I (bytes_one (ym_space_load y A C)) → pair I (ym_space_load y A C) ∈ S" (ax_mp ym_action_set (Lcom12 yq_part_one)))
				(r #"yq_ready G M W N F S I m h → pair I (ym_space_load y A C) ∈ S → y = ym_domain m ∧ yq_path G F S I m h (ms I) m h" yq_perform_space_load)
				(d #"ym_domain m = ym_domain m" mEqId)
				(s #"yq_path G F S I m h (ms I) m h → ym_domain m = ym_domain m → yq_same G F S I m h (ms I)" (ax_mp (iani set_is_set set_is_set) (Lcom12 yq_path_same)))
				(e #"pNat I → pAdd I u1 = ms I" yq_add_one)
				(c #"pAdd I u1 = ms I → (yq_same G F S I m h (pAdd I u1) ↔ yq_same G F S I m h (ms I))" (by congr))
				(by taut n p r d s e c)))
		# The first action of each pair leaves the memory and the trace unchanged
		(theorem F yq_emit ((G M W N F S I E D C class) (m h y set))
			#"yq_ready G M W N F S I m h → yq_part S I (ym_emit y E D C) → yq_same G F S I m h (pAdd I u2)"
			(proof
				(n #"yq_ready G M W N F S I m h → pNat I" yq_ready_nat)
				(p #"pNat I → yq_part S I (ym_emit y E D C) → pair I (ym_action (ym_label_ex kind_read ym_io ord_rlx y) empty_class empty_class C) ∈ S ∧ pair (ms I) (ym_action (ym_label_ex kind_write ym_io ord_rlx (pr E y)) D empty_class C) ∈ S" (ax_mp (iani ym_action_set ym_action_set) (Lcom12 yq_part_two)))
				(r #"yq_ready G M W N F S I m h → pair I (ym_action (ym_label_ex kind_read ym_io ord_rlx y) empty_class empty_class C) ∈ S → yq_path G F S I m h (ms I) m h" yq_perform_io_read)
				(t #"yq_ready G M W N F S I m h → yq_path G F S I m h (ms I) m h → pNat (ms I) → yq_ready G M W N F S (ms I) m h" yq_path_ready)
				(a #"pNat I → pNat (ms I)" pSuccNat)
				(w #"yq_ready G M W N F S (ms I) m h → pair (ms I) (ym_action (ym_label_ex kind_write ym_io ord_rlx (pr E y)) D empty_class C) ∈ S → yq_same G F S (ms I) m h (ms (ms I))" (yq_perform_io_write yq_pr_set))
				(s #"yq_path G F S I m h (ms I) m h → yq_same G F S (ms I) m h (ms (ms I)) → yq_same G F S I m h (ms (ms I))" (ax_mp mEqId (Lcom12 yq_same_after)))
				(e #"pNat I → pAdd I u2 = ms (ms I)" yq_add_two)
				(c #"pAdd I u2 = ms (ms I) → (yq_same G F S I m h (pAdd I u2) ↔ yq_same G F S I m h (ms (ms I)))" (by congr))
				(by taut n p r t a w s e c)))
		# Coverage of any new addresses can use the domain observed by the load
		(theorem F yq_space_two ((G M W N F S I A C class) (m h y z set))
			#"yq_ready G M W N F S I m h → yq_part S I (ym_two (ym_space_load y A C) (ym_space_store z A C)) → (y = ym_domain m → yq_covered G F (pAdd I u2) m z) → yq_done G F S I m h (pAdd I u2)"
			(proof
				(n #"yq_ready G M W N F S I m h → pNat I" yq_ready_nat)
				(p #"pNat I → yq_part S I (ym_two (ym_space_load y A C) (ym_space_store z A C)) → pair I (ym_space_load y A C) ∈ S ∧ pair (ms I) (ym_space_store z A C) ∈ S" (ax_mp (iani ym_action_set ym_action_set) (Lcom12 yq_part_two)))
				(r #"yq_ready G M W N F S I m h → pair I (ym_space_load y A C) ∈ S → y = ym_domain m ∧ yq_path G F S I m h (ms I) m h" yq_perform_space_load)
				(t #"yq_ready G M W N F S I m h → yq_path G F S I m h (ms I) m h → pNat (ms I) → yq_ready G M W N F S (ms I) m h" yq_path_ready)
				(a #"pNat I → pNat (ms I)" pSuccNat)
				(w #"yq_ready G M W N F S (ms I) m h → pair (ms I) (ym_space_store z A C) ∈ S → yq_covered G F (ms (ms I)) m z → yq_done G F S (ms I) m h (ms (ms I))" yq_perform_space_store)
				(s #"yq_path G F S I m h (ms I) m h → yq_done G F S (ms I) m h (ms (ms I)) → yq_done G F S I m h (ms (ms I))" yq_done_after)
				(e #"pNat I → pAdd I u2 = ms (ms I)" yq_add_two)
				(c #"pAdd I u2 = ms (ms I) → ((yq_covered G F (pAdd I u2) m z → yq_done G F S I m h (pAdd I u2)) ↔ (yq_covered G F (ms (ms I)) m z → yq_done G F S I m h (ms (ms I))))" (by congr))
				(by taut n p r t a w s e c)))
		(theorem F yq_shrink ((G M W N F S I A C class) (m h y z set))
			#"yq_ready G M W N F S I m h → yq_part S I (ym_two (ym_space_load y A C) (ym_space_store z A C)) → z ⊆ y → yq_done G F S I m h (pAdd I u2)"
			(proof
				(p #"yq_ready G M W N F S I m h → yq_part S I (ym_two (ym_space_load y A C) (ym_space_store z A C)) → (y = ym_domain m → yq_covered G F (pAdd I u2) m z) → yq_done G F S I m h (pAdd I u2)" yq_space_two)
				(c #"y = ym_domain m → (z ⊆ y ↔ z ⊆ ym_domain m)" (by congr))
				(s #"z ⊆ ym_domain m → yq_covered G F (pAdd I u2) m z" yq_covered_shrink)
				(by taut p c s)))
	))
