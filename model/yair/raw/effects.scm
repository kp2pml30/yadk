(define-library (model yair raw effects)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw perform) F) model/yair/raw/perform:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/effects"))
		(import-unit F model/yair/raw/perform:F)
		(theorem F yq_perform_fence ((G M W N F S I D Q C class) (m h o set))
			#"yq_ready G M W N F S I m h → pair I (ym_action (ym_label_fence o) D Q C) ∈ S → yq_same G F S I m h (ms I)"
			(proof
				(w #"a ∈ ex_W G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_write" in_ex_W)
				(f #"a ∈ ex_F G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_fence" in_ex_F)
				(n #"a ∈ ex_W G → ¬ a ∈ ex_F G" ex_W_not_F)
				(r #"yq_act (ym_action (ym_label_fence o) D Q C) m h m h" (yq_fence set_is_set))
				(s #"yq_ready G M W N F S i m h → bytes_at S i z → z = ym_action (ym_label_fence o) D Q C → bytes_at F i a → ¬ a ∈ ex_W G → yq_act (ym_action (ym_label_fence o) D Q C) m h m h → yq_same G F S i m h (ms i)" yq_perform_skip)
				(c #"i = I → (yq_same G F S i m h (ms i) ↔ yq_same G F S I m h (ms I))" (by congr))
				(b #"T. → i = I → yq_ready G M W N F S i m h → bytes_at S i z → z = ym_action (ym_label_fence o) D Q C → bytes_at F i a → ex_kind G a = kind_fence → ex_loc G a = mz → ex_val G a = mz → yq_same G F S I m h (ms I)" (by taut w f n r s c))
				(ax_mp tru (!! yq_perform i z a ym_fence_set ym_no_set set_is_set ym_no_set ym_no_set b))))
		# A read of the trace or the mapping observes the current value and changes neither
		(theorem F yq_effect_read ((G M W N F S I L X A class) (m h i z a y set)
				(v #"yq_inv G F i m h → yq_special G F i L X") (r #"y = X → yq_act A m h m h"))
			#"T. → i = I → yq_ready G M W N F S i m h → bytes_at S i z → z = A → bytes_at F i a → ex_kind G a = kind_read → ex_loc G a = L → ex_val G a = y → y = X ∧ yq_path G F S I m h (ms I) m h"
			(proof
				(g #"yq_ready G M W N F S i m h → yq_graph G M W N F" yq_ready_graph)
				(u #"yq_ready G M W N F S i m h → yq_inv G F i m h" yq_ready_inv)
				(k #"yq_graph G M W N F → bytes_at F i a → ex_kind G a = kind_read → a ∈ ex_R G ∧ raw_own G a" yq_graph_read)
				(x #"yq_graph G M W N F → bytes_at F i a → yq_special G F i L X → a ∈ ex_R G ∧ ex_loc G a = L → ex_val G a = X" yq_special_here)
				(e #"ex_val G a = y → ex_val G a = X → y = X" Teqtr3)
				(n #"a ∈ ex_R G → ¬ a ∈ ex_W G" ex_R_not_W)
				(t #"yq_graph G M W N F → bytes_at F i a → yq_inv G F i m h → ¬ a ∈ ex_W G → yq_inv G F (ms i) m h" yq_inv_step)
				(d #"z = A → (yq_act z m h m h ↔ yq_act A m h m h)" (by congr))
				(p #"bytes_at S i z → yq_act z m h m h → yq_inv G F (ms i) m h → yq_path G F S i m h (ms i) m h" yq_path_one_set)
				(c #"i = I → (yq_path G F S i m h (ms i) m h ↔ yq_path G F S I m h (ms I) m h)" (by congr))
				(by taut v r g u k x e n t d p c)))
		(theorem F yq_perform_io_read ((G M W N F S I C class) (m h y set))
			#"yq_ready G M W N F S I m h → pair I (ym_action (ym_label_ex kind_read ym_io ord_rlx y) empty_class empty_class C) ∈ S → yq_path G F S I m h (ms I) m h"
			(proof
				(b #"T. → i = I → yq_ready G M W N F S i m h → bytes_at S i z → z = ym_action (ym_label_ex kind_read ym_io ord_rlx y) empty_class empty_class C → bytes_at F i a → ex_kind G a = kind_read → ex_loc G a = ym_io → ex_val G a = y → y = h ∧ yq_path G F S I m h (ms I) m h" (yq_effect_read yq_inv_io yq_io_read_set))
				(k #"yq_ready G M W N F S I m h → pair I (ym_action (ym_label_ex kind_read ym_io ord_rlx y) empty_class empty_class C) ∈ S → y = h ∧ yq_path G F S I m h (ms I) m h" (ax_mp tru (!! yq_perform i z a ym_read_set ym_io_set ym_rlx_set set_is_set ym_yes_set b)))
				(by taut k)))
		(theorem F yq_perform_space_load ((G M W N F S I Q C class) (m h y set))
			#"yq_ready G M W N F S I m h → pair I (ym_space_load y Q C) ∈ S → y = ym_domain m ∧ yq_path G F S I m h (ms I) m h"
			(proof
				(b #"T. → i = I → yq_ready G M W N F S i m h → bytes_at S i z → z = ym_space_load y Q C → bytes_at F i a → ex_kind G a = kind_read → ex_loc G a = ym_space → ex_val G a = y → y = ym_domain m ∧ yq_path G F S I m h (ms I) m h" (yq_effect_read yq_inv_space yq_space_read_set))
				(ax_mp tru (!! yq_perform i z a ym_read_set ym_space_set ym_acq_set set_is_set ym_yes_set b))))
		(theorem F yq_perform_io_write_set ((G M W N F S I D C class) (m h x set))
			#"yq_ready G M W N F S I m h → pair I (ym_action (ym_label_ex kind_write ym_io ord_rlx x) D empty_class C) ∈ S → yq_same G F S I m h (ms I)"
			(proof
				(g #"yq_ready G M W N F S i m h → yq_graph G M W N F" yq_ready_graph)
				(u #"yq_ready G M W N F S i m h → yq_inv G F i m h" yq_ready_inv)
				(k #"yq_graph G M W N F → bytes_at F i a → ex_kind G a = kind_write → a ∈ ex_W G ∧ raw_own G a" yq_graph_write)
				(t #"yq_graph G M W N F → bytes_at F i a → yq_inv G F i m h → a ∈ ex_W G → ex_loc G a = ym_io → ex_val G a = x → yq_inv G F (ms i) m x" yq_inv_store_io)
				(r #"yq_act (ym_action (ym_label_ex kind_write ym_io ord_rlx x) D empty_class C) m h m x" yq_io_write_set)
				(s #"is_set m ∧ is_set x" (iani set_is_set set_is_set))
				(e #"ym_domain m = ym_domain m" mEqId)
				(p #"bytes_at S i z → z = ym_action (ym_label_ex kind_write ym_io ord_rlx x) D empty_class C → yq_act (ym_action (ym_label_ex kind_write ym_io ord_rlx x) D empty_class C) m h m x → yq_inv G F (ms i) m x → is_set m ∧ is_set x → ym_domain m = ym_domain m → yq_same G F S i m h (ms i)" yq_perform_same)
				(c #"i = I → (yq_same G F S i m h (ms i) ↔ yq_same G F S I m h (ms I))" (by congr))
				(b #"T. → i = I → yq_ready G M W N F S i m h → bytes_at S i z → z = ym_action (ym_label_ex kind_write ym_io ord_rlx x) D empty_class C → bytes_at F i a → ex_kind G a = kind_write → ex_loc G a = ym_io → ex_val G a = x → yq_same G F S I m h (ms I)" (by taut g u k t r s e p c))
				(ax_mp tru (!! yq_perform i z a ym_write_set ym_io_set ym_rlx_set set_is_set ym_yes_set b))))
		# A trace entry is a pair even if its event is given as a class
		(theorem F yq_pr_set ((A B class)) #"is_set (pr A B)" (proof (s #"is_set (pair A B)" ym_pair_set) s))
		(theorem F yq_perform_io_write ((G M W N F S I X D C class) (m h set) (hx #"is_set X"))
			#"yq_ready G M W N F S I m h → pair I (ym_action (ym_label_ex kind_write ym_io ord_rlx X) D empty_class C) ∈ S → yq_same G F S I m h (ms I)"
			(proof
				(w #"yq_ready G M W N F S I m h → pair I (ym_action (ym_label_ex kind_write ym_io ord_rlx x) D empty_class C) ∈ S → yq_same G F S I m h (ms I)" yq_perform_io_write_set)
				(c #"x = X → (pair I (ym_action (ym_label_ex kind_write ym_io ord_rlx x) D empty_class C) ∈ S ↔ pair I (ym_action (ym_label_ex kind_write ym_io ord_rlx X) D empty_class C) ∈ S)" (by congr))
				(k #"x = X → yq_ready G M W N F S I m h → pair I (ym_action (ym_label_ex kind_write ym_io ord_rlx X) D empty_class C) ∈ S → yq_same G F S I m h (ms I)" (by taut w c))
				(ax_mp hx (!! eex x k))))
		(theorem F yq_perform_space_store ((G M W N F S I Q C class) (m h z set))
			#"yq_ready G M W N F S I m h → pair I (ym_space_store z Q C) ∈ S → yq_covered G F (ms I) m z → yq_done G F S I m h (ms I)"
			(proof
				(g #"yq_ready G M W N F S i m h → yq_graph G M W N F" yq_ready_graph)
				(u #"yq_ready G M W N F S i m h → yq_inv G F i m h" yq_ready_inv)
				(k #"yq_graph G M W N F → bytes_at F i a → ex_kind G a = kind_write → a ∈ ex_W G ∧ raw_own G a" yq_graph_write)
				(t #"yq_graph G M W N F → bytes_at F i a → yq_inv G F i m h → a ∈ ex_W G → ex_loc G a = ym_space → ex_val G a = z → yq_covered G F (ms i) m z → yq_inv G F (ms i) (yq_remap m z) h" yq_inv_store_space)
				(r #"yq_act (ym_space_store z Q C) m h (yq_remap m z) h" (ax_mp mEqId yq_space_write_set))
				(d #"v = ym_space_store z Q C → (yq_act v m h (yq_remap m z) h ↔ yq_act (ym_space_store z Q C) m h (yq_remap m z) h)" (by congr))
				(s #"is_set (yq_remap m z) ∧ is_set h" (iani (yq_remap_set set_is_set set_is_set) set_is_set))
				(p #"bytes_at S i v → yq_act v m h (yq_remap m z) h → yq_inv G F (ms i) (yq_remap m z) h → is_set (yq_remap m z) ∧ is_set h → yq_done G F S i m h (ms i)" yq_done_one)
				(c #"i = I → ((yq_covered G F (ms i) m z → yq_done G F S i m h (ms i)) ↔ (yq_covered G F (ms I) m z → yq_done G F S I m h (ms I)))" (by congr))
				(b #"T. → i = I → yq_ready G M W N F S i m h → bytes_at S i v → v = ym_space_store z Q C → bytes_at F i a → ex_kind G a = kind_write → ex_loc G a = ym_space → ex_val G a = z → yq_covered G F (ms I) m z → yq_done G F S I m h (ms I)" (by taut g u k t r d s p c))
				(ax_mp tru (!! yq_perform i v a ym_write_set ym_space_set ym_rel_set set_is_set ym_yes_set b))))
	))
