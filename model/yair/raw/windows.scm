(define-library (model yair raw windows)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw pairs) F) model/yair/raw/pairs:)
		(prefix (only (model yair raw octets) F) model/yair/raw/octets:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/windows"))
		(import-unit F model/yair/raw/pairs:F)
		(import-unit F model/yair/raw/octets:F)
		# The fill uses the memory after the change of domain
		(theorem F yq_done_then_fill ((G M W N F S I J Z B C class) (m h p k w set))
			#"yq_ready G M W N F S I m h ∧ pNat J ∧ yq_part S J w ∧ ym_fill p k Z B C w → yq_done G F S I m h J → yq_done G F S I m h (pAdd J k)"
			(proof
				(t #"yq_ready G M W N F S I m h → yq_path G F S I m h J v r → pNat J → yq_ready G M W N F S J v r" yq_path_ready)
				(f #"yq_ready G M W N F S J v r → yq_part S J w → ym_fill p k Z B C w → ym_mapped v p k ∧ yq_same G F S J v r (pAdd J k)" yq_perform_fill)
				(d #"yq_same G F S J v r (pAdd J k) → yq_done G F S J v r (pAdd J k)" yq_same_done)
				(b #"yq_ready G M W N F S I m h ∧ pNat J ∧ yq_part S J w ∧ ym_fill p k Z B C w → yq_path G F S I m h J v r → yq_done G F S J v r (pAdd J k)" (by taut t f d))
				(!! yq_done_chain v r b)))
		# The fill in W covers new addresses before any later load
		(theorem F yq_map_pair ((G M W N F S I A B C class) (m h p k y z w set))
			#"yq_ready G M W N F S I m h → yq_part S I (ym_two (ym_space_load y A C) (ym_space_store z A C)) → yq_part S (pAdd I u2) w → z = union_class y (ym_window p k) → ym_fill p k (seq_rep mz k) B C w → pNat (pAdd I u2) ∧ pNat k → yq_done G F S I m h (pAdd I u2)"
			(proof
				(g #"yq_ready G M W N F S I m h → yq_graph G M W N F" yq_ready_graph)
				(i #"yq_ready G M W N F S I m h → yq_included S W" yq_ready_included)
				(u #"yq_part S (pAdd I u2) w → yq_included S W → yq_part W (pAdd I u2) w" yq_part_included)
				(c #"yq_graph G M W N F → pNat (pAdd I u2) ∧ pNat k → y = ym_domain m → z = union_class y (ym_window p k) → ym_fill p k (seq_rep mz k) B C w → yq_part W (pAdd I u2) w → yq_covered G F (pAdd I u2) m z" yq_covered_mmap)
				(s #"yq_ready G M W N F S I m h → yq_part S I (ym_two (ym_space_load y A C) (ym_space_store z A C)) → (y = ym_domain m → yq_covered G F (pAdd I u2) m z) → yq_done G F S I m h (pAdd I u2)" yq_space_two)
				(by taut g i u c s)))
		(theorem F yq_map ((G M W N F S I A B C class) (m h p k y z w set))
			#"yq_ready G M W N F S I m h → yq_part S I (bytes_cat (ym_two (ym_space_load y A C) (ym_space_store z A C)) u2 w) → z = union_class y (ym_window p k) → ym_fill p k (seq_rep mz k) B C w → pNat k → yq_done G F S I m h (pAdd I (pAdd u2 k))"
			(proof
				(n #"yq_ready G M W N F S I m h → pNat I" yq_ready_nat)
				(t #"pNat u2" tu2)
				(j #"pNat I → pNat u2 → pNat (pAdd I u2)" pAddNat)
				(l #"yq_part S I (bytes_cat (ym_two (ym_space_load y A C) (ym_space_store z A C)) u2 w) → yq_part S I (ym_two (ym_space_load y A C) (ym_space_store z A C))" yq_part_left)
				(r #"pNat I ∧ pNat u2 → yq_part S I (bytes_cat (ym_two (ym_space_load y A C) (ym_space_store z A C)) u2 w) → yq_part S (pAdd I u2) w" yq_part_right)
				(s #"yq_ready G M W N F S I m h → yq_part S I (ym_two (ym_space_load y A C) (ym_space_store z A C)) → yq_part S (pAdd I u2) w → z = union_class y (ym_window p k) → ym_fill p k (seq_rep mz k) B C w → pNat (pAdd I u2) ∧ pNat k → yq_done G F S I m h (pAdd I u2)" yq_map_pair)
				(d #"yq_ready G M W N F S I m h ∧ pNat (pAdd I u2) ∧ yq_part S (pAdd I u2) w ∧ ym_fill p k (seq_rep mz k) B C w → yq_done G F S I m h (pAdd I u2) → yq_done G F S I m h (pAdd (pAdd I u2) k)" yq_done_then_fill)
				(a #"pNat I ∧ pNat u2 ∧ pNat k → pAdd (pAdd I u2) k = pAdd I (pAdd u2 k)" yq_add_assoc)
				(e #"pAdd (pAdd I u2) k = pAdd I (pAdd u2 k) → (yq_done G F S I m h (pAdd (pAdd I u2) k) ↔ yq_done G F S I m h (pAdd I (pAdd u2 k)))" (by congr))
				(by taut n t j l r s d a e)))
		(theorem F yq_unmap ((G M W N F S I A C class) (m h p k y z set))
			#"yq_ready G M W N F S I m h → yq_part S I (ym_two (ym_space_load y A C) (ym_space_store z A C)) → z = minus_class y (ym_window p k) → yq_done G F S I m h (pAdd I u2)"
			(proof
				(s #"minus_class y (ym_window p k) ⊆ y" minus_sub)
				(c #"z = minus_class y (ym_window p k) → (z ⊆ y ↔ minus_class y (ym_window p k) ⊆ y)" (by congr))
				(d #"yq_ready G M W N F S I m h → yq_part S I (ym_two (ym_space_load y A C) (ym_space_store z A C)) → z ⊆ y → yq_done G F S I m h (pAdd I u2)" yq_shrink)
				(by taut s c d)))
	))
