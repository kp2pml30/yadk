(define-library (model yair raw buffers)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw octets) F) model/yair/raw/octets:)
		(prefix (only (model yair raw pairs) F) model/yair/raw/pairs:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/buffers"))
		(import-unit F model/yair/raw/octets:F)
		(import-unit F model/yair/raw/pairs:F)
		(theorem F yq_buffer_end ((G F S I K J class) (m h set))
			#"pNat I ∧ pNat K ∧ pNat J → yq_same G F S I m h (pAdd (pAdd I K) J) → yq_same G F S I m h (pAdd I (pAdd K J))"
			(proof
				(e #"pNat I ∧ pNat K ∧ pNat J → pAdd (pAdd I K) J = pAdd I (pAdd K J)" yq_add_assoc)
				(c #"pAdd (pAdd I K) J = pAdd I (pAdd K J) → (yq_same G F S I m h (pAdd (pAdd I K) J) ↔ yq_same G F S I m h (pAdd I (pAdd K J)))" (by congr))
				(by taut e c)))
		# For read and getdents64 the buffer is mapped at the fill, hence before the event too
		(theorem F yq_fill_after ((G M W N F S I J Z A C class) (m h p k w set))
			#"yq_ready G M W N F S I m h → yq_same G F S I m h J → pNat J → yq_part S J w → ym_fill p k Z A C w → ym_mapped m p k ∧ yq_same G F S I m h (pAdd J k)"
			(proof
				(r #"yq_ready G M W N F S I m h → yq_path G F S I m h J v u → pNat J → yq_ready G M W N F S J v u" yq_path_ready)
				(f #"yq_ready G M W N F S J v u → yq_part S J w → ym_fill p k Z A C w → ym_mapped v p k ∧ yq_same G F S J v u (pAdd J k)" yq_perform_fill)
				(a #"is_set p" set_is_set)
				(d #"ym_domain v = ym_domain m → is_set p → ym_mapped v p k → ym_mapped m p k" yq_domain_mapped)
				(s #"yq_path G F S I m h J v u → ym_domain v = ym_domain m → yq_same G F S J v u (pAdd J k) → yq_same G F S I m h (pAdd J k)" yq_same_after)
				(b #"yq_ready G M W N F S I m h → yq_path G F S I m h J v u ∧ ym_domain v = ym_domain m → pNat J → yq_part S J w → ym_fill p k Z A C w → ym_mapped m p k ∧ yq_same G F S I m h (pAdd J k)" (by taut r f a d s))
				(!! yq_same_elim v u b)))
		(theorem F yq_emit_fill ((G M W N F S I E D C Z A class) (m h p k y w set))
			#"yq_ready G M W N F S I m h → yq_part S I (bytes_cat (ym_emit y E D C) u2 w) → ym_fill p k Z A C w → pNat k → ym_mapped m p k ∧ yq_same G F S I m h (pAdd I (pAdd u2 k))"
			(proof
				(i #"yq_ready G M W N F S I m h → pNat I" yq_ready_nat)
				(t #"pNat u2" tu2)
				(j #"pNat I → pNat u2 → pNat (pAdd I u2)" pAddNat)
				(l #"yq_part S I (bytes_cat (ym_emit y E D C) u2 w) → yq_part S I (ym_emit y E D C)" yq_part_left)
				(r #"pNat I ∧ pNat u2 → yq_part S I (bytes_cat (ym_emit y E D C) u2 w) → yq_part S (pAdd I u2) w" yq_part_right)
				(e #"yq_ready G M W N F S I m h → yq_part S I (ym_emit y E D C) → yq_same G F S I m h (pAdd I u2)" yq_emit)
				(f #"yq_ready G M W N F S I m h → yq_same G F S I m h (pAdd I u2) → pNat (pAdd I u2) → yq_part S (pAdd I u2) w → ym_fill p k Z A C w → ym_mapped m p k ∧ yq_same G F S I m h (pAdd (pAdd I u2) k)" yq_fill_after)
				(s #"pNat I ∧ pNat u2 ∧ pNat k → yq_same G F S I m h (pAdd (pAdd I u2) k) → yq_same G F S I m h (pAdd I (pAdd u2 k))" yq_buffer_end)
				(by taut i t j l r e f s)))
		# For write the loads precede the event
		(theorem F yq_emit_after ((G M W N F S I J E D C class) (m h y set))
			#"yq_ready G M W N F S I m h → pNat J → yq_part S J (ym_emit y E D C) → yq_same G F S I m h J → yq_same G F S I m h (pAdd J u2)"
			(proof
				(r #"yq_ready G M W N F S I m h → yq_path G F S I m h J v u → pNat J → yq_ready G M W N F S J v u" yq_path_ready)
				(e #"yq_ready G M W N F S J v u → yq_part S J (ym_emit y E D C) → yq_same G F S J v u (pAdd J u2)" yq_emit)
				(b #"yq_ready G M W N F S I m h ∧ pNat J ∧ yq_part S J (ym_emit y E D C) → yq_path G F S I m h J v u ∧ ym_domain v = ym_domain m → yq_same G F S J v u (pAdd J u2)" (by taut r e))
				(exp (exp (!! yq_same_chain v u b)))))
		(theorem F yq_take_emit ((G M W N F S I E D C Z A class) (m h p k y w set))
			#"yq_ready G M W N F S I m h → yq_part S I (bytes_cat w k (ym_emit y E D C)) → ym_take p k Z A C w → pNat k → ym_mapped m p k ∧ yq_same G F S I m h (pAdd I (pAdd k u2))"
			(proof
				(i #"yq_ready G M W N F S I m h → pNat I" yq_ready_nat)
				(t #"pNat u2" tu2)
				(j #"pNat I → pNat k → pNat (pAdd I k)" pAddNat)
				(l #"yq_part S I (bytes_cat w k (ym_emit y E D C)) → yq_part S I w" yq_part_left)
				(r #"pNat I ∧ pNat k → yq_part S I (bytes_cat w k (ym_emit y E D C)) → yq_part S (pAdd I k) (ym_emit y E D C)" yq_part_right)
				(f #"yq_ready G M W N F S I m h → yq_part S I w → ym_take p k Z A C w → ym_mapped m p k ∧ yq_same G F S I m h (pAdd I k)" yq_perform_take)
				(e #"yq_ready G M W N F S I m h → pNat (pAdd I k) → yq_part S (pAdd I k) (ym_emit y E D C) → yq_same G F S I m h (pAdd I k) → yq_same G F S I m h (pAdd (pAdd I k) u2)" yq_emit_after)
				(s #"pNat I ∧ pNat k ∧ pNat u2 → yq_same G F S I m h (pAdd (pAdd I k) u2) → yq_same G F S I m h (pAdd I (pAdd k u2))" yq_buffer_end)
				(by taut i t j l r f e s)))
	))
