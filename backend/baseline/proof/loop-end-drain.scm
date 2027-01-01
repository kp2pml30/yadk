(define-library (backend baseline proof loop-end-drain)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof loop-end-refusal) F) backend/baseline/proof/loop-end-refusal:)
		(prefix (only (backend baseline proof elf-finish-drain) F) backend/baseline/proof/elf-finish-drain:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-drain"))
		(import-unit F backend/baseline/proof/loop-end-refusal:F)
		(import-unit F backend/baseline/proof/elf-finish-drain:F)

		(theorem F pub lce_drain_in ((B Tr A H Len End class)) #"ef_loop B Tr A H Len ⊆ ob_K A H End"
			(proof
				(o #"x ∈ ef_loop B Tr A H Len ↔ ∃ q ∃ z (zOp q z x ∧ (q = bln_drain ∧ ∃ i ∃ h (z = pair (rl_3 i A Len) (pair B h) ∧ ef_cursor (bytes_slice B H Len) Len Tr i h)))" (bitr set_mem (!! relationBit q z)))
				(k #"zOp q z x ∧ (q = bln_drain ∧ ∃ i ∃ h (z = pair (rl_3 i A Len) (pair B h) ∧ ef_cursor (bytes_slice B H Len) Len Tr i h)) → x ∈ ob_K A H End"
					(Lsyl (lce_block_at lce_in_drain) (iand anl anrl)))
				(!! ax_gen x (Lsyl (!! eex q (!! eex z k)) (bi1i o)))))
		(theorem F pub lce_drain ((Q wff) (Prog L M Tr A H Len End E J class) (m set)
				(has #"blb_has Prog") (links #"yw_links Prog L") (tr #"is_set Tr")
				(buffer #"Q → ef_buffer M m A H Len") (exit #"Q → ef_exits M Tr H Len ⊆ E"))
			#"Q → yp_at bln_drain (rl_3 mz A Len) m Tr ∈ yk_until Prog L (ob_K A H End) E J"
			(proof
				(p #"Q → yk_part Prog L (ef_loop m Tr A H Len) (ef_loop m Tr A H Len) (ef_exits M Tr H Len)"
					(Lsyl (!! yk_part_by q y v w t (ef_drain_block has links)) buffer))
				(closed #"Q → ef_loop m Tr A H Len ⊆ yk_until Prog L (ob_K A H End) E J"
					(Lsyl lce_part_until (iand (iand (La1i lce_drain_in) exit) p)))
				(sylc sub_mem closed (Lsyl ef_loop_zero (iand (Lsyl (anld ef_buffer_size) buffer) (La1i tr))))))
	))
