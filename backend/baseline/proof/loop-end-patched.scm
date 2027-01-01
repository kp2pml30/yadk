(define-library (backend baseline proof loop-end-patched)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof loop-end-common) F) backend/baseline/proof/loop-end-common:)
		(prefix (only (backend baseline proof loop-end-length) F) backend/baseline/proof/loop-end-length:)
		(prefix (only (backend baseline proof loop-end-cursors) F) backend/baseline/proof/loop-end-cursors:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-patched"))
		(import-unit F backend/baseline/proof/loop-end-common:F)
		(import-unit F backend/baseline/proof/loop-end-length:F)
		(import-unit F backend/baseline/proof/loop-end-cursors:F)

		(theorem F lce_count ((M A H B C Z S class)) #"ll_state M A H B C Z S → pNat Z"
			(proof
				(g #"ll_state M A H B C Z S → ll_ground M A H B C Z" anlr)
				(anrd (Lsyl anll g))))
		(theorem F pub lce_patched ((Q wff) (L O W Y Z In Stop H B Source A C U J M End R class)
				(F V N S D P I set) (bound r ls b v set) (m #"is_set M")
				(between #"Q → lc_between O W Y F Z In A H B C U J M V N S D P I")
				(sink #"Q → yr_ok_sink_finish L M A In Stop C (natv Z) U J H End Source")
				(pos #"Q → yp_field M A blf_pos = pAdd H I") (none #"Q → N = mz")
				(all #"Q → ∀ r (pr r mz ∈ D ↔ word_below (natv Z) r)")
				(short #"Q → paLT (yw_sub u40 (yp_field M A blf_pos) H) blc_most")
				(patch #"Q → ef_patch M R H (yw_sub u40 (yp_field M A blf_pos) H)"))
			#"Q → ef_ready M R H (yw_sub u40 (yp_field M A blf_pos) H) ∧ ∃ ls (lc_file M A H B C Z S (bytes_slice R H (yw_sub u40 (yp_field M A blf_pos) H)) ls ∧ (is_set (lc_layout ls Z) ∧ ∀ b ∀ v (pair b v ∈ lc_labels ls Z ↔ word_below (natv Z) b ∧ ll_set (ll_entry M C b) v)))"
			(proof
				(s #"Q → lc_state O W Y F Z In A H B C U J M V N S D P I mz" (Lsyl lce_state between))
				(t #"Q → lc_rest O W Y F Z A C U J M V N S D P I mz" (Lsyl lce_rest s))
				(y #"Q → ll_state M A H B C (natv Z) S" (Lsyl lce_label_state s))
				(g #"Q → yi_memory M ∧ ya_area M A blc_size_arena" (Lsyl anll (Lsyl ef_layout_of sink)))
				(w #"Q → (I = yw_sub u40 (yp_field M A blf_pos) H ∧ yp_field M A blf_pos = pAdd H (yw_sub u40 (yp_field M A blf_pos) H)) ∧ (¬ paLT (yw_sub u40 (yp_field M A blf_pos) H) blc_head_size ∧ ya_area R H (yw_sub u40 (yp_field M A blf_pos) H))"
					(Lsyl lce_length_at (iand (iand sink (iand (Lsyl lce_i_nat s) pos)) patch)))
				(!! lce_common r ls b v (iand (La1i m) (anld g)) (iand (anrd g) y) (Lsyl lce_sites t) none
					(Lsyl lce_known t) all (Lsyl lce_count y) (Lsyl lce_open between)
					(Lsyl anlr w) (iand (Lsyl anll w) short) (Lsyl anrl w) patch (Lsyl anrr w))))
	))
