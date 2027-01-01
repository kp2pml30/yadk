(define-library (backend baseline proof loop-end-length)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof elf-finish-room) F) backend/baseline/proof/elf-finish-room:)
		(prefix (only (backend baseline proof contracts) F) backend/baseline/proof/contracts:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-length"))
		(import-unit F backend/baseline/proof/elf-finish-room:F)
		(import-unit F backend/baseline/proof/contracts:F)

		(theorem F lce_length_cancel ((H I K class))
			#"((pNat H ∧ pNat I) ∧ pNat K) ∧ pAdd H I = pAdd H K → I = K" (proof (by lia :cert ((0 1)))))
		(theorem F pub lce_length ((M A C H End P I class))
			#"ef_layout M A C H End P ∧ (pNat I ∧ P = pAdd H I) → (I = yw_sub u40 P H ∧ P = pAdd H (yw_sub u40 P H)) ∧ ¬ paLT (yw_sub u40 P H) blc_head_size"
			(proof
				(n #"ef_layout M A C H End P → pNat H ∧ pNat (yw_sub u40 P H)" (anld (Lsyl ya_area_size (anrd ef_room))))
				(e #"ef_layout M A C H End P → P = pAdd H (yw_sub u40 P H)" (opsSym (anld (anld ef_room))))
				(i #"ef_layout M A C H End P ∧ (pNat I ∧ P = pAdd H I) → I = yw_sub u40 P H"
					(Lsyl lce_length_cancel (iand (iand (iand (anwl (anld n)) anrl) (anwl (anrd n))) (mEqTrd (opsSym anrr) (anwl e)))))
				(iand (iand i (anwl e)) (anwl (anrd (anld ef_room))))))
		(theorem F pub lce_length_at ((L M A In Stop C Count U J H End Source I R class))
			#"(yr_ok_sink_finish L M A In Stop C Count U J H End Source ∧ (pNat I ∧ yp_field M A blf_pos = pAdd H I)) ∧ ef_patch M R H (yw_sub u40 (yp_field M A blf_pos) H) → (I = yw_sub u40 (yp_field M A blf_pos) H ∧ yp_field M A blf_pos = pAdd H (yw_sub u40 (yp_field M A blf_pos) H)) ∧ (¬ paLT (yw_sub u40 (yp_field M A blf_pos) H) blc_head_size ∧ ya_area R H (yw_sub u40 (yp_field M A blf_pos) H))"
			(proof
				(y #"yr_ok_sink_finish L M A In Stop C Count U J H End Source → ef_layout M A C H End (yp_field M A blf_pos)" ef_layout_of)
				(iand (anld (Lsyl lce_length (iand (Lsyl y anll) anlr)))
					(iand (anrd (Lsyl lce_length (iand (Lsyl y anll) anlr))) (Lsyl anll (Lsyl ef_patch_arena (iand (Lsyl y anll) anr)))))))
	))
