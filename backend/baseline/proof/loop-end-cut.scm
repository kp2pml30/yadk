(define-library (backend baseline proof loop-end-cut)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof labels-end) F) backend/baseline/proof/labels-end:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-cut"))
		(import-unit F backend/baseline/proof/labels-end:F)

		(theorem F pub lce_entry_bits ((Q wff) (M A H B C Z S L class)
				(m #"Q → yi_memory M") (st #"Q → ya_area M A blc_size_arena ∧ ll_state M A H B C Z S"))
			#"Q → pNat L ∧ paLT L Z → yb_bits u40 (ll_entry M C L)"
			(proof
				(g #"Q → ya_area M A blc_size_arena ∧ ll_ground M A H B C Z" (iand (anld st) (Lsyl anlr (anrd st))))
				(t #"Q ∧ (pNat L ∧ paLT L Z) → (ya_area M (pAdd C (pMul L u8)) u8 ∧ pNat (pAdd C (pMul L u8))) ∧ ¬ paLT (yp_field M A blf_pos) (pAdd (pAdd C (pMul L u8)) u8)"
					(ll_entry_there (yz_lift m) (yz_lift g) anr))
				(exp (yz_word_bits (yz_get (yz_lift m) (Lsyl anll t))))))
		(theorem F pub lce_odd ((E class) (bound v set))
			#"yb_bits u40 E ∧ ∃ v ll_set E v → yw_trunc u40 u1 E = u1"
			'(imp (!! opsElim v (exp (Lsyl anl ll_cut_set)))))
		(theorem F pub lce_same_address ((E V W class))
			#"yb_bits u40 E ∧ (ll_set E V ∧ ll_set E W) → V = W"
			'(mEqTrd (opsSym (anrd (Lsyl ll_cut_set (iand anl anrl)))) (anrd (Lsyl ll_cut_set (iand anl anrr)))))
	))
