(define-library (model yair raw batchfr)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw batchrf) F) model/yair/raw/batchrf:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/batchfr"))
		(import-unit F model/yair/raw/batchrf:F)
		# No write of the location comes between the source and the read
		(theorem F yg_base_rf_gap ((G M W N class) (t z r w set))
			#"yg_base G t M W N → related (ex_rf G) z r → related (ex_po G) z w ∧ related (ex_po G) w r → ¬ yc_write W (yc_right w) (ex_loc G r)"
			(proof
				(f #"yg_base G t M W N → (related (ex_rf G) z r ↔ (r ∈ ex_thread G t ∧ r ∈ ex_R G) ∧ ((z ∈ ex_init G ∧ ex_loc G z = ex_loc G r ∧ yc_clear W (yc_right r) (ex_loc G r)) ∨ (z ∈ ex_thread G t ∧ yc_latest W (yc_right r) (ex_loc G r) (yc_right z))))" yg_base_rf)
				(o #"yg_base G t M W N → related (ex_po G) z w → w ∈ ex_thread G t" yg_base_po_target)
				(n #"yg_base G t M W N → w ∈ ex_thread G t → pNat (yc_right w)" (syl6 anl yg_base_order_key))
				(p #"yg_base G t M W N → z ∈ ex_thread G t ∧ w ∈ ex_thread G t → (paLT (yc_right z) (yc_right w) ↔ related (ex_po G) z w)" yg_base_po_own)
				(q #"yg_base G t M W N → w ∈ ex_thread G t ∧ r ∈ ex_thread G t → (paLT (yc_right w) (yc_right r) ↔ related (ex_po G) w r)" yg_base_po_own)
				(c #"yc_clear W (yc_right r) (ex_loc G r) → pNat (yc_right w) ∧ paLT (yc_right w) (yc_right r) → ¬ yc_write W (yc_right w) (ex_loc G r)" yc_clear_excludes)
				(l #"yc_latest W (yc_right r) (ex_loc G r) (yc_right z) → pNat (yc_right w) ∧ paLT (yc_right w) (yc_right r) ∧ paLT (yc_right z) (yc_right w) → ¬ yc_write W (yc_right w) (ex_loc G r)" yc_latest_excludes)
				(by taut f o n p q c l)))
		(theorem F yg_base_fr_along ((G M W N class) (t z r w set))
			#"yg_base G t M W N → related (ex_rf G) z r ∧ related (ex_mo G) z w → related (ex_po G) r w"
			(proof
				(f #"yg_base G t M W N → related (ex_rf G) z r → (z ∈ ex_W G ∧ r ∈ ex_R G) ∧ (ex_loc G z = ex_loc G r ∧ ex_val G z = ex_val G r)" yg_base_rf_at)
				(m #"yg_base G t M W N → (related (ex_mo G) z w ↔ related (ex_po G) z w ∧ (z ∈ ex_W G ∧ w ∈ ex_W G) ∧ ex_loc G z = ex_loc G w)" yg_base_mo)
				(l #"ex_loc G z = ex_loc G w → ex_loc G z = ex_loc G r → ex_loc G w = ex_loc G r" Teqtr3)
				(o #"yg_base G t M W N → related (ex_po G) z w → w ∈ ex_thread G t" yg_base_po_target)
				(a #"yg_base G t M W N → w ∈ ex_thread G t → (yc_write W (yc_right w) (ex_loc G r) ↔ w ∈ ex_W G ∧ ex_loc G w = ex_loc G r)" yg_base_own_write)
				(g #"yg_base G t M W N → related (ex_rf G) z r → related (ex_po G) z w ∧ related (ex_po G) w r → ¬ yc_write W (yc_right w) (ex_loc G r)" yg_base_rf_gap)
				(b #"yg_base G t M W N → related (ex_rf G) z r ∧ related (ex_mo G) z w → ¬ related (ex_po G) w r" (by taut f m l o a g))
				(s #"yg_base G t M W N → related (ex_rf G) z r → related (ex_po G) z r" yg_base_rf_po)
				(d #"yg_base G t M W N → related (ex_po G) z r → r ∈ ex_thread G t" yg_base_po_target)
				(n #"r ∈ ex_R G → ¬ r ∈ ex_W G" ex_R_not_W)
				(e #"r = w → (r ∈ ex_W G ↔ w ∈ ex_W G)" (by congr))
				(p #"yg_base G t M W N → r ∈ ex_thread G t ∧ w ∈ ex_thread G t ∧ ¬ r = w → related (ex_po G) r w ∨ related (ex_po G) w r" yg_base_po_ordered)
				(by taut f m o b s d n e p)))
		(theorem F yg_base_fr_po ((G M W N class) (t r w set))
			#"yg_base G t M W N → related (ex_fr G) r w → related (ex_po G) r w"
			(proof
				(f #"related (ex_fr G) r w ↔ ∃ z (related (ex_rf G) z r ∧ related (ex_mo G) z w)" (!! related_ex_fr z))
				(h #"yg_base G t M W N → (∃ z (related (ex_rf G) z r ∧ related (ex_mo G) z w)) → related (ex_po G) r w" (!! opsElim z yg_base_fr_along))
				(by taut f h)))))
