(define-library (backend baseline proof loop-end-guarded)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof loop-end-next) F) backend/baseline/proof/loop-end-next:)
		(prefix (only (backend baseline proof loop-end-cover) F) backend/baseline/proof/loop-end-cover:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-guarded"))
		(import-unit F backend/baseline/proof/loop-end-next:F)
		(import-unit F backend/baseline/proof/loop-end-cover:F)

		(theorem F lce_finish_facts ((Q wff) (O W Y Z In Stop H B Source A C U J M class) (F V N S D P I set) (bound k set)
				(run #"Q → lc_run O W Y F Z In Stop H B Source")
				(between #"Q → lc_between O W Y F Z In A H B C U J M V N S D P I")
				(bases #"Q → pNat In ∧ pNat U") (stop #"Q → yp_field M A blf_next = Stop")
				(open #"Q → yp_field M A blf_open = U") (seen #"Q → yp_field M A blf_blocks_seen = natv Z"))
			#"Q → (((yp_field M A blf_entry_count = mz ∧ yp_field M A blf_pos = pAdd H I) ∧ yp_field M A blf_blocks_seen = natv Z) ∧ ((P = Y ∧ N = mz) ∧ (D = F ∧ ∀ k (pr k mz ∈ D ↔ word_below (natv Z) k))))"
			(proof
				(state #"Q → lc_state O W Y F Z In A H B C U J M V N S D P I mz" (Lsyl lce_state between))
				(count #"Q → yp_field M A blf_entry_count = mz" (Lsyl lce_entry_count (Lsyl lce_rest state)))
				(eof #"Q → P = Y" (lce_eof run between (anld bases) stop))
				(none #"Q → N = mz" (lce_no_arms between (anrd bases) open))
				(iand (iand (iand count (Lsyl lce_pos state)) seen)
					(iand (iand eof none) (!! lce_cover k run (Lsyl lce_after between) none eof)))))

		(theorem F pub lce_guarded ((Q wff) (Prog L Exit Ends O W Y Z In Stop H B Source A C U J M Tr End class)
				(F V N S D P I set) (bound k set)
				(has #"blb_has Prog") (links #"yw_links Prog L ∧ yw_alone L") (exit #"ys_refused ⊆ Exit")
				(m #"is_set M") (tr #"is_set Tr")
				(run #"Q → lc_run O W Y F Z In Stop H B Source")
				(between #"Q → lc_between O W Y F Z In A H B C U J M V N S D P I")
				(ok #"Q → yr_ok_next L M A In Stop C (natv Z) U J H End Source")
				(rows #"Q → yj_rows L Source A") (tables #"Q → yj_tables Source M A")
				(stop #"Q → yp_field M A blf_next = Stop")
				(sink #"(Q ∧ yr_ok_sink_finish L M A In Stop C (natv Z) U J H End Source) ∧ (((yp_field M A blf_entry_count = mz ∧ yp_field M A blf_pos = pAdd H I) ∧ yp_field M A blf_blocks_seen = natv Z) ∧ ((P = Y ∧ N = mz) ∧ (D = F ∧ ∀ k (pr k mz ∈ D ↔ word_below (natv Z) k)))) → yp_at bln_sink_finish (yp_1 A) M Tr ∈ yk_until Prog L (ob_K A H End) Exit Ends"))
			#"Q → yp_at bln_next (yp_1 A) M Tr ∈ yk_until Prog L (ob_K A H End) Exit Ends"
			(proof
				(q #"(((Q ∧ yp_field M A blf_body = mz) ∧ yp_field M A blf_open = U) ∧ yp_field M A blf_blocks_seen = natv Z) ∧ yr_ok_sink_finish L M A In Stop C (natv Z) U J H End Source → Q" (Lsyl anll anll))
				(lce_next has links exit m tr ok rows tables stop
					(Lsyl sink (iand (iand q anr) (!! lce_finish_facts k (Lsyl run q) (Lsyl between q)
						(Lsyl (Lsyl lce_bases ok) q) (Lsyl stop q) (Lsyl anr anll) anlr))))))
	))
