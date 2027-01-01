(define-library (backend baseline proof loop-end-file)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof loop-end-slice) F) backend/baseline/proof/loop-end-slice:)
		(prefix (only (backend baseline proof loop-end-witnesses) F) backend/baseline/proof/loop-end-witnesses:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-file"))
		(import-unit F backend/baseline/proof/loop-end-slice:F)
		(import-unit F backend/baseline/proof/loop-end-witnesses:F)

		(theorem F pub lce_graph_bound ((Q wff) (W M A H B C Z S D I L class) (bound l v set)
				(m #"Q → yi_memory M") (st #"Q → ya_area M A blc_size_arena ∧ ll_state M A H B C (natv Z) S")
				(known #"Q → lc_known W M C Z D I mz") (short #"Q → paLT (x_addr I) elf_codeEnd")
				(prefix #"Q → lce_prefix M C L (natv Z)"))
			#"Q → ∀ l ∀ v (pair l v ∈ lc_labels L Z → paLT v elf_codeEnd)"
			(proof
				(bits #"Q → word_below (natv Z) l → yb_bits u40 (ll_entry M C l)"
					(exp (sylc (lce_entry_bits m st) anl (iand (word_belowNat anr) (Lsyl anr anr)))))
				(e #"Q → (pair l v ∈ lc_labels L Z ↔ word_below (natv Z) l ∧ ll_set (ll_entry M C l) v)" (lce_exact prefix bits))
				(!! iald l (!! iald v (exp (anrd (sylc (!! lce_entry_bound l v) (anwl (iand known short)) (mpbid (anwl e) anr))))))))
		(theorem F pub lce_file ((Q wff) (W M A H B C Z S U N D I L R K class) (bound l set)
				(mem #"Q → is_set M ∧ yi_memory M") (st #"Q → ya_area M A blc_size_arena ∧ ll_state M A H B C (natv Z) S")
				(sites #"Q → lc_sites M U Z S N") (none #"Q → N = mz")
				(known #"Q → lc_known W M C Z D I mz") (all #"Q → ∀ l (pr l mz ∈ D ↔ word_below (natv Z) l)")
				(prefix #"Q → lce_prefix M C L (natv Z)")
				(pos #"Q → yp_field M A blf_pos = pAdd H K") (size #"Q → I = K ∧ paLT K blc_most")
				(patch #"Q → ef_patch M R H K") (area #"Q → ya_area R H K"))
			#"Q → lc_file M A H B C Z S (bytes_slice R H K) L"
			(proof
				(n #"Q → pNat H ∧ pNat K" (anld (Lsyl ya_area_size area)))
				(c #"I = K → (paLT (x_addr I) elf_codeEnd ↔ paLT (x_addr K) elf_codeEnd)" (by congr))
				(s #"Q → paLT (x_addr I) elf_codeEnd" (mpbird (Lsyl c (anld size)) (Lsyl lce_short (iand (anrd n) (anrd size)))))
				(y #"Q → sx_isLabels L ∧ abs_lb L" (Lsyl lce_prefix_labels prefix))
				(f #"Q → ll_fits M H (yp_field M A blf_pos) B C (natv Z) S (lce_window M H (yp_field M A blf_pos)) (lc_labels L Z)"
					(!! lce_fits l (anrd mem) st sites none known all prefix))
				(iand (iand (Lsyl lce_slice_bounds (iand (iand (anld patch) area) (iand pos (anrd size))))
					(iand y (!! lce_graph_bound l v (anrd mem) st known s prefix)))
					(!! lce_witnesses x t (iand (anld mem) (anld y)) (iand n pos) patch f))))
	))
