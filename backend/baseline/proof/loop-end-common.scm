(define-library (backend baseline proof loop-end-common)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof loop-end-file) F) backend/baseline/proof/loop-end-file:)
		(prefix (only (backend baseline proof loop-end-trie) F) backend/baseline/proof/loop-end-trie:)
		(prefix (only (backend baseline proof loop-end-ready) F) backend/baseline/proof/loop-end-ready:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-common"))
		(import-unit F backend/baseline/proof/loop-end-file:F)
		(import-unit F backend/baseline/proof/loop-end-trie:F)
		(import-unit F backend/baseline/proof/loop-end-ready:F)

		(theorem F lce_common_graph ((Q wff) (M A H B C Z S L class) (bound b v set)
				(m #"Q → yi_memory M") (st #"Q → ya_area M A blc_size_arena ∧ ll_state M A H B C (natv Z) S")
				(prefix #"Q → lce_prefix M C L (natv Z)"))
			#"Q → is_set (lc_layout L Z) ∧ ∀ b ∀ v (pair b v ∈ lc_labels L Z ↔ word_below (natv Z) b ∧ ll_set (ll_entry M C b) v)"
			(proof
				(bits #"Q → word_below (natv Z) b → yb_bits u40 (ll_entry M C b)"
					(exp (sylc (lce_entry_bits m st) anl (iand (word_belowNat anr) (Lsyl anr anr)))))
				(iand (Lsyl lce_layout_set (anld (Lsyl lce_prefix_labels prefix))) (!! iald b (!! iald v (lce_exact prefix bits))))))
		(theorem F pub lce_common ((Q wff) (W M A H B C Z S U N D I V T R K class) (bound r ls b v set)
				(mem #"Q → is_set M ∧ yi_memory M") (st #"Q → ya_area M A blc_size_arena ∧ ll_state M A H B C (natv Z) S")
				(sites #"Q → lc_sites M U Z S N") (none #"Q → N = mz")
				(known #"Q → lc_known W M C Z D I mz") (all #"Q → ∀ r (pr r mz ∈ D ↔ word_below (natv Z) r)")
				(count #"Q → pNat (natv Z)") (open #"Q → lc_open W M A H B C U Z S V D T")
				(pos #"Q → yp_field M A blf_pos = pAdd H K") (size #"Q → I = K ∧ paLT K blc_most")
				(lower #"Q → ¬ paLT K blc_head_size") (patch #"Q → ef_patch M R H K") (area #"Q → ya_area R H K"))
			#"Q → ef_ready M R H K ∧ ∃ ls (lc_file M A H B C Z S (bytes_slice R H K) ls ∧ (is_set (lc_layout ls Z) ∧ ∀ b ∀ v (pair b v ∈ lc_labels ls Z ↔ word_below (natv Z) b ∧ ll_set (ll_entry M C b) v)))"
			(proof
				(c #"I = K → (paLT (x_addr I) elf_codeEnd ↔ paLT (x_addr K) elf_codeEnd)" (by congr))
				(n #"Q → pNat K" (Lsyl anlr (Lsyl ya_area_size area)))
				(s #"Q → paLT (x_addr I) elf_codeEnd" (mpbird (Lsyl c (anld size)) (Lsyl lce_short (iand n (anrd size)))))
				(t #"Q → ∃ ls lce_prefix M C ls (natv Z)" (!! lce_trie r ls count known s all))
				(f #"Q ∧ lce_prefix M C ls (natv Z) → lc_file M A H B C Z S (bytes_slice R H K) ls"
					(!! lce_file r (anwl mem) (anwl st) (anwl sites) (anwl none) (anwl known) (anwl all) anr (anwl pos) (anwl size) (anwl patch) (anwl area)))
				(e #"Q → is_set (bytes_slice R H K)" (Lsyl anll (Lsyl lce_slice (iand (anld patch) area))))
				(h #"Q → lc_head (bytes_slice R H K)" (Lmpd t (!! opsElim ls (exp (Lsyl (!! lce_head ls) (iand (anwl open) (iand (anwl e) f)))))))
				(iand (Lsyl lce_ready (iand (iand patch (iand lower (anrd size))) (iand area h)))
					(Lmpd t (!! eximd ls (exp (iand f (!! lce_common_graph b v (anwl (anrd mem)) (anwl st) anr))))))))
	))
