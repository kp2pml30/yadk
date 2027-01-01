(define-library (backend baseline proof loop-end-layout)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof loop-end-word) F) backend/baseline/proof/loop-end-word:)
		(prefix (only (backend baseline proof loop-end-function) F) backend/baseline/proof/loop-end-function:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-layout"))
		(import-unit F backend/baseline/proof/loop-end-word:F)
		(import-unit F backend/baseline/proof/loop-end-function:F)

		(theorem F pub lce_layout ((Q wff) (O Y W T M A H B C Z S D I L class) (bound b v set)
				(program #"Q → br_program O Y W (natv Z) T")
				(m #"Q → yi_memory M") (st #"Q → ya_area M A blc_size_arena ∧ ll_state M A H B C (natv Z) S")
				(known #"Q → lc_known W M C Z D I mz") (short #"Q → paLT (x_addr I) elf_codeEnd")
				(all #"Q → ∀ b (pr b mz ∈ D ↔ word_below (natv Z) b)")
				(graph #"Q → ∀ b ∀ v (pr b v ∈ L ↔ word_below (natv Z) b ∧ ll_set (ll_entry M C b) v)"))
			#"Q → yb_layout W L"
			(proof
				# The second address in the functionality clause shares the payload binder x.
				(g #"Q → (pr b c ∈ L ↔ word_below (natv Z) b ∧ ll_set (ll_entry M C b) c)" (by inst graph b c))
				(f #"Q → ∀ b ∀ c ∀ x (pr b c ∈ L → pr b x ∈ L → c = x)" (!! lce_function b c x m st (!! iald b (!! iald c g))))
				(iand (iand (!! lce_words b x v program known short all graph) f)
					(!! lce_alias b c v x y program known graph))))
		(theorem F pub lce_file_layout ((Q wff) (O Y W T M A H B C Z S D I Ls class) (bound b v set)
				(program #"Q → br_program O Y W (natv Z) T")
				(m #"Q → yi_memory M") (st #"Q → ya_area M A blc_size_arena ∧ ll_state M A H B C (natv Z) S")
				(known #"Q → lc_known W M C Z D I mz") (short #"Q → paLT (x_addr I) elf_codeEnd")
				(all #"Q → ∀ b (pr b mz ∈ D ↔ word_below (natv Z) b)")
				(graph #"Q → ∀ b ∀ v (pair b v ∈ lc_labels Ls Z ↔ word_below (natv Z) b ∧ ll_set (ll_entry M C b) v)"))
			#"Q → yb_layout W (lc_layout Ls Z)"
			'(!! lce_layout b v program m st known short all graph))
	))
