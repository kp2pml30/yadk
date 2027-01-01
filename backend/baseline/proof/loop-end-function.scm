(define-library (backend baseline proof loop-end-function)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof loop-end-program) F) backend/baseline/proof/loop-end-program:)
		(prefix (only (backend baseline proof loop-end-known) F) backend/baseline/proof/loop-end-known:)
		(prefix (only (backend baseline proof loop-end-cut) F) backend/baseline/proof/loop-end-cut:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-function"))
		(import-unit F backend/baseline/proof/loop-end-program:F)
		(import-unit F backend/baseline/proof/loop-end-known:F)
		(import-unit F backend/baseline/proof/loop-end-cut:F)

		(theorem F pub lce_function ((Q wff) (M A H B C Z S L class) (bound b v w set)
				(m #"Q → yi_memory M") (st #"Q → ya_area M A blc_size_arena ∧ ll_state M A H B C (natv Z) S")
				(graph #"Q → ∀ b ∀ v (pr b v ∈ L ↔ word_below (natv Z) b ∧ ll_set (ll_entry M C b) v)"))
			#"Q → ∀ b ∀ v ∀ w (pr b v ∈ L → pr b w ∈ L → v = w)"
			(proof
				(bits #"Q → word_below (natv Z) b → yb_bits u40 (ll_entry M C b)"
					(exp (sylc (lce_entry_bits m st) anl (iand (word_belowNat anr) (Lsyl anr anr)))))
				(g #"Q → (pr b v ∈ L ↔ word_below (natv Z) b ∧ ll_set (ll_entry M C b) v)" (Lsyl (!! eal v) (Lsyl (!! eal b) graph)))
				(h #"Q → (pr b w ∈ L ↔ word_below (natv Z) b ∧ ll_set (ll_entry M C b) w)" (by inst graph b w))
				(s #"yb_bits u40 (ll_entry M C b) ∧ (ll_set (ll_entry M C b) v ∧ ll_set (ll_entry M C b) w) → v = w" lce_same_address)
				(f #"Q → pr b v ∈ L → pr b w ∈ L → v = w" (by taut bits g h s))
				(!! iald b (!! iald v (!! iald w f)))))
		(theorem F pub lce_alias ((Q wff) (O Y W T M C Z D I K L class) (bound b c v x y set)
				(program #"Q → br_program O Y W (natv Z) T") (known #"Q → lc_known W M C Z D I K")
				(graph #"Q → ∀ b ∀ v (pr b v ∈ L ↔ word_below (natv Z) b ∧ ll_set (ll_entry M C b) v)"))
			#"Q → ∀ b ∀ c ∀ v ∀ x ∀ y (pr b v ∈ L → pr c v ∈ L → pr b x ∈ W → pr c y ∈ W → x = y)"
			(proof
				(g #"Q → (pr b v ∈ L ↔ word_below (natv Z) b ∧ ll_set (ll_entry M C b) v)" (Lsyl (!! eal v) (Lsyl (!! eal b) graph)))
				(h #"Q → (pr c v ∈ L ↔ word_below (natv Z) c ∧ ll_set (ll_entry M C c) v)" (by inst graph c v))
				(u #"Q → word_below (natv Z) b ∧ ll_set (ll_entry M C b) v → word_below (natv Z) c ∧ ll_set (ll_entry M C c) v → b = c" (Lsyl (!! lce_unique b c v) known))
				(k #"b = c → (pr b y ∈ W ↔ pr c y ∈ W)" (by congr))
				(p #"Q → pr b x ∈ W ∧ pr b y ∈ W → x = y" (Lsyl lce_payload program))
				(f #"Q → pr b v ∈ L → pr c v ∈ L → pr b x ∈ W → pr c y ∈ W → x = y" (by taut g h u k p))
				(!! iald b (!! iald c (!! iald v (!! iald x (!! iald y f)))))))
	))
