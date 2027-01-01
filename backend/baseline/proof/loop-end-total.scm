(define-library (backend baseline proof loop-end-total)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof loop-end-known) F) backend/baseline/proof/loop-end-known:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-total"))
		(import-unit F backend/baseline/proof/loop-end-known:F)

		(theorem F lce_valid_seen ((Q wff) (W M C Z D I K class) (bound b x v set)
				(known #"Q → lc_known W M C Z D I K") (all #"Q → ∀ b (pr b mz ∈ D ↔ word_below (natv Z) b)"))
			#"Q ∧ word_below (natv Z) b → (∃ x pr b x ∈ W ∧ ∃ v ll_set (ll_entry M C b) v)"
			'(sylc (!! lce_seen b x v) (anwl known) (mpbird (Lsyl (!! eal b) (anwl all)) anr)))
		(theorem F pub lce_total ((Q wff) (W M C Z D I K class) (bound b x set)
				(known #"Q → lc_known W M C Z D I K") (all #"Q → ∀ b (pr b mz ∈ D ↔ word_below (natv Z) b)"))
			#"Q → word_below (natv Z) b → ∃ x pr b x ∈ W"
			'(exp (anld (!! lce_valid_seen b x v known all))))
		(theorem F pub lce_address ((Q wff) (W M C Z D I K L class) (bound b v set)
				(known #"Q → lc_known W M C Z D I K") (all #"Q → ∀ b (pr b mz ∈ D ↔ word_below (natv Z) b)")
				(graph #"Q → ∀ b ∀ v (pr b v ∈ L ↔ word_below (natv Z) b ∧ ll_set (ll_entry M C b) v)"))
			#"Q → word_below (natv Z) b → ∃ v pr b v ∈ L"
			(proof
				(e #"Q ∧ word_below (natv Z) b → ∃ v ll_set (ll_entry M C b) v" (anrd (!! lce_valid_seen b x v known all)))
				(g #"Q → (pr b v ∈ L ↔ word_below (natv Z) b ∧ ll_set (ll_entry M C b) v)" (Lsyl (!! eal v) (Lsyl (!! eal b) graph)))
				(h #"Q ∧ word_below (natv Z) b → ll_set (ll_entry M C b) v → pr b v ∈ L" (by taut g))
				(exp (Lmpd e (!! eximd v h)))))
	))
