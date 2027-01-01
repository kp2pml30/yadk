(define-library (backend baseline proof loop-end-fits)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof loop-end-window) F) backend/baseline/proof/loop-end-window:)
		(prefix (only (backend baseline proof loop-end-sites) F) backend/baseline/proof/loop-end-sites:)
		(prefix (only (backend baseline proof loop-end-exact) F) backend/baseline/proof/loop-end-exact:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-fits"))
		(import-unit F backend/baseline/proof/loop-end-window:F)
		(import-unit F backend/baseline/proof/loop-end-sites:F)
		(import-unit F backend/baseline/proof/loop-end-exact:F)

		(theorem F pub lce_fits_of ((Q wff) (M H P B C Z S T class) (bound p l k v set)
				(free #"Q → ¬ pair p (pair l k) ∈ S")
				(exact #"Q → (pair l v ∈ T ↔ word_below Z l ∧ ll_set (ll_entry M C l) v)"))
			#"Q → ll_fits M H P B C Z S (lce_window M H P) T"
			(proof
				(w #"pr a b ∈ lce_window M H P ↔ (pNat a ∧ (¬ paLT a H ∧ paLT a P)) ∧ pr a b ∈ M" lce_window_at)
				(o #"Q → (pNat a ∧ (¬ paLT a H ∧ paLT a P)) ∧ ¬ a ∈ ll_holes S → (pr a b ∈ lce_window M H P ↔ pr a b ∈ M)" (by taut w))
				(s #"Q → pair p (pair l k) ∈ S → ll_filled (lce_window M H P) B Z T p l k" (Lsyl absurd free))
				(n #"pNat l ∧ paLT l Z → word_below Z l" (iand (Lsyl yi_fin anl) anr))
				(e #"Q → (pNat l ∧ paLT l Z) ∧ ll_set (ll_entry M C l) v → pair l v ∈ T" (by taut n exact))
				(iand (!! iald a (!! iald b o)) (iand (!! iald p (!! iald l (!! iald k s))) (!! iald l (!! iald v e))))))
		(theorem F pub lce_fits ((Q wff) (W M A H P B C Z S U N D I L class) (bound l set)
				(m #"Q → yi_memory M") (st #"Q → ya_area M A blc_size_arena ∧ ll_state M A H B C (natv Z) S")
				(sites #"Q → lc_sites M U Z S N") (none #"Q → N = mz")
				(known #"Q → lc_known W M C Z D I mz") (all #"Q → ∀ l (pr l mz ∈ D ↔ word_below (natv Z) l)")
				(prefix #"Q → lce_prefix M C L (natv Z)"))
			#"Q → ll_fits M H P B C (natv Z) S (lce_window M H P) (lc_labels L Z)"
			(proof
				(bits #"Q → word_below (natv Z) l → yb_bits u40 (ll_entry M C l)"
					(exp (sylc (lce_entry_bits m st) anl (iand (word_belowNat anr) (Lsyl anr anr)))))
				(!! lce_fits_of p l k v (!! lce_no_site p l k m st sites none known all) (lce_exact prefix bits))))
	))
