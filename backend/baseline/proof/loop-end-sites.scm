(define-library (backend baseline proof loop-end-sites)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof loop-end-cut) F) backend/baseline/proof/loop-end-cut:)
		(prefix (only (backend baseline proof loop-end-known) F) backend/baseline/proof/loop-end-known:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-sites"))
		(import-unit F backend/baseline/proof/loop-end-cut:F)
		(import-unit F backend/baseline/proof/loop-end-known:F)

		(theorem F lce_below_zero ((N class) (i set)) #"word_below N i → ¬ N = mz"
			(proof
				(w #"word_below N i → finiteNat i ∧ paLT i N" Lid)
				(z #"word_below N i → ¬ paLT i mz" (Lsyl ordZeroLeast (word_belowNat Lid)))
				(c #"N = mz → (paLT i N ↔ paLT i mz)" ordLtCongR)
				(by taut w z c)))
		(theorem F pub lce_site_key ((M U Z S N class) (bound p l k set))
			#"lc_sites M U Z S N ∧ N = mz → pair p (pair l k) ∈ S → paLT l (natv Z)"
			(proof
				(s #"lc_sites M U Z S N → ∀ p ∀ l ∀ k (pair p (pair l k) ∈ S → paLT l (natv Z) ∨ ∃ i (word_below N i ∧ (l = pAdd (natv Z) i ∧ p = yw_get M (pAdd (lc_record_at U i) blf_branch_quad)))) ∧ ∀ i (word_below N i → pair (yw_get M (pAdd (lc_record_at U i) blf_branch_quad)) (pair (pAdd (natv Z) i) mz) ∈ S)" Lid)
				(a #"lc_sites M U Z S N → pair p (pair l k) ∈ S → paLT l (natv Z) ∨ ∃ i (word_below N i ∧ (l = pAdd (natv Z) i ∧ p = yw_get M (pAdd (lc_record_at U i) blf_branch_quad)))"
					(Lsyl (!! eal k) (Lsyl (!! eal l) (Lsyl (!! eal p) (anld s)))))
				(b #"(∃ i (word_below N i ∧ (l = pAdd (natv Z) i ∧ p = yw_get M (pAdd (lc_record_at U i) blf_branch_quad)))) → ¬ N = mz" (!! eex i (Lsyl lce_below_zero anl)))
				(by taut a b)))
		(theorem F pub lce_no_site ((Q wff) (W M A H B C Z S U N D I class) (bound p l k set)
				(m #"Q → yi_memory M") (st #"Q → ya_area M A blc_size_arena ∧ ll_state M A H B C (natv Z) S")
				(sites #"Q → lc_sites M U Z S N") (none #"Q → N = mz")
				(known #"Q → lc_known W M C Z D I mz") (all #"Q → ∀ l (pr l mz ∈ D ↔ word_below (natv Z) l)"))
			#"Q → ¬ pair p (pair l k) ∈ S"
			(proof
				(w #"pNat l ∧ paLT l (natv Z) → word_below (natv Z) l" (iand (Lsyl yi_fin anl) anr))
				(d #"Q ∧ (pNat l ∧ paLT l (natv Z)) → pr l mz ∈ D" (mpbird (Lsyl (!! eal l) (anwl all)) (Lsyl w anr)))
				(e #"Q ∧ (pNat l ∧ paLT l (natv Z)) → ∃ v ll_set (ll_entry M C l) v" (anrd (sylc (!! lce_seen l x v) (anwl known) d)))
				(ll_no_site m st (Lsyl (!! lce_site_key p l k) (iand sites none))
					(exp (Lsyl (!! lce_odd v) (iand (imp (lce_entry_bits m st)) e))))))
	))
