(define-library (backend baseline proof loop-end-witnesses)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof loop-end-loaded) F) backend/baseline/proof/loop-end-loaded:)
		(prefix (only (backend baseline proof loop-end-fits) F) backend/baseline/proof/loop-end-fits:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-witnesses"))
		(import-unit F backend/baseline/proof/loop-end-loaded:F)
		(import-unit F backend/baseline/proof/loop-end-fits:F)

		(theorem F lce_witness_fit ((M H P B C Z S X T class) (u v set))
			#"u = X ∧ v = T → (ll_fits M H P B C Z S u v ↔ ll_fits M H P B C Z S X T)"
			(proof (by congr anl anr)))
		(theorem F pub lce_witnesses_of ((Q wff) (M H P B C Z S E X T class) (bound x t set)
				(sets #"Q → is_set X ∧ is_set T") (load #"Q → lc_loaded E H X")
				(fit #"Q → ll_fits M H P B C Z S X T"))
			#"Q → ∃ x ∃ t ((lc_loaded E H x ∧ t = T) ∧ ll_fits M H P B C Z S x t)"
			(proof
				(d #"u = X → (lc_loaded E H u ↔ lc_loaded E H X)" (by congr))
				(c #"u = X ∧ v = T → (ll_fits M H P B C Z S u v ↔ ll_fits M H P B C Z S X T)" lce_witness_fit)
				(h #"(Q ∧ u = X) ∧ v = T → (lc_loaded E H u ∧ v = T) ∧ ll_fits M H P B C Z S u v" (by taut d c load fit))
				(e #"(Q ∧ u = X) ∧ v = T → ∃ x ∃ t ((lc_loaded E H x ∧ t = T) ∧ ll_fits M H P B C Z S x t)" (by exi h u v))
				(!! opsUse u (anld sets) (!! opsUse v (anwl (anrd sets)) e))))
		(theorem F pub lce_witnesses ((Q wff) (M N H P K B C Z S L class) (bound x t set)
				(sets #"Q → is_set M ∧ sx_isLabels L")
				(pos #"Q → (pNat H ∧ pNat K) ∧ P = pAdd H K") (patch #"Q → ef_patch M N H K")
				(fit #"Q → ll_fits M H P B C (natv Z) S (lce_window M H P) (lc_labels L Z)"))
			#"Q → ∃ x ∃ t ((lc_loaded (bytes_slice N H K) H x ∧ t = lc_labels L Z) ∧ ll_fits M H P B C (natv Z) S x t)"
			'(!! lce_witnesses_of x t (iand (Lsyl lce_window_set (anld sets)) (Lsyl lce_labels_set (anrd sets)))
				(Lsyl lce_loaded (iand pos patch)) fit))
	))
