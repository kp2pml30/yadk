(define-library (backend baseline proof loop-end-arms)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof loop-open) F) backend/baseline/proof/loop-open:)
		(prefix (only (backend baseline proof loop-end-sites) F) backend/baseline/proof/loop-end-sites:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-arms"))
		(import-unit F backend/baseline/proof/loop-open:F)
		(import-unit F backend/baseline/proof/loop-end-sites:F)

		(theorem F pub lce_arms ((W M H U Z V N E Ls class))
			#"lc_waiting V N ∧ N = mz → lc_arms_code W M H U Z V E Ls"
			(proof
				(a #"lc_waiting V N → pair i (lc_arm k g r x p d) ∈ V → word_below N i" (!! lc_waiting_arm i k g r x p d))
				(z #"word_below N i → ¬ N = mz" lce_below_zero)
				(f #"lc_waiting V N ∧ N = mz → pair i (lc_arm k g r x p d) ∈ V → lc_arm_code W M H Z (lc_record_at U i) k r x E Ls" (by taut a z))
				(!! iald i (!! iald k (!! iald g (!! iald r (!! iald x (!! iald p (!! iald d f)))))))))
	))
