(define-library (backend baseline proof loop-end-cover)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof loop-end-cursors) F) backend/baseline/proof/loop-end-cursors:)
		(prefix (only (backend baseline proof loop-end-invert) F) backend/baseline/proof/loop-end-invert:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-cover"))
		(import-unit F backend/baseline/proof/loop-end-cursors:F)
		(import-unit F backend/baseline/proof/loop-end-invert:F)

		# lc_after does not require the predecessor i to be a natural
		(theorem F lce_no_succ ((N class) (i set)) #"N = ms i → ¬ N = mz"
			(proof
				(no #"¬ ms i = mz" (ax_mp tru (!! opsUseSucc u (!! opsUseZero z (opsNonzero (La1i mEqId) anlr anr)))))
				(eq #"N = ms i ∧ N = mz → ms i = mz" (mEqTrd (opsSym anl) anr))
				(by taut no eq)))
		(theorem F pub lce_after_zero ((O W Y F V N P D class))
			#"lc_after O W Y F V N P D ∧ N = mz → lc_derives O W (br_is_blocks P D Y F)"
			(proof
				(a #"lc_after O W Y F V N P D → (N = mz ∧ lc_derives O W (br_is_blocks P D Y F)) ∨ ∃ i ∃ k ∃ g ∃ r ∃ x ∃ p ∃ d ((N = ms i ∧ pair i (lc_arm k g r x p d) ∈ V) ∧ lc_derives O W (br_is_blocks P D p d))" Lid)
				(b #"(∃ i ∃ k ∃ g ∃ r ∃ x ∃ p ∃ d ((N = ms i ∧ pair i (lc_arm k g r x p d) ∈ V) ∧ lc_derives O W (br_is_blocks P D p d))) → ¬ N = mz"
					(!! eex i (!! eex k (!! eex g (!! eex r (!! eex x (!! eex p (!! eex d (Lsyl lce_no_succ anll)))))))))
				(by taut a b)))
		(theorem F pub lce_cover ((Q wff) (O W Y Z G Stop H B Source V N class) (P D F set) (bound k set)
				(run #"Q → lc_run O W Y F Z G Stop H B Source")
				(after #"Q → lc_after O W Y F V N P D") (none #"Q → N = mz") (eof #"Q → P = Y"))
			#"Q → D = F ∧ ∀ k (pr k mz ∈ D ↔ word_below (natv Z) k)"
			(proof
				(eq #"Q → D = F" (Lsyl lce_invert (iand (iand (Lsyl lce_bytes run) eof) (Lsyl lce_after_zero (iand after none)))))
				(same #"D = F → (pr k mz ∈ D ↔ pr k mz ∈ F)" (ibid xElR (Lsyl xElR Teqcom)))
				(all #"Q → (pr k mz ∈ F ↔ word_below (natv Z) k)" (Lsyl (!! eal k) (Lsyl (!! lce_labels_in_run k) run)))
				(iand eq (!! iald k (bitrd (Lsyl same eq) all)))))
	))
