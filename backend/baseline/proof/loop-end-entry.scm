(define-library (backend baseline proof loop-end-entry)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof loop-end-nullary) F) backend/baseline/proof/loop-end-nullary:)
		(prefix (only (backend baseline proof loop-end-positive) F) backend/baseline/proof/loop-end-positive:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-entry"))
		(import-unit F backend/baseline/proof/loop-end-nullary:F)
		(import-unit F backend/baseline/proof/loop-end-positive:F)

		(theorem F lce_row_total ((W E L Ls Z class) (bound b d set))
			#"rbe_rows W E L Ls Z → word_below (natv Z) b → ∃ d pr b d ∈ W"
			(with-dummies (r) '(Lsyl (!! eal b) anr)))
		(theorem F lce_zero_payload ((W E L Ls Z class) (bound d set))
			#"rbe_rows W E L Ls Z ∧ paLT mz (natv Z) → ∃ d pr mz d ∈ W"
			(proof
				(e #"(rbe_rows W E L Ls Z ∧ paLT mz (natv Z)) ∧ (finiteNat z ∧ z = mz) → ∃ d pr z d ∈ W"
					(sylc (!! lce_row_total z d) anll (Lsyl lce_zero_valid (iand anlr anr))))
				(c #"z = mz → (pr z d ∈ W ↔ pr mz d ∈ W)" (by congr))
				(!! opsUseNat z (La1i pZeroNat) (mpbid (Lsyl (!! exeqd d c) anrr) e))))
		(theorem F pub lce_entry ((Q wff) (W E L Ls Z class)
				(layout #"Q → yb_layout W L") (rows #"Q → rbe_rows W E L Ls Z")
				(positive #"Q → paLT mz (natv Z)") (pro #"Q → abp_kPro E elf_entry")
				(pc #"Q → pr mz (pAdd elf_entry (Tb0 (Tb1 u2))) ∈ L"))
			#"Q → rbe_entry W E L"
			(proof
				(e #"Q → ∃ d pr mz d ∈ W" (Lsyl (!! lce_zero_payload d) (iand rows positive)))
				(h #"Q ∧ pr mz d ∈ W → ∃ k pr mz (pr mz k) ∈ W"
					(Lsyl (!! lce_nullary k) (iand (anwl (iand layout rows)) (iand anr (anwl pc)))))
				(iand pro (iand (!! opsUse d e h) pc))))
	))
