(define-library (backend baseline proof loop-end-loaded)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof loop-end-window) F) backend/baseline/proof/loop-end-window:)
		(prefix (only (backend baseline proof loop-state) F) backend/baseline/proof/loop-state:)
		(prefix (only (backend baseline proof elf-finish-exits) F) backend/baseline/proof/elf-finish-exits:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-loaded"))
		(import-unit F backend/baseline/proof/loop-end-window:F)
		(import-unit F backend/baseline/proof/loop-state:F)
		(import-unit F backend/baseline/proof/elf-finish-exits:F)

		(theorem F lce_patch_offset ((H I class) (j set))
			#"pNat H ∧ pNat I → word_below u10 j ∧ pAdd (pAdd H blf_elf_code_size) j = pAdd H I → lc_sizes I"
			(proof
				(e #"((pNat H ∧ pNat I) ∧ pNat j) ∧ pAdd (pAdd H blf_elf_code_size) j = pAdd H I → pAdd blf_elf_code_size j = I" (by lia :cert ((0 1))))
				(l #"pNat j ∧ pAdd blf_elf_code_size j = I → ¬ paLT I blf_elf_code_size" (by lia :cert ((0 1))))
				(r #"pNat j ∧ paLT j u10 → paLT (pAdd blf_elf_code_size j) blf_elf_code_align" (by lia :cert ((0 1))))
				(c #"pAdd blf_elf_code_size j = I → (paLT (pAdd blf_elf_code_size j) blf_elf_code_align ↔ paLT I blf_elf_code_align)" (by congr))
				(n #"word_below u10 j → pNat j ∧ paLT j u10" (iand (word_belowNat Lid) anr))
				(s #"¬ paLT I blf_elf_code_size ∧ paLT I blf_elf_code_align → lc_sizes I" Lid)
				(by taut e l r c n s)))
		(theorem F lce_patch_outside ((H I class) (a set))
			#"(pNat H ∧ (pNat I ∧ ¬ lc_sizes I)) ∧ a = pAdd H I → ¬ a ∈ union_class (ym_window (pAdd H blf_elf_code_size) u10) empty_class"
			(proof
				(m #"a ∈ union_class (ym_window (pAdd H blf_elf_code_size) u10) empty_class ↔ a ∈ ym_window (pAdd H blf_elf_code_size) u10 ∨ a ∈ empty_class" in_union)
				(z #"¬ a ∈ empty_class" in_empty)
				(w #"a ∈ ym_window (pAdd H blf_elf_code_size) u10 ↔ ∃ j (word_below u10 j ∧ pAdd (pAdd H blf_elf_code_size) j = a)" ya_in_window)
				(d #"(pNat H ∧ pNat I) ∧ a = pAdd H I → word_below u10 j ∧ pAdd (pAdd H blf_elf_code_size) j = a → lc_sizes I"
					(exp (sylc lce_patch_offset anll (iand anrl (mEqTrd anrr anlr)))))
				(k #"(pNat H ∧ pNat I) ∧ a = pAdd H I → (∃ j (word_below u10 j ∧ pAdd (pAdd H blf_elf_code_size) j = a)) → lc_sizes I" (!! opsElim j d))
				(by taut m z w k)))
		(theorem F pub lce_patch_same ((M N H K class) (i b set))
			#"pNat H ∧ ef_patch M N H K → pNat i ∧ ¬ lc_sizes i → (pr (pAdd H i) b ∈ N ↔ pr (pAdd H i) b ∈ M)"
			(proof
				(s #"ef_patch M N H K → ya_same_but M N (union_class (ym_window (pAdd H blf_elf_code_size) u10) empty_class)" anrl)
				(o #"(pNat H ∧ (pNat i ∧ ¬ lc_sizes i)) ∧ a = pAdd H i → ¬ a ∈ union_class (ym_window (pAdd H blf_elf_code_size) u10) empty_class" lce_patch_outside)
				(e #"ya_same_but M N (union_class (ym_window (pAdd H blf_elf_code_size) u10) empty_class) → ¬ a ∈ union_class (ym_window (pAdd H blf_elf_code_size) u10) empty_class → (pr a b ∈ N ↔ pr a b ∈ M)" ya_same_at)
				(c #"a = pAdd H i → ((pr a b ∈ N ↔ pr a b ∈ M) ↔ (pr (pAdd H i) b ∈ N ↔ pr (pAdd H i) b ∈ M))" (by congr))
				(h #"((pNat H ∧ ef_patch M N H K) ∧ (pNat i ∧ ¬ lc_sizes i)) ∧ (finiteNat a ∧ a = pAdd H i) → (pr (pAdd H i) b ∈ N ↔ pr (pAdd H i) b ∈ M)" (by taut s o e c))
				(exp (!! opsUseNat a (sylc pAddNat anll anrl) h))))
		(theorem F pub lce_loaded ((M N H P K class))
			#"((pNat H ∧ pNat K) ∧ P = pAdd H K) ∧ ef_patch M N H K → lc_loaded (bytes_slice N H K) H (lce_window M H P)"
			(proof
				(w #"(pNat H ∧ pNat K) ∧ P = pAdd H K → pNat i → (pr (pAdd H i) b ∈ lce_window M H P ↔ word_below K i ∧ pr (pAdd H i) b ∈ M)" lce_window_shift)
				(s #"pNat H → (pr i b ∈ bytes_slice N H K ↔ word_below K i ∧ pr (pAdd H i) b ∈ N)" (!! ya_slice_at j))
				(e #"pNat H ∧ ef_patch M N H K → pNat i ∧ ¬ lc_sizes i → (pr (pAdd H i) b ∈ N ↔ pr (pAdd H i) b ∈ M)" lce_patch_same)
				(h #"((pNat H ∧ pNat K) ∧ P = pAdd H K) ∧ ef_patch M N H K → pNat i ∧ ¬ lc_sizes i → (pr (pAdd H i) b ∈ lce_window M H P ↔ pr i b ∈ bytes_slice N H K)" (by taut w s e))
				(!! iald i (!! iald b h))))
	))
