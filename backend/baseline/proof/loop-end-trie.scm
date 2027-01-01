(define-library (backend baseline proof loop-end-trie)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof loop-end-grow) F) backend/baseline/proof/loop-end-grow:)
		(prefix (only (backend baseline proof loop-end-entries) F) backend/baseline/proof/loop-end-entries:)
		(prefix (only (backend baseline proof raw-elf-take) F) backend/baseline/proof/raw-elf-take:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-trie"))
		(import-unit F backend/baseline/proof/loop-end-grow:F)
		(import-unit F backend/baseline/proof/loop-end-entries:F)
		(import-unit F backend/baseline/proof/raw-elf-take:F)

		(theorem F lce_trie_bound ((M C U V class) (bound l set))
			#"U = V → ((∃ l lce_prefix M C l U) ↔ ∃ l lce_prefix M C l V)"
			'(!! exeqd l (aneq2d (!! aleqd j (imeq1d (aneq2d ordLtCongR))))))
		(theorem F lce_trie_rename ((M C U class) (bound t l set))
			#"(∃ t lce_prefix M C t U) → ∃ l lce_prefix M C l U"
			'(!! eex t (!! lce_prefix_exists l)))
		(theorem F pub lce_trie_of ((Q wff) (M C K class) (bound r v l set) (n #"Q → pNat K")
				(entry #"Q → word_below K r → ∃ v (ll_set (ll_entry M C r) v ∧ (pNat v ∧ paLT v elf_codeEnd))"))
			#"Q → ∃ l lce_prefix M C l K"
			'(!! rbe_octetInd x r (!! lce_trie_bound l) (!! lce_trie_bound l) (!! lce_trie_bound l) (!! lce_trie_bound l)
				n (La1i (ax_mp lce_prefix_zero (!! lce_prefix_exists l)))
				(exp (Lsyl (!! lce_trie_rename t l)
					(sylc (!! lce_grow r v l t) (anwl (iand (Lsyl anl anr) (imp entry))) anr)))))
		(theorem F pub lce_trie ((Q wff) (W M C Z D I class) (bound r l set) (n #"Q → pNat (natv Z)")
				(known #"Q → lc_known W M C Z D I mz") (short #"Q → paLT (x_addr I) elf_codeEnd")
				(all #"Q → ∀ r (pr r mz ∈ D ↔ word_below (natv Z) r)"))
			#"Q → ∃ l lce_prefix M C l (natv Z)"
			'(!! lce_trie_of r v l n (!! lce_entries r v known short all)))
	))
