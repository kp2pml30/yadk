(define-library (backend baseline proof loop-end-entries)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof loop-end-known) F) backend/baseline/proof/loop-end-known:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-entries"))
		(import-unit F backend/baseline/proof/loop-end-known:F)

		(theorem F pub lce_short ((I class)) #"pNat I ∧ paLT I blc_most → paLT (x_addr I) elf_codeEnd"
			(proof
				(s #"pNat I ∧ paLT I blc_most → paLT (pAdd u400000 I) u80000000" (by lia :cert ((0 1))))
				s))
		(theorem F pub lce_entry_bound ((W M C Z D I class) (bound l v set))
			#"lc_known W M C Z D I mz ∧ paLT (x_addr I) elf_codeEnd → word_below (natv Z) l ∧ ll_set (ll_entry M C l) v → pNat v ∧ paLT v elf_codeEnd"
			(proof
				(n #"ll_set (ll_entry M C l) v → pNat v" anl)
				(s #"lc_known W M C Z D I mz → word_below (natv Z) l ∧ ll_set (ll_entry M C l) v → paLT v (x_addr I)" (!! lce_strict l v))
				(t #"pNat v → paLT v (x_addr I) → paLT (x_addr I) elf_codeEnd → paLT v elf_codeEnd" ordTrans)
				(by taut n s t)))
		(theorem F pub lce_entries ((Q wff) (W M C Z D I class) (bound l v set)
				(known #"Q → lc_known W M C Z D I mz") (short #"Q → paLT (x_addr I) elf_codeEnd")
				(all #"Q → ∀ l (pr l mz ∈ D ↔ word_below (natv Z) l)"))
			#"Q → word_below (natv Z) l → ∃ v (ll_set (ll_entry M C l) v ∧ (pNat v ∧ paLT v elf_codeEnd))"
			(proof
				(d #"Q ∧ word_below (natv Z) l → pr l mz ∈ D" (mpbird (Lsyl (!! eal l) (anwl all)) anr))
				(e #"Q ∧ word_below (natv Z) l → ∃ v ll_set (ll_entry M C l) v" (anrd (sylc (!! lce_seen l x v) (anwl known) d)))
				(b #"Q ∧ word_below (natv Z) l → ll_set (ll_entry M C l) v → pNat v ∧ paLT v elf_codeEnd"
					(exp (sylc (!! lce_entry_bound l v) (Lsyl (iand known short) anll) (iand anlr anr))))
				(exp (Lmpd e (!! eximd v (exp (iand anr (imp b))))))))
	))
