(define-library (backend baseline proof loop-end-word)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-lt)
		(prefix (only (backend baseline proof loop-end-program) F) backend/baseline/proof/loop-end-program:)
		(prefix (only (backend baseline proof loop-end-total) F) backend/baseline/proof/loop-end-total:)
		(prefix (only (backend baseline proof loop-end-entries) F) backend/baseline/proof/loop-end-entries:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-word"))
		(import-unit F backend/baseline/proof/loop-end-program:F)
		(import-unit F backend/baseline/proof/loop-end-total:F)
		(import-unit F backend/baseline/proof/loop-end-entries:F)

		(theorem F lce_elf_word ((v set)) #"pNat v ∧ paLT v elf_codeEnd → word_below word_mod64 v"
			`(:steps
				(s #"paLT elf_codeEnd word_mod64" ,(bkM-lt #x80000000 (expt 2 64)))
				(t #"pNat v → paLT v elf_codeEnd → paLT elf_codeEnd word_mod64 → paLT v word_mod64" ordTrans)
				(f #"pNat v → finiteNat v" yi_fin)
				(iand (Lsyl f anl) (Lmpd (La1i s) (sylc t anl anr)))))
		(theorem F pub lce_address_word ((Q wff) (W M C Z D I L class) (bound b v set)
				(known #"Q → lc_known W M C Z D I mz") (short #"Q → paLT (x_addr I) elf_codeEnd")
				(graph #"Q → ∀ b ∀ v (pr b v ∈ L ↔ word_below (natv Z) b ∧ ll_set (ll_entry M C b) v)"))
			#"Q → pr b v ∈ L → word_below word_mod64 v"
			(proof
				(g #"Q → (pr b v ∈ L ↔ word_below (natv Z) b ∧ ll_set (ll_entry M C b) v)" (Lsyl (!! eal v) (Lsyl (!! eal b) graph)))
				(exp (Lsyl lce_elf_word (sylc (!! lce_entry_bound b v) (anwl (iand known short)) (mpbid (anwl g) anr))))))
		(theorem F pub lce_words ((Q wff) (O Y W T M C Z D I L class) (bound b x v set)
				(program #"Q → br_program O Y W (natv Z) T") (known #"Q → lc_known W M C Z D I mz") (short #"Q → paLT (x_addr I) elf_codeEnd")
				(all #"Q → ∀ b (pr b mz ∈ D ↔ word_below (natv Z) b)")
				(graph #"Q → ∀ b ∀ v (pr b v ∈ L ↔ word_below (natv Z) b ∧ ll_set (ll_entry M C b) v)"))
			#"Q → ∀ b ∀ x (pr b x ∈ W → ∃ v (pr b v ∈ L ∧ word_below word_mod64 v))"
			(proof
				(r #"Q ∧ pr b x ∈ W → word_below (natv Z) b" (sylc lce_range (anwl program) anr))
				(e #"Q ∧ pr b x ∈ W → ∃ v pr b v ∈ L" (Lmpd r (anwl (!! lce_address b v known all graph))))
				(w #"Q ∧ pr b x ∈ W → pr b v ∈ L → word_below word_mod64 v" (anwl (!! lce_address_word b v known short graph)))
				(!! iald b (!! iald x (exp (Lmpd e (!! eximd v (exp (iand anr (imp w))))))))))
	))
