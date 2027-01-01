(define-library (backend baseline proof elf-finish-writes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof words) F) backend/baseline/proof/words:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/elf-finish-writes"))
		(import-unit F backend/baseline/proof/words:F)

		(def F ef_suffix ((X N I class)) class #"bytes_slice X I (yw_sub u40 N I)")
		(def F ef_advance ((N I R class)) wff #"(pNat I ∧ paLT I N) ∧ (pNat R ∧ (paLT mz R ∧ ¬ paLT (yw_sub u40 N I) R))")
		(def F ef_write_edge ((X N V W I T R class)) wff
			#"V = pr I T ∧ (ef_advance N I R ∧ W = pr (pAdd I R) (pr (linux_amd64_writeEvent u1 (ef_suffix X N I) R) T))")
		(def F ef_steps ((X N class) (dummy v w i h r set)) class
			#"relationClass v w (∃ i ∃ h ∃ r ef_write_edge X N v w i h r)")
		(def F ef_writes ((X N H I T class) (dummy a b set)) wff
			#"∃ a ∃ b ((a = pr mz H ∧ b = pr I T) ∧ reaches (ef_steps X N) a b)")
		(theorem F pub ef_steps_at ((X N class) (v w set) (bound i h r set))
			#"related (ef_steps X N) v w ↔ ∃ i ∃ h ∃ r ef_write_edge X N v w i h r"
			(proof (m #"pair v w ∈ ef_steps X N ↔ ∃ i ∃ h ∃ r ef_write_edge X N v w i h r" (by member)) m))
		(theorem F ef_writes_put ((X N H I T class) (a b set))
			#"(a = pr mz H ∧ b = pr I T) ∧ reaches (ef_steps X N) a b → ef_writes X N H I T"
			(proof
				(p #"(a = pr mz H ∧ b = pr I T) ∧ reaches (ef_steps X N) a b → (a = pr mz H ∧ b = pr I T) ∧ reaches (ef_steps X N) a b" Lid)
				(by exi p a b)))
		(theorem F pub ef_writes_none ((X N H class)) #"ef_writes X N H mz H"
			(proof
				(s #"is_set (pr mz H)" ym_pair_set)
				(w #"a = pr mz H → ef_writes X N H mz H" (Lsyl ef_writes_put (iand (iand Lid Lid) (La1i reaches_refl))))
				(ax_mp s (!! eex a w))))

		(theorem F ef_steps_put ((X N class) (v w i h r set)) #"ef_write_edge X N v w i h r → related (ef_steps X N) v w"
			(proof
				(p #"ef_write_edge X N v w i h r → ef_write_edge X N v w i h r" Lid)
				(q #"ef_write_edge X N v w i h r → ∃ j ∃ k ∃ s ef_write_edge X N v w j k s" (by exi p i h r))
				(Lsyl (bi2i (!! ef_steps_at j k s)) q)))
		(theorem F ef_steps_in ((X N I T R class) (v w set))
			#"(ef_write_edge X N v w I T R ∧ is_set T) ∧ ef_advance N I R → related (ef_steps X N) v w"
			(proof
				(c #"(i = I ∧ h = T) ∧ r = R → (ef_write_edge X N v w i h r ↔ ef_write_edge X N v w I T R)" (by congr))
				(s #"ef_advance N I R → is_set I ∧ is_set R" (iand (Lsyl yn_number anll) (Lsyl yn_number anrl)))
				(k #"((((ef_write_edge X N v w I T R ∧ is_set T) ∧ ef_advance N I R) ∧ i = I) ∧ h = T) ∧ r = R → related (ef_steps X N) v w"
					(Lsyl ef_steps_put (mpbird (Lsyl c (iand (iand anllr anlr) anr)) (Lsyl anll (Lsyl anll anl)))))
				(!! opsUse i (anld (Lsyl s anr)) (!! opsUse h (Lsyl anlr anl) (!! opsUse r (anrd (Lsyl s (Lsyl anr anll))) k)))))
		(theorem F ef_writes_step ((X N H I T R class) (a b w set))
			#"((a = pr mz H ∧ b = pr I T) ∧ reaches (ef_steps X N) a b) → (is_set T ∧ ef_advance N I R) ∧ w = pr (pAdd I R) (pr (linux_amd64_writeEvent u1 (ef_suffix X N I) R) T) → ef_writes X N H (pAdd I R) (pr (linux_amd64_writeEvent u1 (ef_suffix X N I) R) T)"
			'(exp (Lsyl ef_writes_put (iand (iand (Lsyl anll anl) anrr)
				(Lsyl reaches_step (iand anlr (Lsyl ef_steps_in (iand (iand (iand (Lsyl anlr anl) (iand (Lsyl anlr anr) anrr)) (Lsyl anll anr)) (Lsyl anlr anr)))))))))
		(theorem F pub ef_writes_more ((X N H I T R class))
			#"(ef_writes X N H I T ∧ is_set T) ∧ ef_advance N I R → ef_writes X N H (pAdd I R) (pr (linux_amd64_writeEvent u1 (ef_suffix X N I) R) T)"
			(proof
				(s #"is_set (pr (pAdd I R) (pr (linux_amd64_writeEvent u1 (ef_suffix X N I) R) T))" ym_pair_set)
				(!! opsUse w (La1i s) (sylc (!! eex a (!! eex b ef_writes_step)) (Lsyl anll anl) (iand (iand (Lsyl anlr anl) anlr) anr)))))
	))
