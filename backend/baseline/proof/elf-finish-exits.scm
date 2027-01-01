(define-library (backend baseline proof elf-finish-exits)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof elf-finish-file) F) backend/baseline/proof/elf-finish-file:)
		(prefix (only (backend baseline proof elf-finish-writes) F) backend/baseline/proof/elf-finish-writes:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/elf-finish-exits"))
		(import-unit F backend/baseline/proof/elf-finish-file:F)
		(import-unit F backend/baseline/proof/elf-finish-writes:F)

		(def F ef_patch ((M B Out N class)) wff
			#"yi_memory B ∧ (ya_same_but M B (union_class (ym_window (pAdd Out (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u4)))))) u10) empty_class) ∧ (ya_word B (pAdd Out (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u4)))))) u8 N ∧ ya_word B (pAdd Out (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))))) u8 N))")
		(def F ef_ready ((M B Out N class)) wff
			#"ef_patch M B Out N ∧ ((¬ paLT N (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2)))))) ∧ paLT N blc_most) ∧ (bytes_seq (bytes_slice B Out N) N ∧ (elf_file (bytes_slice B Out N) ∧ abp_kPro (bytes_slice B Out N) elf_entry)))")
		(def F ef_failed ((X N H T class) (dummy i h r set)) wff
			#"∃ i ∃ h ∃ r ((ef_writes X N H i h ∧ paLT i N) ∧ ((r = mz ∨ linux_amd64_error r) ∧ T = pr (linux_amd64_writeEvent u1 (ef_suffix X N i) r) h))")
		(def F ef_status ((X N H C T class)) wff
			#"(C = mz ∧ ef_writes X N H N T) ∨ (C = u2 ∧ ef_failed X N H T)")
		(def F ef_short ((M H Out N C B T class)) wff
			#"ef_ready M B Out N ∧ ef_status (bytes_slice B Out N) N H C T")
		(def F ef_exits ((M H Out N class) (dummy c z m t set)) class
			#"relationClass c z ((¬ paLT N blc_most ∧ c = u1) ∨ ∃ m ∃ t (z = pair m t ∧ ef_short M H Out N c m t))")
		(theorem F pub ef_exits_at ((M H Out N class) (c z set) (bound m t set))
			#"pair c z ∈ ef_exits M H Out N ↔ (¬ paLT N blc_most ∧ c = u1) ∨ ∃ m ∃ t (z = pair m t ∧ ef_short M H Out N c m t)"
			(proof (by member)))
		(theorem F pub ef_exit_refused ((M H Out N class) (c z set))
			#"¬ paLT N blc_most ∧ c = u1 → pair c z ∈ ef_exits M H Out N"
			'(Lsyl (bi2i (!! ef_exits_at m t)) (orld Lid)))

		(theorem F ef_short_put ((M H Out N class) (c z m t set))
			#"z = pair m t ∧ ef_short M H Out N c m t → pair c z ∈ ef_exits M H Out N"
			(proof
				(p #"z = pair m t ∧ ef_short M H Out N c m t → z = pair m t ∧ ef_short M H Out N c m t" Lid)
				(q #"z = pair m t ∧ ef_short M H Out N c m t → ∃ b ∃ u (z = pair b u ∧ ef_short M H Out N c b u)" (by exi p m t))
				(Lsyl (bi2i (!! ef_exits_at b u)) (orrd q))))
		(theorem F ef_short_in ((M H Out N C class) (m t set) (s #"is_set C"))
			#"ef_short M H Out N C m t → pair C (pair m t) ∈ ef_exits M H Out N"
			(proof
				(c1 #"c = C → (ef_short M H Out N c m t ↔ ef_short M H Out N C m t)" (by congr))
				(k #"c = C → z = pair m t → ef_short M H Out N C m t → pair C (pair m t) ∈ ef_exits M H Out N"
					(exp (exp (sylc mem_eq1 (sylc pair_eq anll anlr) (Lsyl ef_short_put (iand anlr (mpbird (Lsyl c1 anll) anr)))))))
				(ax_mp ym_pair_set (ax_mp s (!! eex c (!! opsElim z k))))))

		(theorem F ef_image_eq ((X Y N class))
			#"X = Y → (bytes_seq X N ∧ (elf_file X ∧ abp_kPro X elf_entry) ↔ bytes_seq Y N ∧ (elf_file Y ∧ abp_kPro Y elf_entry))"
			(proof (by congr)))
		(theorem F ef_short_get ((M H Out N class) (c m t z b u set))
			#"z = pair m t → z = pair b u ∧ ef_short M H Out N c b u → ef_short M H Out N c m t"
			(proof
				(e #"z = pair m t ∧ z = pair b u → b = m ∧ u = t" (Lsyl pair_inj_set (mEqTrd (opsSym anr) anl)))
				(p #"b = m → (ef_patch M b Out N ↔ ef_patch M m Out N)" (by congr))
				(x #"b = m → bytes_slice b Out N = bytes_slice m Out N" (by congr))
				(f #"b = m → (bytes_seq (bytes_slice b Out N) N ∧ (elf_file (bytes_slice b Out N) ∧ abp_kPro (bytes_slice b Out N) elf_entry) ↔ bytes_seq (bytes_slice m Out N) N ∧ (elf_file (bytes_slice m Out N) ∧ abp_kPro (bytes_slice m Out N) elf_entry))" (Lsyl ef_image_eq x))
				(r #"b = m → (ef_ready M b Out N ↔ ef_ready M m Out N)" (aneqd p (aneq2d f)))
				(s #"b = m ∧ u = t → (ef_status (bytes_slice b Out N) N H c u ↔ ef_status (bytes_slice m Out N) N H c t)" (by congr))
				(by taut e r s (ef_short M H Out N c b u) (ef_short M H Out N c m t))))
		(theorem F pub ef_exits_tuple ((M H Out N class) (c m t set))
			#"pair c (pair m t) ∈ ef_exits M H Out N ↔ (¬ paLT N blc_most ∧ c = u1) ∨ ef_short M H Out N c m t"
			(proof
				(a #"pair c z ∈ ef_exits M H Out N ↔ (¬ paLT N blc_most ∧ c = u1) ∨ ∃ b ∃ u (z = pair b u ∧ ef_short M H Out N c b u)" (!! ef_exits_at b u))
				(d #"z = pair m t → (pair c z ∈ ef_exits M H Out N ↔ pair c (pair m t) ∈ ef_exits M H Out N)" (by congr))
				(k #"z = pair m t → (∃ b ∃ u (z = pair b u ∧ ef_short M H Out N c b u)) → ef_short M H Out N c m t" (!! opsElim b (!! opsElim u ef_short_get)))
				(i #"z = pair m t ∧ ef_short M H Out N c m t → pair c z ∈ ef_exits M H Out N" ef_short_put)
				(g #"z = pair m t → (pair c (pair m t) ∈ ef_exits M H Out N ↔ (¬ paLT N blc_most ∧ c = u1) ∨ ef_short M H Out N c m t)" (by taut a d k i))
				(ax_mp ym_pair_set (!! eex z g))))

		(theorem F pub ef_exit_ok ((M H Out N class) (m t set))
			#"ef_ready M m Out N ∧ ef_writes (bytes_slice m Out N) N H N t → pair mz (pair m t) ∈ ef_exits M H Out N"
			'(Lsyl (ef_short_in (xSetN pZeroNat)) (iand anl (orld (iand (La1i mEqId) anr)))))
		(theorem F ef_failed_in ((X N H T class) (i h r set))
			#"(ef_writes X N H i h ∧ paLT i N) ∧ ((r = mz ∨ linux_amd64_error r) ∧ T = pr (linux_amd64_writeEvent u1 (ef_suffix X N i) r) h) → ef_failed X N H T"
			(proof
				(p #"(ef_writes X N H i h ∧ paLT i N) ∧ ((r = mz ∨ linux_amd64_error r) ∧ T = pr (linux_amd64_writeEvent u1 (ef_suffix X N i) r) h) → (ef_writes X N H i h ∧ paLT i N) ∧ ((r = mz ∨ linux_amd64_error r) ∧ T = pr (linux_amd64_writeEvent u1 (ef_suffix X N i) r) h)" Lid)
				(by exi p i h r)))
		(theorem F pub ef_exit_failed ((M H Out N T class) (m i h r set))
			#"(ef_ready M m Out N ∧ (ef_writes (bytes_slice m Out N) N H i h ∧ paLT i N)) ∧ ((r = mz ∨ linux_amd64_error r) ∧ T = pr (linux_amd64_writeEvent u1 (ef_suffix (bytes_slice m Out N) N i) r) h) → pair u2 (pair m T) ∈ ef_exits M H Out N"
			(proof
				(n #"pNat u2" (by lia))
				(t1 #"T = pr (linux_amd64_writeEvent u1 (ef_suffix (bytes_slice m Out N) N i) r) h → is_set T" (mpbird (!! exeqd x Teqeq2) (La1i ym_pair_set)))
				(q #"t = T → (ef_failed (bytes_slice m Out N) N H t ↔ ef_failed (bytes_slice m Out N) N H T)" (by congr))
				(!! opsUse t (Lsyl t1 anrr) (sylc mem_eq1 (sylc pair_eq (La1i mEqId) (sylc pair_eq (La1i mEqId) anr))
					(Lsyl (ef_short_in (xSetN n)) (iand (Lsyl anll anl) (orrd (iand (La1i mEqId) (mpbird (Lsyl q anr) (Lsyl ef_failed_in (iand (Lsyl anlr anl) anlr)))))))))))
	))
