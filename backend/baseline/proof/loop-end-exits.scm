(define-library (backend baseline proof loop-end-exits)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf) F) backend/baseline/proof/raw-elf:)
		(prefix (only (backend baseline proof elf-finish-log) F) backend/baseline/proof/elf-finish-log:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-exits"))
		(import-unit F backend/baseline/proof/raw-elf:F)
		(import-unit F backend/baseline/proof/elf-finish-log:F)

		(def F lce_exits ((W class) (dummy c z m t e set)) class
			#"relationClass c z (¬ c = mz ∨ (c = mz ∧ ∃ m ∃ t (z = pair m t ∧ ∃ e (rawFile W e ∧ io_out t e))))")
		(theorem F pub lce_exits_at ((W class) (c z set) (bound m t e set))
			#"pair c z ∈ lce_exits W ↔ ¬ c = mz ∨ (c = mz ∧ ∃ m ∃ t (z = pair m t ∧ ∃ e (rawFile W e ∧ io_out t e)))"
			(proof
				(h #"x = c ∧ y = z → ((¬ x = mz ∨ (x = mz ∧ ∃ m ∃ t (y = pair m t ∧ ∃ e (rawFile W e ∧ io_out t e)))) ↔ (¬ c = mz ∨ (c = mz ∧ ∃ m ∃ t (z = pair m t ∧ ∃ e (rawFile W e ∧ io_out t e)))))" (by congr))
				(!! ym_rel_class x y h)))

		(theorem F lce_exit_log ((W class) (u t set) (bound e set))
			#"u = t → (∃ e (rawFile W e ∧ io_out u e)) → ∃ e (rawFile W e ∧ io_out t e)"
			'(!! eximd e (exp (iand anrl (Lsyl ioLogEq (iand anrr (iand anl (La1i mEqId))))))))
		(theorem F lce_exit_get ((W class) (z m t b u set) (bound e set))
			#"z = pair m t → z = pair b u ∧ ∃ e (rawFile W e ∧ io_out u e) → ∃ e (rawFile W e ∧ io_out t e)"
			(proof
				(j #"z = pair m t ∧ z = pair b u → u = t" (anrd (Lsyl pair_inj_set (mEqTrd (opsSym anr) anl))))
				(exp (sylc (!! lce_exit_log e) (Lsyl j (iand anl anrl)) anrr))))
		(theorem F pub lce_exits_tuple ((W class) (c m t set) (bound e set))
			#"pair c (pair m t) ∈ lce_exits W ↔ ¬ c = mz ∨ (c = mz ∧ ∃ e (rawFile W e ∧ io_out t e))"
			(proof
				(a #"pair c z ∈ lce_exits W ↔ ¬ c = mz ∨ (c = mz ∧ ∃ b ∃ u (z = pair b u ∧ ∃ e (rawFile W e ∧ io_out u e)))" (!! lce_exits_at b u e))
				(d #"z = pair m t → (pair c z ∈ lce_exits W ↔ pair c (pair m t) ∈ lce_exits W)" (by congr))
				(k #"z = pair m t → (∃ b ∃ u (z = pair b u ∧ ∃ e (rawFile W e ∧ io_out u e))) → ∃ e (rawFile W e ∧ io_out t e)" (!! opsElim b (!! opsElim u (!! lce_exit_get e))))
				(p #"z = pair m t ∧ ∃ e (rawFile W e ∧ io_out t e) → z = pair m t ∧ ∃ e (rawFile W e ∧ io_out t e)" Lid)
				(i #"z = pair m t ∧ ∃ e (rawFile W e ∧ io_out t e) → ∃ b ∃ u (z = pair b u ∧ ∃ e (rawFile W e ∧ io_out u e))" (by exi p m t))
				(g #"z = pair m t → (pair c (pair m t) ∈ lce_exits W ↔ ¬ c = mz ∨ (c = mz ∧ ∃ e (rawFile W e ∧ io_out t e)))" (by taut a d k i))
				(ax_mp ym_pair_set (!! eex z g))))
	))
