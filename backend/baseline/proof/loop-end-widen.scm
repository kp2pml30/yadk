(define-library (backend baseline proof loop-end-widen)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-ne)
		(prefix (only (backend baseline proof loop-end-nonzero) F) backend/baseline/proof/loop-end-nonzero:)
		(prefix (only (backend baseline proof loop-end-stdout) F) backend/baseline/proof/loop-end-stdout:)
		(prefix (only (backend baseline proof elf-finish-exits) F) backend/baseline/proof/elf-finish-exits:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-widen"))
		(import-unit F backend/baseline/proof/loop-end-nonzero:F)
		(import-unit F backend/baseline/proof/loop-end-stdout:F)
		(import-unit F backend/baseline/proof/elf-finish-exits:F)

		(theorem F lce_exit_two ((c set)) #"c = u2 → ¬ c = mz"
			`(:steps
				(n #"¬ u2 = mz" ,(bkM-ne 2 0))
				(a #"c = u2 ∧ c = mz → u2 = mz" (mEqTrd (opsSym anl) anr))
				(by taut n a)))
		(theorem F lce_status ((X Len Tr W class) (c n t set))
			#"(bytes_seq X Len ∧ paLT Len blc_most) ∧ (ef_out Tr mz ∧ rawFile W X) → ef_status X Len Tr c t → pair c (pair n t) ∈ lce_exits W"
			(proof
				(o #"((bytes_seq X Len ∧ paLT Len blc_most) ∧ (ef_out Tr mz ∧ rawFile W X)) ∧ (c = mz ∧ ef_writes X Len Tr Len t) → ∃ e (rawFile W e ∧ io_out t e)"
					(Lsyl (!! lce_out_file e) (iand (Lsyl anrr anl) (Lsyl lce_stdout (iand (iand anll (Lsyl anrl anl)) anrr)))))
				(eorda (Lsyl (bi2i (!! lce_exits_tuple e)) (orrd (iand anrl o)))
					(Lsyl (bi2i (!! lce_exits_tuple e)) (orld (Lsyl lce_exit_two anrl))))))
		(theorem F lce_short_exit ((Q wff) (M Tr H Len W class) (c n t set)
				(out #"Q → ef_out Tr mz")
				(file #"(Q ∧ paLT Len blc_most) ∧ ef_patch M n H Len → ef_ready M n H Len ∧ rawFile W (bytes_slice n H Len)"))
			#"Q ∧ ef_short M Tr H Len c n t → pair c (pair n t) ∈ lce_exits W"
			(proof
				(r #"Q ∧ ef_short M Tr H Len c n t → ef_ready M n H Len" anrl)
				(s #"Q ∧ ef_short M Tr H Len c n t → paLT Len blc_most" (Lsyl anlr (anrd r)))
				(f #"Q ∧ ef_short M Tr H Len c n t → rawFile W (bytes_slice n H Len)" (Lsyl (anrd file) (iand (iand anl s) (anld r))))
				(sylc lce_status (iand (iand (Lsyl anrl (anrd r)) s) (iand (Lsyl out anl) f)) anrr)))
		(theorem F pub lce_widen ((Q wff) (M Tr H Len W class) (bound n set)
				(out #"Q → ef_out Tr mz")
				(file #"(Q ∧ paLT Len blc_most) ∧ ef_patch M n H Len → ef_ready M n H Len ∧ rawFile W (bytes_slice n H Len)"))
			#"Q → ef_exits M Tr H Len ⊆ lce_exits W"
			(proof
				(o #"x ∈ ef_exits M Tr H Len ↔ ∃ c ∃ z (zOp c z x ∧ ((¬ paLT Len blc_most ∧ c = u1) ∨ ∃ n ∃ t (z = pair n t ∧ ef_short M Tr H Len c n t)))" (bitr set_mem (!! relationBit c z)))
				(e #"zOp c z x → pair c z = x" (opsSym (bi1i pair_op)))
				(s #"Q → z = pair n t ∧ ef_short M Tr H Len c n t → pair c z ∈ lce_exits W"
					(exp (sylc mem_eq1 (sylc pair_eq (La1i mEqId) (opsSym anrl)) (Lsyl (lce_short_exit out file) (iand anl anrr)))))
				(a #"Q → (¬ paLT Len blc_most ∧ c = u1) ∨ ∃ n ∃ t (z = pair n t ∧ ef_short M Tr H Len c n t) → pair c z ∈ lce_exits W"
					(eord (La1i (Lsyl lce_nonzero (Lsyl lce_exit_one anr))) (!! opsElim n (!! opsElim t s))))
				(k #"Q → zOp c z x ∧ ((¬ paLT Len blc_most ∧ c = u1) ∨ ∃ n ∃ t (z = pair n t ∧ ef_short M Tr H Len c n t)) → x ∈ lce_exits W"
					(exp (sylc mem_eq1 (Lsyl e anrl) (sylc a anl anrr))))
				(!! yk_sub x (exp (sylc (!! opsElim c (!! opsElim z k)) anl (Lsyl (bi1i o) anr))))))
	))
