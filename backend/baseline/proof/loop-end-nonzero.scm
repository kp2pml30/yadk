(define-library (backend baseline proof loop-end-nonzero)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof loop-end-exits) F) backend/baseline/proof/loop-end-exits:)
		(prefix (only (backend baseline proof start-keeps) F) backend/baseline/proof/start-keeps:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-nonzero"))
		(import-unit F backend/baseline/proof/loop-end-exits:F)
		(import-unit F backend/baseline/proof/start-keeps:F)

		(theorem F pub lce_nonzero ((W class) (c z set)) #"¬ c = mz → pair c z ∈ lce_exits W"
			'(Lsyl (bi2i (!! lce_exits_at m t e)) (orld Lid)))
		(theorem F lce_exit_one ((c set)) #"c = u1 → ¬ c = mz"
			(proof
				(n #"¬ u1 = mz" yx_not_same)
				(a #"c = u1 ∧ c = mz → u1 = mz" (mEqTrd (opsSym anl) anr))
				(by taut n a)))
		(theorem F pub lce_refused_sub ((W class)) #"ys_refused ⊆ lce_exits W"
			(proof
				(o #"x ∈ ys_refused ↔ ∃ c ∃ z (zOp c z x ∧ c = u1)" (bitr set_mem (!! relationBit c z)))
				(e #"zOp c z x → pair c z = x" (opsSym (bi1i pair_op)))
				(k #"zOp c z x ∧ c = u1 → x ∈ lce_exits W"
					(sylc mem_eq1 (Lsyl e anl) (Lsyl lce_nonzero (Lsyl lce_exit_one anr))))
				(!! ax_gen x (Lsyl (!! eex c (!! eex z k)) (bi1i o)))))
	))
