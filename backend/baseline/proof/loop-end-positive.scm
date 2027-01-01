(define-library (backend baseline proof loop-end-positive)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof elf-finish-layout) F) backend/baseline/proof/elf-finish-layout:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-positive"))
		(import-unit F backend/baseline/proof/elf-finish-layout:F)

		(define (lce_run_fact n) (if (= n 1) 'anl `(Lsyl ,(lce_run_fact (- n 1)) anr)))
		(theorem F lce_run_positive ((A In Stop Blocks Count Opens Opens_end Out End class))
			#"yv_run A In Stop Blocks Count Opens Opens_end Out End → paLT mz Count"
			`(:steps
				(n #"yv_run A In Stop Blocks Count Opens Opens_end Out End → pNat Count" (yz_nat ,(lce_run_fact 5)))
				(l #"yv_run A In Stop Blocks Count Opens Opens_end Out End → ¬ paLT Count u1" (ef_layout_le (La1i mEqId) (ys_m0_is n (La1i mEqId)) ,(lce_run_fact 11)))
				(p #"pNat Count ∧ ¬ paLT Count u1 → paLT mz Count" (by lia :cert ((0 1))))
				(Lsyl p (iand n l))))
		(theorem F pub lce_positive ((L M A In Stop Blocks Count Opens Opens_end Out End Source class))
			#"yr_ok_sink_finish L M A In Stop Blocks Count Opens Opens_end Out End Source → paLT mz Count"
			(proof
				(run #"yr_ok_sink_finish L M A In Stop Blocks Count Opens Opens_end Out End Source → yv_run A In Stop Blocks Count Opens Opens_end Out End" (Lsyl anrl anrl))
				(Lsyl lce_run_positive run)))

		(theorem F lce_zero_valid ((Count class) (z set))
			#"paLT mz Count ∧ (finiteNat z ∧ z = mz) → word_below Count z"
			(proof
				(w #"finiteNat z ∧ paLT z Count → word_below Count z" Lid)
				(Lsyl w (iand anrl (mpbird (Lsyl word_ltCongL anrr) anl)))))
		(theorem F pub lce_zero_mark ((Count D class) (bound b set))
			#"paLT mz Count ∧ ∀ b (pr b mz ∈ D ↔ word_below Count b) → pr mz mz ∈ D"
			(proof
				(a #"(paLT mz Count ∧ ∀ b (pr b mz ∈ D ↔ word_below Count b)) ∧ (finiteNat z ∧ z = mz) → ∀ b (pr b mz ∈ D ↔ word_below Count b)" anlr)
				(i #"(paLT mz Count ∧ ∀ b (pr b mz ∈ D ↔ word_below Count b)) ∧ (finiteNat z ∧ z = mz) → (pr z mz ∈ D ↔ word_below Count z)" (by inst a z))
				(c #"z = mz → (pr z mz ∈ D ↔ pr mz mz ∈ D)" (by congr))
				(!! opsUseNat z (La1i pZeroNat) (mpbid (Lsyl c anrr) (mpbird i (Lsyl lce_zero_valid (iand anll anr)))))))
	))
