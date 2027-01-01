(define-library (backend baseline proof loop-end-transport)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof loop-end-rules) F) backend/baseline/proof/loop-end-rules:)
		(prefix (only (backend baseline proof raw-elf) F) backend/baseline/proof/raw-elf:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-transport"))
		(import-unit F backend/baseline/proof/loop-end-rules:F)
		(import-unit F backend/baseline/proof/raw-elf:F)

		# Change the rules of the induction, not the node being derived
		(theorem F lce_ind_eq ((R S X class))
			#"R = S → (sx_ind R X ↔ sx_ind S X)" (proof (by congr)))
		(theorem F lce_code_eq ((W E F L T Ls Z N K S D I class))
			#"E = F ∧ (L = T ∧ Z = N) → (rbe_Code W E L Ls Z K S D I ↔ rbe_Code W F T Ls N K S D I)"
			'(Lsyl lce_ind_eq lce_rules))
		(theorem F lce_row_eq ((W E F L T Ls Z N R class))
			#"E = F ∧ (L = T ∧ Z = N) → (rbe_row W E L Ls Z R ↔ rbe_row W F T Ls N R)"
			(proof
				(n #"Z = N → (paLT (natv l) (natv Z) ↔ paLT (natv l) (natv N))" (Lsyl ordLtCongR natvEq))
				(a #"L = T → (pr (natv l) (x_addr i) ∈ L ↔ pr (natv l) (x_addr i) ∈ T)" (by congr))
				(!! exeqd l (!! exeqd u (!! exeqd t (!! exeqd k (!! exeqd i
					(aneqd (aneq1d (aneq1d (aneq2d (Lsyl n anrr)))) (aneqd (aneq1d (aneq2d (Lsyl a anrl))) lce_code_eq)))))))))
		(theorem F pub lce_transport ((W E F L T Ls Z N class))
			#"E = F ∧ (L = T ∧ Z = N) → (rbe_rows W E L Ls Z ↔ rbe_rows W F T Ls N)"
			(proof
				(w #"Z = N → (word_below (natv Z) b ↔ word_below (natv N) b)" (aneq2d (Lsyl ordLtCongR natvEq)))
				(aneqd (!! aleqd r (imeq2d lce_row_eq)) (!! aleqd b (imeqd (Lsyl w anrr) (!! exeqd d biidd))))))
	))
