(define-library (backend baseline proof raw-elf-casestep)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-letstep) F) backend/baseline/proof/raw-elf-letstep:)
		(prefix (only (backend baseline proof raw-elf-dostep) F) backend/baseline/proof/raw-elf-dostep:)
		(prefix (only (backend baseline proof raw-elf-branchstep) F) backend/baseline/proof/raw-elf-branchstep:)
		(prefix (only (backend baseline proof raw-elf-fusedstep) F) backend/baseline/proof/raw-elf-fusedstep:)
		(prefix (only (backend baseline proof raw-elf-jumpstep) F) backend/baseline/proof/raw-elf-jumpstep:)
		(prefix (only (backend baseline proof raw-elf-exitstep) F) backend/baseline/proof/raw-elf-exitstep:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-casestep"))
		(import-unit F backend/baseline/proof/raw-elf-letstep:F)
		(import-unit F backend/baseline/proof/raw-elf-dostep:F)
		(import-unit F backend/baseline/proof/raw-elf-branchstep:F)
		(import-unit F backend/baseline/proof/raw-elf-fusedstep:F)
		(import-unit F backend/baseline/proof/raw-elf-jumpstep:F)
		(import-unit F backend/baseline/proof/raw-elf-exitstep:F)

		(theorem F rbe_stepEither ((U H P Q B A wff)
				(hp #"(U ∧ (H ∧ P)) ∧ B → A") (hq #"(U ∧ (H ∧ Q)) ∧ B → A"))
			#"(U ∧ (H ∧ (P ∨ Q))) ∧ B → A"
			(let ((branch '(iand (iand (anwl anll) (iand (anwl (anld anlr)) anr)) anlr)))
				`(Lmpd (anrd anlr) (eorda (Lsyl hp ,branch) (Lsyl hq ,branch)))))

		(define (step name) `(!! ,name l ls Z r s g d c t n k m h S D I a R K))
		(theorem F pub rbe_stepCases ((W E set) (bound l ls Z r s g d c t n k m h S D I a R K set))
			#"(r ⊆ rbe_Good W E l ls Z ∧ (rbe_head E S D I ∧ rbe_cases W E l ls Z r k S D I)) ∧ (rbe_Basis W E l ls Z ∧ rbe_Live W E l ls Z s g d c t n k m h S D I a R K) → abp_simSure (elf_regStep (x_len E)) (rbe_Cut W E l ls Z h) a"
			`(rbe_stepEither (rbe_stepEither
				(rbe_stepEither ,(step 'rbe_stepLet) ,(step 'rbe_stepDo))
				(rbe_stepEither ,(step 'rbe_stepBranch) ,(step 'rbe_stepFused)))
				(rbe_stepEither ,(step 'rbe_stepJump) ,(step 'rbe_stepExit))))
	))
