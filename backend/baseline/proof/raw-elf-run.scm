(define-library (backend baseline proof raw-elf-run)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-runstep) F) backend/baseline/proof/raw-elf-runstep:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-run"))
		(import-unit F backend/baseline/proof/raw-elf-runstep:F)

		(theorem F pub rbe_runFold ((W E L Ls Z class) (x y n set))
			#"(rbe_Closed W E L Ls Z ∧ x ∈_class rbe_Runs W E L Ls Z) ∧ foldVal x (run_step (elf_regStep (x_len E))) n y → y ∈_class rbe_Runs W E L Ls Z"
			'(!! xReach v w rbe_runStep))
		(theorem F pub rbe_runHistory ((W E L Ls Z class) (a z b h x y n set))
			#"(rbe_Closed W E L Ls Z ∧ (z = mz ∧ rbe_Inv W E L Ls Z a z)) ∧ ((x = pr a mz ∧ y = pr b h) ∧ foldVal x (run_step (elf_regStep (x_len E))) n y) → rbe_Reached W L h"
			(let* ((start '(mEqTrd (anld anrl) (opsSym (Lsyl xEq2 (anld anlr)))))
					(in `(mpbird (Lsyl rbe_runsAt ,start) (anrd anlr)))
					(out `(Lsyl rbe_runFold (iand (iand anll ,in) anrr))))
				`(anld (mpbid (Lsyl rbe_runsAt (anrd anrl)) ,out))))
	))
