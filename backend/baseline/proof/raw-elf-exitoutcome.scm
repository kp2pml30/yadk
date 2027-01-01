(define-library (backend baseline proof raw-elf-exitoutcome)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) num)
		(prefix (only (backend baseline proof raw-elf-exitreselect) F) backend/baseline/proof/raw-elf-exitreselect:)
		(prefix (only (backend baseline proof raw-elf-landing) F) backend/baseline/proof/raw-elf-landing:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-exitoutcome"))
		(import-unit F backend/baseline/proof/raw-elf-exitreselect:F)
		(import-unit F backend/baseline/proof/raw-elf-landing:F)

		(theorem F pub rbe_exitOutcome ((W E L Ls Z X class) (s g d c t n k m h w f b set))
			#"(rbe_Raw W L s g d c t n k m h ∧ (k = linux_amd64_exit (natv X) ∧ yb_at g (natv X) (yb_bv u40) w)) ∧ (f = linux_amd64_exitEvent w ∧ b = mz) → rbe_Outcome W E L Ls Z h f b"
			(let* ((nonzero `(mpbird (noteqd (Lsyl Teqeq1 anrl)) (La1i (xPairNe ,(num 60)))))
					(history '(mEqTrd (anld anrr) (Lsyl xEq1 (opsSym (anld anlr)))))
					(land '(Lsyl rbe_landExit (iand (anwl (iand anrr anll)) (iand (anrd anrl) (anrd anrr))))))
				`(Lmpd (Lsyl (!! rbe_exitReselect u r) anl) @ !! opsElim u @ !! opsElim r @ exp
					@ Lsyl rbe_eventOutcome (iand (iand (anwl ,nonzero) ,history) ,land))))
	))
