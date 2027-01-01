(define-library (backend baseline proof raw-elf-runstep)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-invstep) F) backend/baseline/proof/raw-elf-invstep:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-runstep"))
		(import-unit F backend/baseline/proof/raw-elf-invstep:F)

		(def F rbe_Runs ((W E L Ls Z class) (dummy x a h set)) class
			#"{x | ∃ a ∃ h (x = pr a h ∧ rbe_Inv W E L Ls Z a h)}")
		(theorem F rbe_runsIs ((W E L Ls Z class) (x set) (bound a h set))
			#"x ∈_class rbe_Runs W E L Ls Z ↔ ∃ a ∃ h (x = pr a h ∧ rbe_Inv W E L Ls Z a h)"
			'(!! mBeta b @ !! exeqd a @ !! exeqd h @ aneq1d @ Lsyl Teqeq1 (bi2i mSetEq)))
		(theorem F pub rbe_runsAt ((W E L Ls Z class) (x a h set))
			#"x = pr a h → (x ∈_class rbe_Runs W E L Ls Z ↔ rbe_Inv W E L Ls Z a h)"
			(proof
				(i #"x = pr a h ∧ x = pr b r → a = b ∧ h = r" (Lsyl (iand (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr)) (Lsyl xInj (mEqTrd (opsSym anl) anr))))
				(o #"x = pr a h → x = pr b r ∧ rbe_Inv W E L Ls Z b r → rbe_Inv W E L Ls Z a h" (exp (Lsyl rbe_moveInv (iand (Lsyl i (iand anl anrl)) anrr))))
				(bi #"x = pr a h ∧ rbe_Inv W E L Ls Z a h → ∃ b ∃ r (x = pr b r ∧ rbe_Inv W E L Ls Z b r)" (by builds))
				(bitrd (La1i (!! rbe_runsIs b r)) (ibid (!! opsElim b (!! opsElim r o)) (exp bi)))))

		(theorem F rbe_runCases ((W E L Ls Z class) (a h e c r set))
			#"(rbe_Closed W E L Ls Z ∧ rbe_Inv W E L Ls Z a h) ∧ ((pr a (pr e c) ∈ elf_regStep (x_len E) ∧ rbe_Update h e r) ∨ (run_ub (elf_regStep (x_len E)) a ∧ (c = a ∧ r = pr e h))) → rbe_Inv W E L Ls Z c r"
			(proof
				(s #"rbe_Inv W E L Ls Z a h → ¬ run_ub (elf_regStep (x_len E)) a" rbe_invSafe)
				(t #"(rbe_Closed W E L Ls Z ∧ rbe_Inv W E L Ls Z a h) ∧ (pr a (pr e c) ∈ elf_regStep (x_len E) ∧ rbe_Update h e r) → rbe_Inv W E L Ls Z c r" rbe_invStep)
				(by taut s t)))
		(theorem F rbe_runEdge ((S class) (x y set) (bound a h e c r set))
			#"iterEdge x y (run_step S) → ∃ a ∃ h ∃ e ∃ c ∃ r ((x = pr a h ∧ y = pr c r) ∧ ((pr a (pr e c) ∈ S ∧ rbe_Update h e r) ∨ (run_ub S a ∧ (c = a ∧ r = pr e h))))"
			'(bi1i (!! relationAt u v @ exp @ !! exeqd a @ !! exeqd h @ !! exeqd e @ !! exeqd c @ !! exeqd r @ aneq1d
				@ aneqd (Lsyl Teqeq1 (Lsyl (bi2i mSetEq) anl)) (Lsyl Teqeq1 (Lsyl (bi2i mSetEq) anr)))))
		(theorem F pub rbe_runStep ((W E L Ls Z class) (x y set))
			#"(rbe_Closed W E L Ls Z ∧ x ∈_class rbe_Runs W E L Ls Z) ∧ iterEdge x y (run_step (elf_regStep (x_len E))) → y ∈_class rbe_Runs W E L Ls Z"
			'(sylc (!! opsElim a @ !! opsElim h @ !! opsElim e @ !! opsElim c @ !! opsElim r @ exp
					@ mpbird (Lsyl rbe_runsAt (anrd anrl)) (Lsyl rbe_runCases (iand (iand anll (mpbid (Lsyl rbe_runsAt (anld anrl)) anlr)) anrr)))
				anl (Lsyl (!! rbe_runEdge a h e c r) anr)))
	))
