(define-library (backend baseline proof raw-elf-cutinv)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-ready) F) backend/baseline/proof/raw-elf-ready:)
		(prefix (only (backend amd64-baseline proof sure) F) backend/amd64-baseline/proof/sure:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-cutinv"))
		(import-unit F backend/baseline/proof/raw-elf-ready:F)
		(import-unit F backend/amd64-baseline/proof/sure:F)

		(def F rbe_Update ((h e r set)) wff #"(e = mz ∧ r = h) ∨ (¬ e = mz ∧ r = pr e h)")
		(def F rbe_Outcome ((W E L Ls Z class) (h e c set) (dummy r set)) wff
			#"∀ r (rbe_Update h e r → rbe_Reached W L r ∧ abp_simSure (elf_regStep (x_len E)) (rbe_Ready W E L Ls Z r) c)")
		(theorem F pub rbe_outcomeAt ((W E L Ls Z class) (h e c r set))
			#"rbe_Outcome W E L Ls Z h e c ∧ rbe_Update h e r → rbe_Reached W L r ∧ abp_simSure (elf_regStep (x_len E)) (rbe_Ready W E L Ls Z r) c"
			(proof
				(b #"rbe_Outcome W E L Ls Z h e c → ∀ x (rbe_Update h e x → rbe_Reached W L x ∧ abp_simSure (elf_regStep (x_len E)) (rbe_Ready W E L Ls Z x) c)" Lid)
				(d #"rbe_Outcome W E L Ls Z h e c → rbe_Update h e r → rbe_Reached W L r ∧ abp_simSure (elf_regStep (x_len E)) (rbe_Ready W E L Ls Z r) c" (by inst b r))
				(imp d)))

		(def F rbe_Cut ((W E L Ls Z class) (h set) (dummy a p e c set)) class
			#"{a | (a = mz ∧ rbe_Ended W L h) ∨ ((∃ p pr a p ∈ elf_regStep (x_len E)) ∧ ∀ e ∀ c (pr a (pr e c) ∈ elf_regStep (x_len E) → rbe_Outcome W E L Ls Z h e c))}")
		(theorem F rbe_cutStepEq ((E P class) (a b set))
			#"a = b → (pr a P ∈ elf_regStep (x_len E) ↔ pr b P ∈ elf_regStep (x_len E))" (proof (by congr)))
		(theorem F pub rbe_cutIs ((W E L Ls Z class) (h a set) (bound p e c set))
			#"a ∈ rbe_Cut W E L Ls Z h ↔ (a = mz ∧ rbe_Ended W L h) ∨ ((∃ p pr a p ∈ elf_regStep (x_len E)) ∧ ∀ e ∀ c (pr a (pr e c) ∈ elf_regStep (x_len E) → rbe_Outcome W E L Ls Z h e c))"
			'(bitr (!! mem_class x) @ !! mBeta b @ Lsyl (oreqd (aneq1d Teqeq1)
				(aneqd (!! exeqd p rbe_cutStepEq) (!! aleqd e @ !! aleqd c @ imeq1d rbe_cutStepEq))) (bi2i mSetEq)))
		(theorem F pub rbe_cutI ((G wff) (W E L Ls Z class) (h a set) (bound p e c set)
				(hp #"G → ∃ p pr a p ∈ elf_regStep (x_len E)")
				(ho #"G ∧ pr a (pr e c) ∈ elf_regStep (x_len E) → rbe_Outcome W E L Ls Z h e c"))
			#"G → a ∈ rbe_Cut W E L Ls Z h"
			'(Lsyl (bi2i (!! rbe_cutIs p e c)) (orrd (iand hp (!! iald e @ !! iald c @ exp ho)))))
		(theorem F pub rbe_endedCut ((W E L Ls Z class) (h a set))
			#"a = mz ∧ rbe_Ended W L h → a ∈ rbe_Cut W E L Ls Z h"
			'(Lsyl (bi2i (!! rbe_cutIs p e c)) orl))

		(def F rbe_Inv ((W E L Ls Z class) (a h set)) wff
			#"rbe_Reached W L h ∧ abp_simSure (elf_regStep (x_len E)) (rbe_Cut W E L Ls Z h) a")
		(def F rbe_Closed ((W E L Ls Z class) (dummy h a set)) wff
			#"∀ h ∀ a (a ∈ rbe_Ready W E L Ls Z h → abp_simSure (elf_regStep (x_len E)) (rbe_Cut W E L Ls Z h) a)")
		(theorem F pub rbe_closedI ((G wff) (W E L Ls Z class) (bound h a set)
				(hc #"G ∧ a ∈ rbe_Ready W E L Ls Z h → abp_simSure (elf_regStep (x_len E)) (rbe_Cut W E L Ls Z h) a"))
			#"G → rbe_Closed W E L Ls Z" '(!! iald h @ !! iald a @ exp hc))
		(theorem F pub rbe_closedAt ((W E L Ls Z class) (h a set))
			#"rbe_Closed W E L Ls Z ∧ a ∈ rbe_Ready W E L Ls Z h → abp_simSure (elf_regStep (x_len E)) (rbe_Cut W E L Ls Z h) a"
			(proof
				(b #"rbe_Closed W E L Ls Z → ∀ x ∀ y (y ∈ rbe_Ready W E L Ls Z x → abp_simSure (elf_regStep (x_len E)) (rbe_Cut W E L Ls Z x) y)" Lid)
				(d #"rbe_Closed W E L Ls Z → a ∈ rbe_Ready W E L Ls Z h → abp_simSure (elf_regStep (x_len E)) (rbe_Cut W E L Ls Z h) a" (by inst b h a))
				(imp d)))
		(theorem F pub rbe_viaReady ((W E L Ls Z class) (a h set))
			#"rbe_Closed W E L Ls Z ∧ (rbe_Reached W L h ∧ abp_simSure (elf_regStep (x_len E)) (rbe_Ready W E L Ls Z h) a) → rbe_Inv W E L Ls Z a h"
			'(iand anrl (!! abl_sureVia c anrr (Lsyl rbe_closedAt (iand anll (Lsyl (bi2i (!! mem_class x)) anr))))))
	))
