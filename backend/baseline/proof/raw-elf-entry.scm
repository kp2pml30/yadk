(define-library (backend baseline proof raw-elf-entry)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) ex)
		(prefix (only (backend baseline proof raw-elf-seed) F) backend/baseline/proof/raw-elf-seed:)
		(prefix (only (backend baseline proof raw-elf-moves) F) backend/baseline/proof/raw-elf-moves:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-entry"))
		(import-unit F backend/baseline/proof/raw-elf-seed:F)
		(import-unit F backend/baseline/proof/raw-elf-moves:F)

		(def F rbe_Seed ((W E L Ls Z class) (k i S D s z h set) (dummy b R K set)) class
			#"{b | ∃ R ∃ K (K = elf_memory E ∧ rbe_Live W E L Ls Z s z z z z h k z h S D i b R K)}")
		(theorem F rbe_seedEq ((W E L Ls Z class) (k i S D s z h b c R K set))
			#"b = c → (rbe_Live W E L Ls Z s z z z z h k z h S D i b R K ↔ rbe_Live W E L Ls Z s z z z z h k z h S D i c R K)"
			'(aneq2d @ aneq1d @ aneq1d @ aneq1d Teqeq1))
		(theorem F pub rbe_seedIs ((W E L Ls Z class) (k i S D s z h b set) (bound R K set))
			#"b ∈ rbe_Seed W E L Ls Z k i S D s z h ↔ ∃ R ∃ K (K = elf_memory E ∧ rbe_Live W E L Ls Z s z z z z h k z h S D i b R K)"
			'(bitr (!! mem_class x) @ !! mBeta c @ !! exeqd R @ !! exeqd K @ aneq2d @ Lsyl rbe_seedEq (bi2i mSetEq)))
		(theorem F pub rbe_seedSure ((W E L Ls Z class) (k i S D s z h set) (bound a set))
			#"rbe_Static W E L Ls Z ∧ rbe_Nullary W E L Ls Z k i S D s z h → ∀ a (a ∈ elf_start E → abp_simSure (elf_regStep (x_len E)) (rbe_Seed W E L Ls Z k i S D s z h) a)"
			`(!! iald a @ exp @ !! rbe_moves b R K anl (Lsyl anrr (Lsyl anl (Lsyl rbe_nullaryRow anr)))
				@ Lsyl (bi2i (!! rbe_seedIs R K)) ,(ex '(R K) '(iand (Lsyl anll anr) rbe_seedAt))))

		(theorem F pub rbe_Entry ((W E set) (bound l ls Z k i S D s z h a b set))
			#"rawFile W E → ∃ l ∃ ls ∃ Z ∃ k ∃ i ∃ S ∃ D ∃ s ∃ z ∃ h ((rbe_Static W E l ls Z ∧ rbe_Nullary W E l ls Z k i S D s z h) ∧ ((∃ a a ∈ elf_start E) ∧ ∀ b (b ∈ elf_start E → abp_simSure (elf_regStep (x_len E)) (rbe_Seed W E l ls Z k i S D s z h) b)))"
			'(Lsyl (!! eximi l @ !! eximi ls @ !! eximi Z @ Lmpd (!! rbe_nullary k i S D s z h)
				@ !! eximd k @ !! eximd i @ !! eximd S @ !! eximd D @ !! eximd s @ !! eximd z @ !! eximd h
				@ exp @ iand Lid (iand (Lsyl (!! rbe_startExists a) anl) (!! rbe_seedSure b))) (!! rbe_fixFile l ls Z)))
	))
