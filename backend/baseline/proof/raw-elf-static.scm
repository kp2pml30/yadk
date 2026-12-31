(define-library (backend baseline proof raw-elf-static)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf) F) backend/baseline/proof/raw-elf:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-static"))
		(import-unit F backend/baseline/proof/raw-elf:F)

		(def F rbe_Static ((W E L Ls Z class)) wff
			#"(xSet E ∧ elf_file E) ∧ (((yb_layout W L ∧ sx_isNat Z) ∧ (sx_isLabels Ls ∧ abs_lb Ls)) ∧ (rbe_rows W E L Ls Z ∧ rbe_entry W E L))")
		(theorem F pub rbe_fixFile ((W E set) (bound l ls z set)) #"rawFile W E → ∃ l ∃ ls ∃ z rbe_Static W E l ls z"
			(with-dummies (b c d) '(Lmpd anr (!! eximd l @ !! eximd ls @ !! eximd z @ exp @ iand (iand (La1i xSetS) anll) anr))))
		(theorem F pub rbe_staticFile ((W E L Ls Z class)) #"rbe_Static W E L Ls Z → xSet E ∧ elf_file E" 'anl)
		(theorem F pub rbe_staticLabels ((W E L Ls Z class)) #"rbe_Static W E L Ls Z → sx_isNat Z ∧ (sx_isLabels Ls ∧ abs_lb Ls)"
			'(Lsyl (iand anlr anr) anrl))
		(theorem F pub rbe_staticTable ((W E L Ls Z class)) #"rbe_Static W E L Ls Z → (yb_layout W L ∧ rbe_rows W E L Ls Z) ∧ rbe_entry W E L"
			'(iand (iand (Lsyl anll anrl) (Lsyl anl anrr)) (Lsyl anr anrr)))
		(theorem F pub rbe_staticPro ((W E L Ls Z class)) #"rbe_Static W E L Ls Z → abp_kPro E elf_entry"
			(with-dummies (k) '(Lsyl anrl rbe_staticTable)))

		(theorem F pub rbe_startExists ((W E L Ls Z class) (bound a set)) #"rbe_Static W E L Ls Z → ∃ a a ∈ elf_start E"
			'(Lsyl (!! eximi a (bi2i (!! mem_class x))) (Lsyl (!! abp_topStart a) (Lsyl anr rbe_staticFile))))
		(theorem F pub rbe_startFrame ((W E L Ls Z K M class))
			#"rbe_Static W E L Ls Z ∧ (K = elf_memory E ∧ M = mz) → ((xSet E ∧ elf_image K (x_len E) = E) ∧ abp_mem (x_len E) K M) ∧ abl_set (x_len E) E Ls sx_Nil K"
			(proof
				(file #"rbe_Static W E L Ls Z → elf_file E" (Lsyl anr rbe_staticFile))
				(image #"rbe_Static W E L Ls Z → xSet E ∧ elf_image (elf_memory E) (x_len E) = E" (iand (Lsyl anl rbe_staticFile) (Lsyl elf_imageStart (Lsyl anll file))))
				(mem #"rbe_Static W E L Ls Z → abp_mem (x_len E) (elf_memory E) mz" (Lsyl abp_startMem file))
				(frame #"rbe_Static W E L Ls Z → abl_set (x_len E) E Ls sx_Nil (elf_memory E)"
					(iand (iand image (iand (Lsyl abp_memRd mem) (Lsyl elf_fileLen file))) (iand (Lsyl anr rbe_staticLabels) (La1i sx_isList_Nil))))
				(eq #"K = elf_memory E ∧ M = mz → ((((xSet E ∧ elf_image K (x_len E) = E) ∧ abp_mem (x_len E) K M) ∧ abl_set (x_len E) E Ls sx_Nil K) ↔ (((xSet E ∧ elf_image (elf_memory E) (x_len E) = E) ∧ abp_mem (x_len E) (elf_memory E) mz) ∧ abl_set (x_len E) E Ls sx_Nil (elf_memory E)))" (by congr))
				(mpbird (Lsyl eq anr) (anwl (iand (iand image mem) frame)))))
	))
