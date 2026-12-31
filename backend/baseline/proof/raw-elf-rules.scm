(define-library (backend baseline proof raw-elf-rules)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-node) F) backend/baseline/proof/raw-elf-node:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-rules"))
		(import-unit F backend/baseline/proof/raw-elf-node:F)

		(def F rbe_head ((E S D I class)) wff
			#"(rbe_Regs S ∧ sx_isList sxt_Bind D) ∧ (pNat I ∧ paLT I (x_len E) ∧ paLT (x_addr I) elf_codeEnd)")
		(def F rbe_cases ((W E L Ls Z R K S D I class)) wff
			#"(rbe_let W E L Ls Z R K S D I ∨ rbe_do E Ls Z R K S D I) ∨ (rbe_branch E Ls R K S D I ∨ rbe_fused W E L Ls Z R K S D I) ∨ (rbe_jump W E L Ls Z K S I ∨ rbe_exit E Ls K S I)")

		(define (under names p) (foldr (λ (x p) `(!! eximd ,x ,p)) p names))
		(theorem F rbe_letMono ((W E L Ls Z R Q K S D I class))
			#"R ⊆ Q → rbe_let W E L Ls Z R K S D I → rbe_let W E L Ls Z Q K S D I"
			(under '(x f g b j) '(anim2d (anim2d sub_mem))))
		(theorem F rbe_doMono ((E Ls Z R Q K S D I class))
			#"R ⊆ Q → rbe_do E Ls Z R K S D I → rbe_do E Ls Z Q K S D I"
			(under '(f g b j) '(anim2d (anim2d sub_mem))))
		(theorem F rbe_armsMono ((E Ls R Q S I F O U V A B D class))
			#"R ⊆ Q → rbe_arms E Ls R S I F O U V A B D → rbe_arms E Ls Q S I F O U V A B D"
			(under '(j k) '(anim2d (animd sub_mem sub_mem))))
		(theorem F rbe_branchMono ((E Ls R Q K S D I class))
			#"R ⊆ Q → rbe_branch E Ls R K S D I → rbe_branch E Ls Q K S D I"
			(under '(x u v) '(anim2d rbe_armsMono)))
		(theorem F rbe_fusedMono ((W E L Ls Z R Q K S D I class))
			#"R ⊆ Q → rbe_fused W E L Ls Z R K S D I → rbe_fused W E L Ls Z Q K S D I"
			(under '(x f g o u v) '(anim2d rbe_armsMono)))
		(theorem F pub rbe_casesMono ((W E L Ls Z R Q K S D I class))
			#"R ⊆ Q → rbe_cases W E L Ls Z R K S D I → rbe_cases W E L Ls Z Q K S D I"
			'(orim1d (orimd (orimd rbe_letMono rbe_doMono) (orimd rbe_branchMono rbe_fusedMono))))

		(theorem F rbe_casesSupport ((W E L Ls Z R Q K S D I class))
			#"R = Q → (rbe_cases W E L Ls Z R K S D I ↔ rbe_cases W E L Ls Z Q K S D I)"
			'(ibid (Lsyl rbe_casesMono sub_of_eq) (Lsyl rbe_casesMono (Lsyl sub_of_eq (opsSym Lid)))))
		(theorem F pub rbe_ruleAt ((W E L Ls Z class) (r y set) (bound k s d i set))
			#"iterEdge r y (rbe_Rules W E L Ls Z) ↔ ∃ k ∃ s ∃ d ∃ i ((y = rbe_node k s d i ∧ rbe_head E s d i) ∧ rbe_cases W E L Ls Z r k s d i)"
			'(!! relationAt p q @ exp @ !! exeqd k @ !! exeqd s @ !! exeqd d @ !! exeqd i @ aneqd
				(syl5bb anass (aneq1d (Lsyl Teqeq1 (Lsyl (bi2i mSetEq) anr))))
				(Lsyl rbe_casesSupport (Lsyl (bi2i mSetEq) anl))))
	))
