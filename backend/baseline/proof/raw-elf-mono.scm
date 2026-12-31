(define-library (backend baseline proof raw-elf-mono)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-rules) F) backend/baseline/proof/raw-elf-rules:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-mono"))
		(import-unit F backend/baseline/proof/raw-elf-rules:F)

		(theorem F rbe_subset ((a b set) (bound z set)) #"∀ z (z ∈_set a → z ∈_set b) → a ⊆ b"
			'(!! iald x @ syl5 (bi1i (!! mem_set u)) @ syl6 (bi2i (!! mem_set u)) inclAt))
		(define rule '(!! rbe_ruleAt k s d i))
		(define (lift p) `(!! eximd k @ !! eximd s @ !! eximd d @ !! eximd i ,p))
		(theorem F pub rbe_mono ((W E L Ls Z class)) #"sx_mono (rbe_Rules W E L Ls Z)"
			`(!! ax_gen a @ !! ax_gen b @ !! iald y @ syl5 (bi1i ,rule) @ syl6 (bi2i ,rule)
				,(lift '(anim2d (Lsyl rbe_casesMono (!! rbe_subset z))))))

		(theorem F rbe_derivedSub ((W E L Ls Z class) (a set) (bound z set))
			#"∀ z (z ∈_set a → sx_ind (rbe_Rules W E L Ls Z) z) → a ⊆ rbe_Derived W E L Ls Z"
			'(!! iald x @ syl5 (bi1i (!! mem_set u)) @ syl6 (sylc (!! sx_abI v w sx_indCong) sx_indSet Lid) (!! sx_allAt z)))
		(theorem F pub rbe_unroll ((W E L Ls Z X class) (bound k s d i set))
			#"sx_ind (rbe_Rules W E L Ls Z) X → ∃ k ∃ s ∃ d ∃ i ((X = rbe_node k s d i ∧ rbe_head E s d i) ∧ rbe_cases W E L Ls Z (rbe_Derived W E L Ls Z) k s d i)"
			`(Lsyl (!! eex y @ imp @ Lcom12 @ !! eex a @ Lcom12 @ exp @ Lmpd (Lsyl (bi1i ,rule) anrr)
				,(lift '(animd (anim1d (Lsyl (Lsyl Lbi1 Teqeq1) anl)) (Lsyl rbe_casesMono (Lsyl (!! rbe_derivedSub z) anrl)))))
				(ax_mp rbe_mono (!! sx_indInv y a z))))
	))
