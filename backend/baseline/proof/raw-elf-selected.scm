(define-library (backend baseline proof raw-elf-selected)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-ih) F) backend/baseline/proof/raw-elf-ih:)
		(prefix (only (backend baseline proof raw-elf-intro) F) backend/baseline/proof/raw-elf-intro:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-selected"))
		(import-unit F backend/baseline/proof/raw-elf-ih:F)
		(import-unit F backend/baseline/proof/raw-elf-intro:F)

		(define (open-rule p)
			`(syl5 (bi1i (!! rbe_ruleAt b u v j)) @ !! opsElim b @ !! opsElim u @ !! opsElim v @ !! opsElim j @ exp ,p))
		(theorem F rbe_ruleDerived ((W E L Ls Z class) (r y set))
			#"r ⊆ rbe_Good W E L Ls Z ∧ iterEdge r y (rbe_Rules W E L Ls Z) → y ∈ rbe_Derived W E L Ls Z"
			`(imp ,(open-rule '(mpbird (Lsyl sxx_elEq (Lsyl anll anr))
				(Lsyl (bi2i rbe_derivedAt) (Lsyl (rbe_CodeI xSetS xSetS xSetS xSetS)
					(iand (Lsyl anlr anr) (sylc rbe_casesMono (Lsyl rbe_ihDerived anl) anrr))))))))
		(theorem F rbe_ruleMatch ((W E L Ls Z class) (r y k S D I set))
			#"iterEdge r y (rbe_Rules W E L Ls Z) ∧ y = rbe_node k S D I → rbe_head E S D I ∧ rbe_cases W E L Ls Z r k S D I"
			`(imp @ Lcom12 ,(open-rule '(mpbid
				(Lsyl rbe_stepEq (Lsyl (rbe_nodeInj xSetS xSetS xSetS xSetS) (mEqTrd (opsSym (Lsyl anll anr)) anl)))
				(iand (Lsyl anlr anr) anrr)))))
		(theorem F pub rbe_selected ((W E L Ls Z class) (bound r y z s g d c t n k m h S D I a R K set)
				(step #"(r ⊆ rbe_Good W E L Ls Z ∧ (rbe_head E S D I ∧ rbe_cases W E L Ls Z r k S D I)) ∧ (rbe_Basis W E L Ls Z ∧ rbe_Live W E L Ls Z s g d c t n k m h S D I a R K) → abp_simSure (elf_regStep (x_len E)) (rbe_Cut W E L Ls Z h) a"))
			#"∀ z (z ∈_set r → z ∈_class rbe_Good W E L Ls Z) → iterEdge r y (rbe_Rules W E L Ls Z) → y ∈_class rbe_Good W E L Ls Z"
			'(Lsyl (exp (!! rbe_goodI s g d c t n k m h S D I a R K rbe_ruleDerived
				(Lsyl step (iand (iand anll (Lsyl rbe_ruleMatch (iand anlr anrl))) anrr)))) (!! rbe_ihSupport z)))
	))
