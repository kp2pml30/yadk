(define-library (backend baseline proof raw-elf-good)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-static) F) backend/baseline/proof/raw-elf-static:)
		(prefix (only (backend baseline proof raw-elf-cutinv) F) backend/baseline/proof/raw-elf-cutinv:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-good"))
		(import-unit F backend/baseline/proof/raw-elf-static:F)
		(import-unit F backend/baseline/proof/raw-elf-cutinv:F)

		(def F rbe_Basis ((W E L Ls Z class)) wff
			#"(ym_wf W (adjoin_class empty_class (pair u1 mz)) empty_class ∧ ¬ ym_ub W (adjoin_class empty_class (pair u1 mz)) empty_class) ∧ rbe_Static W E L Ls Z")
		(def F rbe_Good ((W E L Ls Z class) (dummy x s g d c t n k m h S D I a R K set)) class
			#"{x | x ∈ rbe_Derived W E L Ls Z ∧ ∀ s ∀ g ∀ d ∀ c ∀ t ∀ n ∀ k ∀ m ∀ h ∀ S ∀ D ∀ I ∀ a ∀ R ∀ K (x = rbe_node k S D I ∧ (rbe_Basis W E L Ls Z ∧ rbe_Live W E L Ls Z s g d c t n k m h S D I a R K) → abp_simSure (elf_regStep (x_len E)) (rbe_Cut W E L Ls Z h) a)}")
		(define names '(s g d c t n k m h S D I a R K))
		(define (all op p) (foldr (λ (x p) `(!! ,op ,x ,p)) p names))
		(define same `(aneqd sxx_elEq ,(all 'aleqd '(imeq1d (aneq1d Teqeq1)))))
		(theorem F pub rbe_goodI ((G wff) (W E L Ls Z class) (y set) (bound s g d c t n k m h S D I a R K set)
				(hd #"G → y ∈ rbe_Derived W E L Ls Z")
				(go #"G ∧ (y = rbe_node k S D I ∧ (rbe_Basis W E L Ls Z ∧ rbe_Live W E L Ls Z s g d c t n k m h S D I a R K)) → abp_simSure (elf_regStep (x_len E)) (rbe_Cut W E L Ls Z h) a"))
			#"G → y ∈_class rbe_Good W E L Ls Z"
			`(Lsyl (bi2i (ax_mp mEqId (!! indBeta x ,same))) (iand hd ,(all 'iald '(exp go)))))
		(theorem F pub rbe_goodDerived ((W E L Ls Z X class))
			#"X ∈ rbe_Good W E L Ls Z → X ∈ rbe_Derived W E L Ls Z"
			`(anld (!! sx_abE x v ,same)))
		(theorem F rbe_goodMatch ((W E L Ls Z X class) (bound s g d c t n k m h S D I a R K set))
			#"X ∈ rbe_Good W E L Ls Z → X = rbe_node k S D I ∧ (rbe_Basis W E L Ls Z ∧ rbe_Live W E L Ls Z s g d c t n k m h S D I a R K) → abp_simSure (elf_regStep (x_len E)) (rbe_Cut W E L Ls Z h) a"
			(fold (λ (p x) `(Lsyl (!! eal ,x) ,p)) `(anrd (!! sx_abE x v ,same)) names))
		(theorem F pub rbe_goodAt ((W E L Ls Z class) (bound s g d c t n k m h S D I a R K set))
			#"rbe_node k S D I ∈ rbe_Good W E L Ls Z → rbe_Basis W E L Ls Z ∧ rbe_Live W E L Ls Z s g d c t n k m h S D I a R K → abp_simSure (elf_regStep (x_len E)) (rbe_Cut W E L Ls Z h) a"
			`(exp @ !! opsUse y (Lsyl sxx_elSet anl) @ sylc (!! rbe_goodMatch ,@names) (mpbird (Lsyl sxx_elEq anr) anll) (iand anr anlr)))
	))
