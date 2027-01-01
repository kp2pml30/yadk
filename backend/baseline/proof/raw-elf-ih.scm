(define-library (backend baseline proof raw-elf-ih)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-good) F) backend/baseline/proof/raw-elf-good:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-ih"))
		(import-unit F backend/baseline/proof/raw-elf-good:F)

		(theorem F pub rbe_ihSupport ((W E L Ls Z class) (r set) (bound z set))
			#"∀ z (z ∈_set r → z ∈_class rbe_Good W E L Ls Z) → r ⊆ rbe_Good W E L Ls Z"
			'(!! iald x @ syl5 (bi1i (!! mem_set u)) @ syl6 sx_elOf (!! sx_hypAt z)))
		(theorem F pub rbe_ihDerived ((W E L Ls Z P class))
			#"P ⊆ rbe_Good W E L Ls Z → P ⊆ rbe_Derived W E L Ls Z"
			'(!! iald x @ syl6 rbe_goodDerived sub_mem))
		(theorem F pub rbe_ihCode ((W E L Ls Z P U A B J class))
			#"P ⊆ rbe_Good W E L Ls Z ∧ rbe_node U A B J ∈ P → rbe_Code W E L Ls Z U A B J"
			'(Lsyl (bi1i rbe_derivedAt) (sylc sub_mem (Lsyl rbe_ihDerived anl) anr)))
		(theorem F pub rbe_ihNode ((P U A B J class) (k S D I set))
			#"(k = U ∧ S = A) ∧ (D = B ∧ I = J) → rbe_node U A B J ∈ P → rbe_node k S D I ∈ P"
			'(Lsyl xElL (opsSym (sylc pair_eq anll (sylc pair_eq anlr (sylc pair_eq anrl anrr))))))
		(theorem F pub rbe_ihCut ((W E L Ls Z P class) (bound s g d c t n k m h S D I a R K set))
			#"(P ⊆ rbe_Good W E L Ls Z ∧ rbe_node k S D I ∈ P) ∧ (rbe_Basis W E L Ls Z ∧ (rbe_Raw W L s g d c t n k m h ∧ rbe_Head W E L Ls Z k S D I g m a R K)) → abp_simSure (elf_regStep (x_len E)) (rbe_Cut W E L Ls Z h) a"
			'(sylc (!! rbe_goodAt s g d c t n k m h S D I a R K) (sylc sub_mem anll anlr) (iand anrl (Lsyl rbe_Join anrr))))
	))
