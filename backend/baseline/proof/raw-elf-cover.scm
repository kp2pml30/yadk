(define-library (backend baseline proof raw-elf-cover)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-raw) F) backend/baseline/proof/raw-elf-raw:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-cover"))
		(import-unit F backend/baseline/proof/raw-elf-raw:F)

		(def F rbe_Covered ((Z M class) (dummy o v e d a c set)) wff
			#"∀ o ∀ v ∀ e ∀ d ∀ a ∀ c (Z = ym_action (pair kind_write (pair ym_space (pair o (pair v e)))) d a c → v ⊆ ym_domain M)")
		(def F rbe_Cover ((W I J M class) (dummy x z set)) wff
			#"∀ x ∀ z ((pNat x ∧ ¬ paLT x I ∧ paLT x J) ∧ bytes_at W x z → rbe_Covered z M)")
		(theorem F pub rbe_coverAt ((W I J M class) (x z set))
			#"rbe_Cover W I J M → (pNat x ∧ ¬ paLT x I ∧ paLT x J) ∧ bytes_at W x z → rbe_Covered z M"
			(proof
				(h #"rbe_Cover W I J M → ∀ i ∀ v ((pNat i ∧ ¬ paLT i I ∧ paLT i J) ∧ bytes_at W i v → rbe_Covered v M)" Lid)
				(by inst h x z)))
		(theorem F pub rbe_coverEmpty ((W I M class)) #"rbe_Cover W I I M"
			'(!! ax_gen x @ !! ax_gen z @ sylc absurd (Lsyl anlr anl) anlr))
		(theorem F pub rbe_coverOne ((W N M class) (i z set))
			#"(seq_of W N seq_univ ∧ bytes_at W i z) ∧ rbe_Covered z M → rbe_Cover W i (ms i) M"
			(proof
				(n #"seq_of W N seq_univ → bytes_at W i z → pNat i" (syl6 (word_belowNat anl) seq_bound))
				(l #"pNat x ∧ pNat i → paLT x (ms i) → x = i ∨ paLT x i" (by lia :cert ((0 1))))
				(c #"x = i → (bytes_at W x v ↔ bytes_at W i v)" (by subst))
				(u #"seq_of W N seq_univ → bytes_at W i z → bytes_at W i v → z = v" (exp (syl6 (bi2i mSetEq) (sylc seq_unique anl anr))))
				(e #"z = v → (rbe_Covered z M ↔ rbe_Covered v M)" (by congr))
				(p #"(seq_of W N seq_univ ∧ bytes_at W i z) ∧ rbe_Covered z M → (pNat x ∧ ¬ paLT x i ∧ paLT x (ms i)) ∧ bytes_at W x v → rbe_Covered v M" (by taut n l c u e))
				(!! iald x @ !! iald v p)))
		(theorem F rbe_coveredGrow ((Z U V class))
			#"rbe_Covered Z U ∧ ym_domain U ⊆ ym_domain V → rbe_Covered Z V"
			'(!! iald o @ !! iald v @ !! iald e @ !! iald d @ !! iald a @ !! iald c @ exp
				@ Lsyl sub_trans (iand (Lmpd anr (Lsyl (!! eal c) @ Lsyl (!! eal a) @ Lsyl (!! eal d) @ Lsyl (!! eal e) @ Lsyl (!! eal v) @ Lsyl (!! eal o) anll)) anlr)))
		(theorem F pub rbe_coverChain ((W I J K U V class))
			#"(rbe_Cover W I J U ∧ ym_domain U ⊆ ym_domain V) ∧ rbe_Cover W J K V → rbe_Cover W I K V"
			(proof
				(a #"rbe_Cover W I J U → (pNat x ∧ ¬ paLT x I ∧ paLT x J) ∧ bytes_at W x z → rbe_Covered z U" rbe_coverAt)
				(b #"rbe_Cover W J K V → (pNat x ∧ ¬ paLT x J ∧ paLT x K) ∧ bytes_at W x z → rbe_Covered z V" rbe_coverAt)
				(g #"rbe_Covered z U ∧ ym_domain U ⊆ ym_domain V → rbe_Covered z V" rbe_coveredGrow)
				(p #"(rbe_Cover W I J U ∧ ym_domain U ⊆ ym_domain V) ∧ rbe_Cover W J K V → (pNat x ∧ ¬ paLT x I ∧ paLT x K) ∧ bytes_at W x z → rbe_Covered z V" (by taut a b g))
				(!! iald x @ !! iald z p)))
	))
