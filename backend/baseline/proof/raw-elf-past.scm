(define-library (backend baseline proof raw-elf-past)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-segment) F) backend/baseline/proof/raw-elf-segment:)
		(prefix (only (backend baseline proof raw-elf-maps) F) backend/baseline/proof/raw-elf-maps:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-past"))
		(import-unit F backend/baseline/proof/raw-elf-segment:F)
		(import-unit F backend/baseline/proof/raw-elf-maps:F)

		(def F rbe_Prefix ((T I W class) (dummy x z set)) wff
			#"∀ x ∀ z (paLT x I ∧ bytes_at W x z → bytes_at T x z)")
		(theorem F pub rbe_pastAt ((T M class) (x z set)) #"rbe_Past T M ∧ bytes_at T x z → rbe_Covered z M"
			'(!! iald o @ !! iald v @ !! iald e @ !! iald d @ !! iald a @ !! iald c @ exp @ sylc rbe_spaceAt anll (iand anlr anr)))
		(theorem F rbe_prefixAt ((T I W class) (x z set)) #"rbe_Prefix T I W → paLT x I ∧ bytes_at W x z → bytes_at T x z"
			(proof
				(p #"rbe_Prefix T I W → ∀ i ∀ v (paLT i I ∧ bytes_at W i v → bytes_at T i v)" Lid)
				(by inst p x z)))
		(theorem F rbe_appendAt ((T I W J M H V R class) (x z set))
			#"(rbe_Past T M ∧ (seq_of W J seq_univ ∧ rbe_Prefix T I W)) ∧ rbe_Segment W I M H J V R → bytes_at W x z → rbe_Covered z V"
			(proof
				(p #"rbe_Prefix T I W → paLT x I ∧ bytes_at W x z → bytes_at T x z" rbe_prefixAt)
				(o #"rbe_Past T M ∧ bytes_at T x z → rbe_Covered z M" rbe_pastAt)
				(g #"rbe_Segment W I M H J V R → ym_domain M ⊆ ym_domain V" rbe_segmentGrow)
				(a #"rbe_Covered z M ∧ ym_domain M ⊆ ym_domain V → rbe_Covered z V" rbe_coveredGrow)
				(b #"seq_of W J seq_univ → bytes_at W x z → pNat x ∧ paLT x J" (syl6 (iand (word_belowNat anl) anlr) seq_bound))
				(n #"rbe_Segment W I M H J V R → (pNat x ∧ ¬ paLT x I ∧ paLT x J) ∧ bytes_at W x z → rbe_Covered z V" (Lsyl rbe_coverAt (Lsyl anr rbe_segmentEnd)))
				(by taut p o g a b n)))
		(theorem F pub rbe_appendPast ((T I W J M H V R class))
			#"(rbe_Past T M ∧ (seq_of W J seq_univ ∧ rbe_Prefix T I W)) ∧ rbe_Segment W I M H J V R → rbe_Past W V ∧ rbe_Clean V"
			(let ((initial '(Lsyl sub_trans (iand (Lsyl rbe_pastInitial anll) (Lsyl rbe_segmentGrow anr))))
					(covered '(sylc rbe_appendAt anl anrl)))
				`(iand (iand ,initial @ !! iald x @ !! iald z @ !! iald o @ !! iald v @ !! iald e @ !! iald d @ !! iald a @ !! iald c
					@ exp @ Lmpd anrr @ Lsyl (!! eal c) @ Lsyl (!! eal a) @ Lsyl (!! eal d) @ Lsyl (!! eal e) @ Lsyl (!! eal v) @ Lsyl (!! eal o) ,covered)
					(Lsyl anl (Lsyl rbe_segmentEnd anr)))))
	))
