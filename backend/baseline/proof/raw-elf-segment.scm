(define-library (backend baseline proof raw-elf-segment)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-cover) F) backend/baseline/proof/raw-elf-cover:)
		(prefix (only (backend baseline proof raw-elf-path) F) backend/baseline/proof/raw-elf-path:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-segment"))
		(import-unit F backend/baseline/proof/raw-elf-cover:F)
		(import-unit F backend/baseline/proof/raw-elf-path:F)

		(def F rbe_Segment ((W I M H J V R class)) wff
			#"(rbe_Path W I M H J V R ∧ ym_domain M ⊆ ym_domain V) ∧ (rbe_Clean V ∧ rbe_Cover W I J V)")
		(theorem F pub rbe_segmentPath ((W I M H J V R class))
			#"rbe_Segment W I M H J V R → rbe_Path W I M H J V R" 'anll)
		(theorem F pub rbe_segmentGrow ((W I M H J V R class))
			#"rbe_Segment W I M H J V R → ym_domain M ⊆ ym_domain V" 'anlr)
		(theorem F pub rbe_segmentEnd ((W I M H J V R class))
			#"rbe_Segment W I M H J V R → rbe_Clean V ∧ rbe_Cover W I J V" 'anr)

		(theorem F pub rbe_segmentEmpty ((W I M H class)) #"rbe_Clean M → rbe_Segment W I M H I M H"
			'(iand (iand (La1i rbe_pathEmpty) (La1i sub_refl)) (iand Lid (La1i rbe_coverEmpty))))
		(theorem F pub rbe_segmentOne ((W N class) (i a m h v r set))
			#"((seq_of W N seq_univ ∧ bytes_at W i a) ∧ yq_act a m h v r) ∧ (ym_domain m ⊆ ym_domain v ∧ (rbe_Clean v ∧ rbe_Covered a v)) → rbe_Segment W i m h (ms i) v r"
			'(iand (iand (Lsyl rbe_pathOne (iand (Lsyl anr anll) anlr)) anrl)
				(iand (Lsyl anl anrr) (Lsyl rbe_coverOne (iand anll (Lsyl anr anrr))))))
		(theorem F pub rbe_segmentChain ((W I M H J V R K X Y class))
			#"rbe_Segment W I M H J V R ∧ rbe_Segment W J V R K X Y → rbe_Segment W I M H K X Y"
			(let ((paths '(iand (Lsyl rbe_segmentPath anl) (Lsyl rbe_segmentPath anr)))
					(grow '(Lsyl rbe_segmentGrow anr)) (end '(Lsyl rbe_segmentEnd anr)))
				`(iand (iand (Lsyl rbe_pathChain ,paths) (Lsyl sub_trans (iand (Lsyl rbe_segmentGrow anl) ,grow)))
					(iand (Lsyl anl ,end) (Lsyl rbe_coverChain (iand (iand (Lsyl anr (Lsyl rbe_segmentEnd anl)) ,grow) (Lsyl anr ,end)))))))
	))
