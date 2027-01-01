(define-library (backend baseline proof raw-elf-path)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw actions) F) model/yair/raw/actions:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-path"))
		(import-unit F model/yair/raw/actions:F)

		(def F rbe_Path ((W I M H J V R class) (dummy q z set)) wff
			#"∃ q ∃ z (q = pair I (pair M H) ∧ z = pair J (pair V R) ∧ reaches (yq_acts W) q z)")
		(theorem F pub rbe_pathAt ((W I M H J V R class) (bound q z set))
			#"rbe_Path W I M H J V R → ∃ q ∃ z (q = pair I (pair M H) ∧ z = pair J (pair V R) ∧ reaches (yq_acts W) q z)" 'Lid)
		(theorem F pub rbe_pathEmpty ((W I M H class)) #"rbe_Path W I M H I M H"
			(proof
				(h #"x = pair I (pair M H) → x = pair I (pair M H) ∧ x = pair I (pair M H) ∧ reaches (yq_acts W) x x" (iand (iand Lid Lid) (La1i reaches_refl)))
				(r #"x = pair I (pair M H) → ∃ q ∃ z (q = pair I (pair M H) ∧ z = pair I (pair M H) ∧ reaches (yq_acts W) q z)" (by exi h x x))
				(ax_mp ym_pair_set (!! eex x r))))
		(theorem F pub rbe_pathOne ((W class) (i a m h v r set))
			#"bytes_at W i a ∧ yq_act a m h v r → rbe_Path W i m h (ms i) v r"
			'(Lsyl (!! yq_one_set q z) (iand (Lsyl (bi1i xEdge) anl) anr)))
		(theorem F pub rbe_pathChain ((W I M H J V R K X Y class))
			#"rbe_Path W I M H J V R ∧ rbe_Path W J V R K X Y → rbe_Path W I M H K X Y"
			'(sylc (!! yq_chain a b d c q z) (Lsyl (!! rbe_pathAt a b) anl) (Lsyl (!! rbe_pathAt d c) anr)))
	))
