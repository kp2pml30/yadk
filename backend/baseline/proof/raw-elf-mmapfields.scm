(define-library (backend baseline proof raw-elf-mmapfields)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-writefields) F) backend/baseline/proof/raw-elf-writefields:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-mmapfields"))
		(import-unit F backend/baseline/proof/raw-elf-writefields:F)

		(theorem F pub rbe_mmapErrorSets ((R class) (g d x set))
			#"is_set (yb_set g x (pr (yb_bv u40) R)) ∧ is_set (ym_deps_set d x empty_class)"
			(proof
				(eq #"a = empty_class → (is_set (ym_deps_set d x a) ↔ is_set (ym_deps_set d x empty_class))" (by congr))
				(iani (ax_mp set_is_set yn_set_set) (ax_mp empty_is_set (!! eex a @ mpbid eq (La1i rbe_depsSet))))))
		(theorem F pub rbe_mmapFields ((W L class) (s g d c t n i m h x a k r y z w set))
			#"rbe_Raw W L s g d c t n i m h ∧ ym_fill r k (seq_rep mz k) (ym_new n u1) c w → (is_set (yb_set g x (pr (yb_bv u40) r)) ∧ is_set (ym_deps_set d x (ym_new n u1))) ∧ (is_set (bytes_cat t n (bytes_cat (ym_two (ym_space_load y (ym_deps d a) c) (ym_space_store z (ym_deps d a) c)) u2 w)) ∧ is_set (pAdd n (pAdd u2 k)))"
			(let ((space '(La1i (ym_two_seq ym_pair_set ym_pair_set)))
					(fill '(Lsyl yc_shape_seq (Lsyl yc_shape_fill anr))))
				`(iand (La1i rbe_ioResultSets) (Lsyl rbe_logSets (iand (Lsyl rbe_rawLog anl) (sylc seq_catSeq ,space ,fill))))))
	))
