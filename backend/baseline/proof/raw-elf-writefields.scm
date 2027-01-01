(define-library (backend baseline proof raw-elf-writefields)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-writefacts) F) backend/baseline/proof/raw-elf-writefacts:)
		(prefix (only (backend baseline proof raw-elf-loadpost) F) backend/baseline/proof/raw-elf-loadpost:)
		(prefix (only (backend baseline proof raw-elf-wrong) F) backend/baseline/proof/raw-elf-wrong:)
		(prefix (only (model yair raw shapelist) F) model/yair/raw/shapelist:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-writefields"))
		(import-unit F backend/baseline/proof/raw-elf-writefacts:F)
		(import-unit F backend/baseline/proof/raw-elf-loadpost:F)
		(import-unit F backend/baseline/proof/raw-elf-wrong:F)
		(import-unit F model/yair/raw/shapelist:F)

		(theorem F pub rbe_ioResultSets ((R N class) (g d x set))
			#"is_set (yb_set g x (pr (yb_bv u40) R)) ∧ is_set (ym_deps_set d x (ym_new N u1))"
			(proof
				(eq #"a = ym_new N u1 → (is_set (ym_deps_set d x a) ↔ is_set (ym_deps_set d x (ym_new N u1)))" (by congr))
				(iani (ax_mp set_is_set yn_set_set) (ax_mp (! ym_new_set N) (!! eex a @ mpbid eq (La1i rbe_depsSet))))))
		(theorem F pub rbe_writeFields ((W L class) (s g d c t n i m h e x j f v p k q r l z a w u set))
			#"rbe_Raw W L s g d c t n i m h ∧ rbe_writeEffect g d c e t n x j f v p k q h r l m z a w u → (is_set (yb_set g x (pr (yb_bv u40) r)) ∧ is_set (ym_deps_set d x (ym_new (pAdd n k) u1))) ∧ (is_set (bytes_cat t n (bytes_cat w k (ym_emit h (linux_amd64_writeEvent v z r) (union_class q (ym_new n k)) c))) ∧ is_set (pAdd n (pAdd k u2)))"
			(let* ((take '(Lsyl anrl (anld (Lsyl rbe_writeFacts anr))))
					(reads `(Lsyl yc_shape_seq (Lsyl yc_shape_take ,take)))
					(suffix `(sylc seq_catSeq ,reads (La1i (ym_two_seq ym_pair_set ym_pair_set)))))
				`(iand (La1i rbe_ioResultSets) (Lsyl rbe_logSets (iand (Lsyl rbe_rawLog anl) ,suffix)))))
	))
