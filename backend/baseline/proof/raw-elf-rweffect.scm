(define-library (backend baseline proof raw-elf-rweffect)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx lib context) an)
		(prefix (only (model yair raw bodies) F) model/yair/raw/bodies:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-rweffect"))
		(import-unit F model/yair/raw/bodies:F)

		# Each alternative chooses the dependencies of the buffer accesses
		(define choose
			'(eori (!! xPut h set_is_set (orld Lid)) (!! xPut h ym_deps_set_is_set (orrd Lid))))
		(theorem F rbe_readChoice ((d f q k r z i set) (bound h set))
			#"yi_got k z r i → ∃ h ((linux_amd64_count k r ∧ i = bytes_slice z mz r ∧ h = q) ∨ (linux_amd64_error r ∧ i = bytes_empty ∧ h = ym_deps d f))" choose)
		(theorem F rbe_writeChoice ((d f q k r set) (bound h set))
			#"yi_result k r → ∃ h ((linux_amd64_count k r ∧ h = q) ∨ (linux_amd64_error r ∧ h = ym_deps d f))" choose)
		(define (buffer rule)
			`(Lmpd (!! yi_filled_set w) (!! eximd w (exp (Lsyl (bi2i ,rule) Lid)))))
		(theorem F rbe_fill ((P K Z A C class) (bound w set))
			#"bytes_seq Z K → ∃ w ym_fill P K Z A C w" (buffer 'yi_fill_is))
		(theorem F rbe_take ((P K Z A C class) (bound w set))
			#"bytes_seq Z K → ∃ w ym_take P K Z A C w" (buffer 'yi_take_is))

		(theorem F rbe_readData ((m m2 class) (v p k r l set) (bound z i set))
			#"linux_amd64_readRel m v p k r m2 l → ∃ z ∃ i (((bytes_seq z k ∧ m2 = seq_write m p z k) ∧ l = linux_amd64_readEvent v k r i) ∧ yi_got k z r i)"
			'(Lsyl (!! eximi z (!! eximi i (iand (iand anl anrl) anrr))) anr))
		(theorem F rbe_sliceEq ((v k r l z set) (Z class))
			#"z = Z → ((bytes_seq z k ∧ l = linux_amd64_writeEvent v z r) ↔ (bytes_seq Z k ∧ l = linux_amd64_writeEvent v Z r))" (proof (by congr)))
		(theorem F rbe_writeData ((m class) (v p k r l set) (bound z set))
			#"linux_amd64_writeRel m v p k r l → ∃ z (((bytes_seq z k ∧ z = bytes_slice m p k) ∧ l = linux_amd64_writeEvent v z r) ∧ yi_result k r)"
			(let ((same '(mpbird (Lsyl rbe_sliceEq anr) (iand anll (Lsyl anrl anl)))))
				`(Lmpd (Lsyl (!! seq_materialize z) (Lsyl (bi1i seq_bytes) anl))
					(!! eximd z @ exp @ iand (iand (iand (Lsyl anl ,same) anr) (Lsyl anr ,same)) (Lsyl anrr anl)))))

		(define (make data names choice actions intro)
			`(Lmpd (Lsyl ,data anr)
				,(foldr (λ (x p) `(!! eximd ,x ,p))
					`(exp @ Lmpd (Lsyl ,choice anrr) @ !! eximd h @ exp
						@ Lmpd (Lsyl ,actions ,(an 'l 'r 'l 'l 'l)) @ !! eximd w @ exp
						@ !! xPut u ym_pair_set @ Lsyl (iand ,intro anr) @ iand
						,(an 'l 'l 'l 'l 'l) (iand (iand (iand ,(an 'l 'l 'l 'r 'l) ,(an 'l 'l 'r)) anlr) anr)) names)))

		(def F rbe_readEffect ((g d c e t n x j f v p k q y r l m m2 z i h w u class)) wff
			#"(((((bytes_seq z k ∧ m2 = seq_write m p z k) ∧ l = linux_amd64_readEvent v k r i) ∧ ((linux_amd64_count k r ∧ i = bytes_slice z mz r ∧ h = q) ∨ (linux_amd64_error r ∧ i = bytes_empty ∧ h = ym_deps d f))) ∧ ym_fill p k z (union_class h (ym_new n u1)) c w) ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n (bytes_cat (ym_emit y l q c) u2 w)) (pAdd n (pAdd u2 k)) j)")
		(def F rbe_writeEffect ((g d c e t n x j f v p k q y r l m z h w u class)) wff
			#"(((((bytes_seq z k ∧ z = bytes_slice m p k) ∧ l = linux_amd64_writeEvent v z r) ∧ ((linux_amd64_count k r ∧ h = q) ∨ (linux_amd64_error r ∧ h = ym_deps d f))) ∧ ym_take p k z h c w) ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new (pAdd n k) u1)) c e (bytes_cat t n (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v z r) (union_class q (ym_new n k)) c))) (pAdd n (pAdd k u2)) j)")
		(theorem F rbe_readIntro ((m m2 class) (g d c e t n x j f a b v p k q y r l z i h w u set))
			#"(((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped m p k) ∧ q = union_class (ym_deps d f) (union_class (ym_deps d a) (ym_deps d b))) ∧ ym_running y) ∧ (((((bytes_seq z k ∧ m2 = seq_write m p z k) ∧ l = linux_amd64_readEvent v k r i) ∧ ((linux_amd64_count k r ∧ i = bytes_slice z mz r ∧ h = q) ∨ (linux_amd64_error r ∧ i = bytes_empty ∧ h = ym_deps d f))) ∧ ym_fill p k z (union_class h (ym_new n u1)) c w) ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n (bytes_cat (ym_emit y l q c) u2 w)) (pAdd n (pAdd u2 k)) j) →  ym_read_step m g d c e t n x (linux_amd64_read f a b) j u"
			(proof (by builds (open ym_read_step))))
		(theorem F pub rbe_makeRead ((m m2 class) (g d c e t n x j f a b v p k q y r l set) (bound z i h w u set))
			#"((((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped m p k) ∧ q = union_class (ym_deps d f) (union_class (ym_deps d a) (ym_deps d b))) ∧ ym_running y) ∧ linux_amd64_readRel m v p k r m2 l) → ∃ z ∃ i ∃ h ∃ w ∃ u ( ym_read_step m g d c e t n x (linux_amd64_read f a b) j u ∧ rbe_readEffect g d c e t n x j f v p k q y r l m m2 z i h w u)"
			(make '(!! rbe_readData z i) '(z i) '(!! rbe_readChoice h) '(!! rbe_fill w) 'rbe_readIntro))

		(theorem F rbe_writeIntro ((m class) (g d c e t n x j f a b v p k q y r l z h w u set))
			#"(((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped m p k) ∧ q = union_class (ym_deps d f) (union_class (ym_deps d a) (ym_deps d b))) ∧ ym_running y) ∧ (((((bytes_seq z k ∧ z = bytes_slice m p k) ∧ l = linux_amd64_writeEvent v z r) ∧ ((linux_amd64_count k r ∧ h = q) ∨ (linux_amd64_error r ∧ h = ym_deps d f))) ∧ ym_take p k z h c w) ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new (pAdd n k) u1)) c e (bytes_cat t n (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v z r) (union_class q (ym_new n k)) c))) (pAdd n (pAdd k u2)) j) →  ym_write_step m g d c e t n x (linux_amd64_write f a b) j u"
			(proof (by builds (open ym_write_step))))
		(theorem F pub rbe_makeWrite ((m class) (g d c e t n x j f a b v p k q y r l set) (bound z h w u set))
			#"((((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped m p k) ∧ q = union_class (ym_deps d f) (union_class (ym_deps d a) (ym_deps d b))) ∧ ym_running y) ∧ linux_amd64_writeRel m v p k r l) → ∃ z ∃ h ∃ w ∃ u ( ym_write_step m g d c e t n x (linux_amd64_write f a b) j u ∧ rbe_writeEffect g d c e t n x j f v p k q y r l m z h w u)"
			(make '(!! rbe_writeData z) '(z) '(!! rbe_writeChoice h) '(!! rbe_take w) 'rbe_writeIntro))
	))
