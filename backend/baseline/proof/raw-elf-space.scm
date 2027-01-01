(define-library (backend baseline proof raw-elf-space)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-raw) F) backend/baseline/proof/raw-elf-raw:)
		(prefix (only (model yair raw latest) F) model/yair/raw/latest:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-space"))
		(import-unit F backend/baseline/proof/raw-elf-raw:F)
		(import-unit F model/yair/raw/latest:F)

		(theorem F pub rbe_spaceAt ((W M class) (i z o v e x q y set))
			#"rbe_Past W M → bytes_at W i z ∧ z = ym_action (pair kind_write (pair ym_space (pair o (pair v e)))) x q y → v ⊆ ym_domain M"
			(proof
				(h #"rbe_Past W M → ∀ i1 ∀ z1 ∀ o1 ∀ v1 ∀ e1 ∀ x1 ∀ q1 ∀ y1 (bytes_at W i1 z1 ∧ z1 = ym_action (pair kind_write (pair ym_space (pair o1 (pair v1 e1)))) x1 q1 y1 → v1 ⊆ ym_domain M)" anr)
				(by inst h i z o v e x q y)))
		(theorem F rbe_spaceAction ((W M B C class) (i z set))
			#"ym_action_ok z B C → rbe_Past W M ∧ bytes_at W i z → yc_kind z = kind_write ∧ yc_loc z = ym_space → yc_val z ⊆ ym_domain M"
			(proof
				(f #"z = ym_action (pair k (pair l (pair o (pair v e)))) x q y → (yc_kind z = k ∧ yc_loc z = l ∧ yc_ord z = o ∧ yc_val z = v ∧ yc_excl z = e) ∧ (yc_data z = x ∧ yc_addr z = q ∧ yc_ctrl z = y)" (yc_fields set_is_set set_is_set set_is_set set_is_set set_is_set set_is_set set_is_set set_is_set))
				(kl #"yc_kind z = k ∧ yc_loc z = l ∧ (yc_kind z = kind_write ∧ yc_loc z = ym_space) → k = kind_write ∧ l = ym_space" (iand (mEqTrd (opsSym anll) anrl) (mEqTrd (opsSym anlr) anrr)))
				(c #"k = kind_write ∧ l = ym_space → (z = ym_action (pair k (pair l (pair o (pair v e)))) x q y ↔ z = ym_action (pair kind_write (pair ym_space (pair o (pair v e)))) x q y)" (by congr))
				(v1 #"yc_val z = v → (yc_val z ⊆ ym_domain M ↔ v ⊆ ym_domain M)" (by congr))
				(a #"rbe_Past W M → bytes_at W i z ∧ z = ym_action (pair kind_write (pair ym_space (pair o (pair v e)))) x q y → v ⊆ ym_domain M" rbe_spaceAt)
				(p #"z = ym_action (pair k (pair l (pair o (pair v e)))) x q y ∧ ym_shape k e x q ∧ ((x ⊆ B ∧ q ⊆ B) ∧ (y ⊆ B ∧ y ⊆ C)) → rbe_Past W M ∧ bytes_at W i z → yc_kind z = kind_write ∧ yc_loc z = ym_space → yc_val z ⊆ ym_domain M" (by taut f kl c v1 a))
				(!! ym_action_ok_use k l o v e x q y p)))
		(theorem F rbe_spacePast ((D C W N M class) (i set))
			#"ym_deps_ok D C W N ∧ rbe_Past W M → word_below N i → yc_write W i ym_space → yc_val (value W i) ⊆ ym_domain M"
			(proof
				(s #"ym_deps_ok D C W N → seq_of W N seq_univ" (anld ym_ok_seq))
				(t #"seq_of W N seq_univ → word_below N i → ∃ z bytes_at W i z" (!! seq_total z))
				(v #"seq_of W N seq_univ → bytes_at W i z → value W i = z" yc_value_at)
				(c #"value W i = z → ((yc_kind (value W i) = kind_write ∧ yc_loc (value W i) = ym_space → yc_val (value W i) ⊆ ym_domain M) ↔ (yc_kind z = kind_write ∧ yc_loc z = ym_space → yc_val z ⊆ ym_domain M))" (by congr))
				(a #"ym_deps_ok D C W N → bytes_at W i z → ym_action_ok z (ym_before W i) C" ym_ok_action)
				(r #"ym_action_ok z (ym_before W i) C → rbe_Past W M ∧ bytes_at W i z → yc_kind z = kind_write ∧ yc_loc z = ym_space → yc_val z ⊆ ym_domain M" rbe_spaceAction)
				(p #"ym_deps_ok D C W N ∧ rbe_Past W M → bytes_at W i z → yc_write W i ym_space → yc_val (value W i) ⊆ ym_domain M" (by taut s v c a r (yc_write W i ym_space)))
				(exp (Lmpd (sylc t (Lsyl s anll) anr) (anwl (!! opsElim z p))))))
	))
