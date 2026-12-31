(define-library (backend baseline proof raw-elf-maps)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-space) F) backend/baseline/proof/raw-elf-space:)
		(prefix (only (model yair raw batchrf) F) model/yair/raw/batchrf:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-maps"))
		(import-unit F backend/baseline/proof/raw-elf-space:F)
		(import-unit F model/yair/raw/batchrf:F)

		(theorem F pub rbe_pastInitial ((W M class)) #"rbe_Past W M → ym_domain empty_class ⊆ ym_domain M"
			(with-dummies (i z o b e d a c) 'anl))
		(theorem F pub rbe_mapsAt ((G A M class) (x set))
			#"(x ∈ ex_W G ∧ ex_loc G x = ym_space → ex_val G x ⊆ ym_domain M) → ym_maps G A x → A ∈ ym_domain M"
			'(exp (sylc sub_mem (Lmpd anrl anl) anrr)))

		# An own write has the value of the indexed action in this log
		(theorem F rbe_ownSpace ((G D C W N M class) (t x set))
			#"yg_base G t empty_class W N ∧ (ym_deps_ok D C W N ∧ rbe_Past W M) → x ∈ ex_thread G t → x ∈ ex_W G ∧ ex_loc G x = ym_space → ex_val G x ⊆ ym_domain M"
			(proof
				(j #"yg_base G t empty_class W N → x ∈ ex_thread G t → ∃ i (word_below N i ∧ yc_right x = i ∧ x = pair t i)" (!! yg_base_own_index i))
				(w #"yg_base G t empty_class W N → x ∈ ex_thread G t → (yc_write W (yc_right x) ym_space ↔ x ∈ ex_W G ∧ ex_loc G x = ym_space)" yg_base_own_write)
				(v #"yg_base G t empty_class W N → x ∈ ex_thread G t → ex_val G x = yc_val (value W (yc_right x))" (syl6 anr yg_base_own_fields))
				(c #"yc_right x = i → ((yc_write W (yc_right x) ym_space → yc_val (value W (yc_right x)) ⊆ ym_domain M) ↔ (yc_write W i ym_space → yc_val (value W i) ⊆ ym_domain M))" (by congr))
				(a #"ym_deps_ok D C W N ∧ rbe_Past W M → word_below N i → yc_write W i ym_space → yc_val (value W i) ⊆ ym_domain M" rbe_spacePast)
				(p #"ym_deps_ok D C W N ∧ rbe_Past W M → word_below N i ∧ yc_right x = i ∧ x = pair t i → yc_write W (yc_right x) ym_space → yc_val (value W (yc_right x)) ⊆ ym_domain M" (by taut a c))
				(r #"ym_deps_ok D C W N ∧ rbe_Past W M → (∃ i (word_below N i ∧ yc_right x = i ∧ x = pair t i)) → yc_write W (yc_right x) ym_space → yc_val (value W (yc_right x)) ⊆ ym_domain M" (!! opsElim i p))
				(e #"ex_val G x = yc_val (value W (yc_right x)) → (ex_val G x ⊆ ym_domain M ↔ yc_val (value W (yc_right x)) ⊆ ym_domain M)" (by congr))
				(by taut j w v r e)))
		(theorem F rbe_baseSpace ((G D C W N M class) (t x set))
			#"yg_base G t empty_class W N ∧ (ym_deps_ok D C W N ∧ rbe_Past W M) → x ∈ ex_W G ∧ ex_loc G x = ym_space → ex_val G x ⊆ ym_domain M"
			(proof
				(w #"x ∈ ex_W G → x ∈ ex_E G" (Lsyl anl (bi1i in_ex_W)))
				(o #"yg_base G t empty_class W N → (x ∈ ex_thread G t ↔ x ∈ ex_E G ∧ ¬ x ∈ ex_init G)" yg_base_own_event)
				(p #"yg_base G t empty_class W N ∧ (ym_deps_ok D C W N ∧ rbe_Past W M) → x ∈ ex_thread G t → x ∈ ex_W G ∧ ex_loc G x = ym_space → ex_val G x ⊆ ym_domain M" rbe_ownSpace)
				(i #"yg_base G t empty_class W N → x ∈ ex_init G → yc_initial empty_class (ex_loc G x) (ex_val G x)" yg_base_init_value)
				(c #"ex_loc G x = ym_space → (yc_initial empty_class (ex_loc G x) (ex_val G x) ↔ yc_initial empty_class ym_space (ex_val G x))" (by congr))
				(s #"yc_initial empty_class ym_space (ex_val G x) → ex_val G x ⊆ ym_domain empty_class" (Lsyl sub_of_eq yc_space_initial))
				(d #"rbe_Past W M → ym_domain empty_class ⊆ ym_domain M" rbe_pastInitial)
				(u #"ex_val G x ⊆ ym_domain empty_class ∧ ym_domain empty_class ⊆ ym_domain M → ex_val G x ⊆ ym_domain M" sub_trans)
				(by taut w o p i c s d u)))
		(theorem F rbe_baseMaps ((G D C W N M A class) (t x set))
			#"yg_base G t empty_class W N ∧ (ym_deps_ok D C W N ∧ rbe_Past W M) → ym_maps G A x → A ∈ ym_domain M"
			'(Lsyl rbe_mapsAt rbe_baseSpace))
	))
