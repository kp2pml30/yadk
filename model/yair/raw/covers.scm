(define-library (model yair raw covers)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw last) F) model/yair/raw/last:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/covers"))
		(import-unit F model/yair/raw/last:F)
		# Every space store has a write of its value in G
		(def F local yc_covers ((G W class) (dummy i a x set)) wff
			#"∀ i ∀ a (bytes_at W i a ∧ (yc_kind a = kind_write ∧ yc_loc a = ym_space) → ∃ x ((x ∈ ex_W G ∧ ex_loc G x = ym_space) ∧ ex_val G x = yc_val a))")
		(theorem F yc_covers_of ((bound i a x set) (H wff) (G W class)
				(h #"H → bytes_at W i a ∧ (yc_kind a = kind_write ∧ yc_loc a = ym_space) → ∃ x ((x ∈ ex_W G ∧ ex_loc G x = ym_space) ∧ ex_val G x = yc_val a)"))
			#"H → yc_covers G W" '(!! iald i (!! iald a h)))
		(theorem F yc_covers_at ((G W class) (i a set) (bound x set))
			#"yc_covers G W → bytes_at W i a ∧ (yc_kind a = kind_write ∧ yc_loc a = ym_space) → ∃ x ((x ∈ ex_W G ∧ ex_loc G x = ym_space) ∧ ex_val G x = yc_val a)"
			(proof
				(h #"yc_covers G W → ∀ j ∀ b (bytes_at W j b ∧ (yc_kind b = kind_write ∧ yc_loc b = ym_space) → ∃ x ((x ∈ ex_W G ∧ ex_loc G x = ym_space) ∧ ex_val G x = yc_val b))" Lid)
				(by inst h i a)))
		(theorem F yc_covers_included ((G W V class)) #"yq_included W V → yc_covers G V → yc_covers G W"
			(proof
				(p #"yq_included W V → bytes_at W i a → bytes_at V i a" yq_included_at)
				(q #"yc_covers G V → bytes_at V i a ∧ (yc_kind a = kind_write ∧ yc_loc a = ym_space) → ∃ x ((x ∈ ex_W G ∧ ex_loc G x = ym_space) ∧ ex_val G x = yc_val a)" (!! yc_covers_at x))
				(h #"yq_included W V ∧ yc_covers G V → bytes_at W i a ∧ (yc_kind a = kind_write ∧ yc_loc a = ym_space) → ∃ x ((x ∈ ex_W G ∧ ex_loc G x = ym_space) ∧ ex_val G x = yc_val a)" (by taut p q))
				(exp (!! yc_covers_of i a x h))))
		# A newly mapped address has just the zero octet in the enlarged memory
		(theorem F yc_ever_maps ((G M class) (a x set)) #"yq_functional M → ym_maps G a x → a ∈ ym_domain (ym_ever G M)"
			(proof
				(l #"ym_maps G a x → ym_maps G a x" Lid)
				(e #"ym_maps G a x → ∃ z ym_maps G a z" (by exi l x))
				(m #"pair a b ∈ ym_ever G M ↔ pair a b ∈ M ∨ (b = mz ∧ ¬ value_defined M a ∧ ∃ z ym_maps G a z)" (!! ym_ever_at z))
				(p #"bytes_at (ym_ever G M) a b ↔ pair a b ∈ ym_ever G M" yq_pair_at)
				(q #"bytes_at M a b ↔ pair a b ∈ M" yq_pair_at)
				(f #"yq_functional M → bytes_at M a b → value_defined M a" yq_functional_at)
				(c #"v = mz → (b = v ↔ b = mz)" (by congr))
				(k #"v = mz ∧ (yq_functional M ∧ ym_maps G a x ∧ ¬ value_defined M a) → (bytes_at (ym_ever G M) a b ↔ b = v)" (by taut e m p q f c))
				(r #"yq_functional M ∧ ym_maps G a x ∧ ¬ value_defined M a → value_defined (ym_ever G M) a" (ax_mp ym_no_set (!! eex v (exp (!! yq_defined_one b k)))))
				(d #"value_defined M a → value_defined (ym_ever G M) a" ym_ever_defined)
				(u #"a ∈ ym_domain (ym_ever G M) ↔ value_defined (ym_ever G M) a" yq_domain_at)
				(by taut r d u)))
		(theorem F yc_ever_write ((G M X class) (x set))
			#"yq_functional M → (x ∈ ex_W G ∧ ex_loc G x = ym_space) ∧ ex_val G x = X → X ⊆ ym_domain (ym_ever G M)"
			(proof
				(c #"ex_val G x = X → (a ∈ ex_val G x ↔ a ∈ X)" (by congr))
				(d #"yq_functional M → ym_maps G a x → a ∈ ym_domain (ym_ever G M)" yc_ever_maps)
				(h #"yq_functional M ∧ ((x ∈ ex_W G ∧ ex_loc G x = ym_space) ∧ ex_val G x = X) → a ∈ X → a ∈ ym_domain (ym_ever G M)" (by taut c d (ym_maps G a x)))
				(exp (!! iald a h))))
		(theorem F yc_ever_initial ((G M X class)) #"yc_initial M ym_space X → X ⊆ ym_domain (ym_ever G M)"
			(proof
				(x #"yc_initial M ym_space X → X = ym_domain M" yc_space_initial)
				(c #"X = ym_domain M → (a ∈ X ↔ a ∈ ym_domain M)" (by congr))
				(m #"a ∈ ym_domain M ↔ value_defined M a" yq_domain_at)
				(d #"value_defined M a → value_defined (ym_ever G M) a" ym_ever_defined)
				(u #"a ∈ ym_domain (ym_ever G M) ↔ value_defined (ym_ever G M) a" yq_domain_at)
				(h #"yc_initial M ym_space X → a ∈ X → a ∈ ym_domain (ym_ever G M)" (by taut x c m d u))
				(!! iald a h)))
		(theorem F yc_covers_write ((G M W N class) (i a set))
			#"yq_functional M ∧ yc_covers G W ∧ seq_of W N seq_univ ∧ yc_write W i ym_space → bytes_at W i a → yc_val (value W i) ⊆ ym_domain (ym_ever G M)"
			(proof
				(w #"yc_write W i ym_space → yc_kind (value W i) = kind_write ∧ yc_loc (value W i) = ym_space" yc_write_at)
				(v #"seq_of W N seq_univ → bytes_at W i a → value W i = a" yc_value_at)
				(c #"value W i = a → (yc_kind (value W i) = kind_write ∧ yc_loc (value W i) = ym_space ↔ yc_kind a = kind_write ∧ yc_loc a = ym_space)" (by congr))
				(p #"yc_covers G W → bytes_at W i a ∧ (yc_kind a = kind_write ∧ yc_loc a = ym_space) → ∃ x ((x ∈ ex_W G ∧ ex_loc G x = ym_space) ∧ ex_val G x = yc_val a)" (!! yc_covers_at x))
				(d #"yq_functional M → ∃ x ((x ∈ ex_W G ∧ ex_loc G x = ym_space) ∧ ex_val G x = yc_val a) → yc_val a ⊆ ym_domain (ym_ever G M)" (!! opsElim x yc_ever_write))
				(e #"value W i = a → (yc_val (value W i) ⊆ ym_domain (ym_ever G M) ↔ yc_val a ⊆ ym_domain (ym_ever G M))" (by congr))
				(by taut w v c p d e)))
		(theorem F yc_covers_latest ((G M W N X class) (i set))
			#"yq_functional M ∧ yc_covers G W ∧ seq_of W N seq_univ → yc_latest W N ym_space i ∧ yc_val (value W i) = X → X ⊆ ym_domain (ym_ever G M)"
			(proof
				(w #"yc_latest W N ym_space i → pNat i ∧ paLT i N ∧ yc_write W i ym_space" yc_latest_data)
				(f #"pNat i → finiteNat i" lit_fin)
				(t #"seq_of W N seq_univ → word_below N i → ∃ a bytes_at W i a" (!! seq_total a))
				(d #"yq_functional M ∧ yc_covers G W ∧ seq_of W N seq_univ ∧ yc_write W i ym_space → ∃ a bytes_at W i a → yc_val (value W i) ⊆ ym_domain (ym_ever G M)" (!! opsElim a yc_covers_write))
				(e #"yc_val (value W i) = X → (yc_val (value W i) ⊆ ym_domain (ym_ever G M) ↔ X ⊆ ym_domain (ym_ever G M))" (by congr))
				(by taut w f t d e (word_below N i))))
		(theorem F yc_covers_domain ((G M W N U class))
			#"yq_functional M → yc_covers G W → seq_of W N seq_univ → yc_last M W N ym_space (ym_domain U) → ym_domain U ⊆ ym_domain (ym_ever G M)"
			'(exp (exp (!! yc_last_elim i (La1i (anwr yc_ever_initial)) yc_covers_latest))))
	))
