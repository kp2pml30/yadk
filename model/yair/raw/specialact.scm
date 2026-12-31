(define-library (model yair raw specialact)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw effectsread) F) model/yair/raw/effectsread:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/specialact"))
		(import-unit F model/yair/raw/effectsread:F)
		# The new value of each special location is the written value or its old one
		(def F local yc_after ((T L A X Y Z class)) wff
			#"(T = kind_write ∧ L = A → Z = X) ∧ (¬ (T = kind_write ∧ L = A) → Z = Y)")
		(def F local yc_change ((T L X U H V J class)) wff
			#"yq_functional V ∧ yc_after T L ym_space X (ym_domain U) (ym_domain V) ∧ yc_after T L ym_io X H J")
		(theorem F yc_after_other ((T L A B X Y Z class) (n #"¬ B = A")) #"L = B → Z = Y → yc_after T L A X Y Z"
			(proof
				(e #"L = B → L = A → B = A" Teqtr3)
				(by taut n e (yc_after T L A X Y Z))))
		(theorem F yc_change_keep ((T L X U H V J class))
			#"¬ T = kind_write → V = U ∧ J = H → yq_functional U → yc_change T L X U H V J"
			(proof
				(c #"V = U → (yq_functional V ↔ yq_functional U)" (by congr))
				(d #"V = U → ym_domain V = ym_domain U" (by congr))
				(by taut c d (yc_after T L ym_space X (ym_domain U) (ym_domain V)) (yc_after T L ym_io X H J) (yc_change T L X U H V J))))
		(theorem F yc_change_regular ((T L X U H V J A B class) (s #"¬ A = ym_space") (i #"¬ A = ym_io"))
			#"L = A → V = B ∧ J = H → yq_functional B → ym_domain B = ym_domain U → yc_change T L X U H V J"
			(proof
				(c #"V = B → (yq_functional V ∧ ym_domain V = ym_domain U ↔ yq_functional B ∧ ym_domain B = ym_domain U)" (by congr))
				(a #"L = A → ym_domain V = ym_domain U → yc_after T L ym_space X (ym_domain U) (ym_domain V)" (yc_after_other s))
				(b #"L = A → J = H → yc_after T L ym_io X H J" (yc_after_other i))
				(by taut c a b (yc_change T L X U H V J))))
		(theorem F yc_change_space ((T L X U H V J class))
			#"T = kind_write ∧ L = ym_space → V = yq_remap U X ∧ J = H → yq_functional U → yc_change T L X U H V J"
			(proof
				(f #"yq_functional U → yq_functional (yq_remap U X)" yq_remap_functional)
				(d #"yq_functional U → ym_domain (yq_remap U X) = X" yq_remap_domain)
				(c #"V = yq_remap U X → (yq_functional V ∧ ym_domain V = X ↔ yq_functional (yq_remap U X) ∧ ym_domain (yq_remap U X) = X)" (by congr))
				(b #"L = ym_space → J = H → yc_after T L ym_io X H J" (yc_after_other yq_space_no_io))
				(by taut f d c b (yc_after T L ym_space X (ym_domain U) (ym_domain V)) (yc_change T L X U H V J))))
		(theorem F yc_change_io ((T L X U H V J class))
			#"T = kind_write ∧ L = ym_io → V = U ∧ J = X → yq_functional U → yc_change T L X U H V J"
			(proof
				(c #"V = U → (yq_functional V ↔ yq_functional U)" (by congr))
				(d #"V = U → ym_domain V = ym_domain U" (by congr))
				(n #"¬ ym_io = ym_space" (ax_mp yq_space_no_io (ax_mp Teqcom con3)))
				(a #"L = ym_io → ym_domain V = ym_domain U → yc_after T L ym_space X (ym_domain U) (ym_domain V)" (yc_after_other n))
				(by taut c d a (yc_after T L ym_io X H J) (yc_change T L X U H V J))))
		(theorem F yc_change_octet ((T L U H V J class) (x a set))
			#"L = ym_octet a ∧ value_defined U a → V = seq_write U a (bytes_one x) u1 ∧ J = H → yq_functional U → yc_change T L x U H V J"
			(proof
				(f #"yq_functional U → yq_functional (seq_write U a (bytes_one x) u1)" yq_octet_functional)
				(d #"value_defined U a → ym_domain (seq_write U a (bytes_one x) u1) = ym_domain U" yq_octet_domain)
				(r #"L = ym_octet a → V = seq_write U a (bytes_one x) u1 ∧ J = H → yq_functional (seq_write U a (bytes_one x) u1) → ym_domain (seq_write U a (bytes_one x) u1) = ym_domain U → yc_change T L x U H V J" (yc_change_regular yq_octet_no_space yq_octet_no_io))
				(by taut f d r)))
		(theorem F yc_change_word ((T L U H V J class) (x a k set))
			#"L = ym_word a k ∧ ym_mapped U a k → V = seq_write U a (mem_raw_le k x) k ∧ J = H → yq_functional U → yc_typed L x → yc_change T L x U H V J"
			(proof
				(c #"L = ym_word a k → (yc_typed L x ↔ yc_typed (ym_word a k) x)" (by congr))
				(t #"yc_typed (ym_word a k) x → (pNat a ∧ pNat k) ∧ yb_bits (pMul u8 k) x" yc_word_typed)
				(n #"yb_bits (pMul u8 k) x → pNat x" yq_bits_nat)
				(f #"pNat a ∧ pNat k ∧ pNat x → yq_functional U → yq_functional (seq_write U a (mem_raw_le k x) k)" yq_word_functional)
				(d #"pNat a ∧ pNat k ∧ pNat x → ym_mapped U a k → ym_domain (seq_write U a (mem_raw_le k x) k) = ym_domain U" yq_word_domain)
				(r #"L = ym_word a k → V = seq_write U a (mem_raw_le k x) k ∧ J = H → yq_functional (seq_write U a (mem_raw_le k x) k) → ym_domain (seq_write U a (mem_raw_le k x) k) = ym_domain U → yc_change T L x U H V J" (yc_change_regular yq_word_no_space yq_word_no_io))
				(by taut c t n f d r)))
		(theorem F yc_effect_change ((T L U H V J class) (x set))
			#"yq_effect T L U H V J x → yq_functional U → (T = kind_write → yc_typed L x) → yc_change T L x U H V J"
			(proof
				(u #"yq_effect T L U H V J x → ¬ T = kind_write → V = U ∧ J = H" yd_unchanged)
				(b #"¬ T = kind_write → V = U ∧ J = H → yq_functional U → yc_change T L x U H V J" yc_change_keep)
				(p #"T = kind_write → T = kind_fence → kind_write = kind_fence" Teqtr3)
				(q #"T = kind_read → T = kind_write → kind_read = kind_write" Teqtr3)
				(d #"¬ kind_read = kind_write ∧ ¬ kind_read = kind_fence ∧ ¬ kind_write = kind_fence" kinds_differ)
				(o #"L = ym_octet a ∧ value_defined U a → V = seq_write U a (bytes_one x) u1 ∧ J = H → yq_functional U → yc_change T L x U H V J" yc_change_octet)
				(w #"L = ym_word a k ∧ ym_mapped U a k → V = seq_write U a (mem_raw_le k x) k ∧ J = H → yq_functional U → yc_typed L x → yc_change T L x U H V J" yc_change_word)
				(co #"(L = ym_octet a ∧ (value_defined U a ∧ J = H)) ∧ ((T = kind_read ∧ (bytes_at U a x ∧ V = U)) ∨ (T = kind_write ∧ V = seq_write U a (bytes_one x) u1)) → T = kind_write → yq_functional U → yc_change T L x U H V J" (by taut o d q))
				(cw #"(L = ym_word a k ∧ (ym_mapped U a k ∧ J = H)) ∧ ((T = kind_read ∧ (bytes_slice U a k = mem_raw_le k x ∧ V = U)) ∨ (T = kind_write ∧ V = seq_write U a (mem_raw_le k x) k)) → T = kind_write → yq_functional U → yc_typed L x → yc_change T L x U H V J" (by taut w d q))
				(ao #"yq_on_octet T L U H V J x → T = kind_write → yq_functional U → yc_change T L x U H V J" (!! eex a co))
				(aw #"yq_on_word T L U H V J x → T = kind_write → yq_functional U → yc_typed L x → yc_change T L x U H V J" (!! eex a (!! eex k cw)))
				(s #"T = kind_write ∧ L = ym_space → V = yq_remap U x ∧ J = H → yq_functional U → yc_change T L x U H V J" yc_change_space)
				(i #"T = kind_write ∧ L = ym_io → V = U ∧ J = x → yq_functional U → yc_change T L x U H V J" yc_change_io)
				(by taut u b p q d ao aw s i (yq_effect T L U H V J x))))
		(theorem F yc_act_change ((A U H V J class))
			#"yq_act A U H V J → yc_valid A → yq_functional U → yc_change (yc_kind A) (yc_loc A) (yc_val A) U H V J"
			(proof
				(t #"yc_valid A → yc_kind A = kind_read ∨ yc_kind A = kind_write → ¬ yc_ord A = ord_sc ∧ yc_typed (yc_loc A) (yc_val A)" yc_valid_access)
				(c #"yc_val A = x → (yc_typed (yc_loc A) (yc_val A) ↔ yc_typed (yc_loc A) x)" (by congr))
				(b #"yc_val A = x → (yc_change (yc_kind A) (yc_loc A) (yc_val A) U H V J ↔ yc_change (yc_kind A) (yc_loc A) x U H V J)" (by congr))
				(h #"yq_effect (yc_kind A) (yc_loc A) U H V J x → yq_functional U → (yc_kind A = kind_write → yc_typed (yc_loc A) x) → yc_change (yc_kind A) (yc_loc A) x U H V J" yc_effect_change)
				(!! yc_act_elim x (by taut t c b h))))
	))
