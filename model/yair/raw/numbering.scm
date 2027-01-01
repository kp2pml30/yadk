(define-library (model yair raw numbering)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw tags) F) model/yair/raw/tags:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/numbering"))
		(import-unit F model/yair/raw/tags:F)
		# Number the events of t by their action indices
		(def F local yg_number ((t set) (N class) (dummy i a set)) class #"relationClass i a (word_below N i ∧ a = pair t i)")
		(theorem F yg_number_at ((t i a set) (N class)) #"bytes_at (yg_number t N) i a ↔ word_below N i ∧ a = pair t i"
			(proof
				(c #"j = i ∧ b = a → (word_below N j ∧ b = pair t j ↔ word_below N i ∧ a = pair t i)" (by subst))
				(m #"pair i a ∈ yg_number t N ↔ word_below N i ∧ a = pair t i" (!! ym_rel_class j b c))
				(bitr yq_pair_at m)))
		(theorem F yg_number_total ((t i set) (N class) (bound a set)) #"word_below N i → ∃ a bytes_at (yg_number t N) i a"
			(proof
				(h #"word_below N i ∧ b = pair t i → bytes_at (yg_number t N) i b" (bi2i yg_number_at))
				(k #"word_below N i ∧ b = pair t i → ∃ a bytes_at (yg_number t N) i a" (by exi h b))
				(!! opsUse b (La1i ym_pair_set) k)))
		(theorem F yg_number_unique ((t i a b set) (N class)) #"bytes_at (yg_number t N) i a → bytes_at (yg_number t N) i b → a =s b"
			(proof
				(m #"bytes_at (yg_number t N) i a ↔ word_below N i ∧ a = pair t i" yg_number_at)
				(n #"bytes_at (yg_number t N) i b ↔ word_below N i ∧ b = pair t i" yg_number_at)
				(e #"a = pair t i → b = pair t i → a = b" Teqtr4)
				(s #"a = b ↔ a =s b" mSetEq)
				(by taut m n e s)))
		(theorem F yg_number_seq ((t set) (N V class) (bound i a set))
			#"pNat N → ∀ i ∀ a (word_below N i ∧ a = pair t i → a ∈ V) → seq_of (yg_number t N) N V"
			(proof
				(p #"q ∈_class relationClass i a (word_below N i ∧ a = pair t i) → ∃ i ∃ a zOp i a q" (!! lit_relPairs i a))
				(s #"∀ q (q ∈_class yg_number t N → ∃ i ∃ a zOp i a q)" (!! ax_gen q p))
				(o #"∀ i (word_below N i → ∃ a bytes_at (yg_number t N) i a)" (!! ax_gen i (!! yg_number_total a)))
				(m #"bytes_at (yg_number t N) i a ↔ word_below N i ∧ a = pair t i" yg_number_at)
				(v #"a ∈ V ↔ a ∈_class V" set_mem)
				(b #"(word_below N i ∧ a = pair t i → a ∈ V) → bytes_at (yg_number t N) i a → word_below N i ∧ a ∈_class V" (by taut m v))
				(r #"∀ i ∀ a (word_below N i ∧ a = pair t i → a ∈ V) → ∀ i ∀ a (bytes_at (yg_number t N) i a → word_below N i ∧ a ∈_class V)" (!! alimi i (!! alimi a b)))
				(u #"∀ i ∀ a ∀ c (bytes_at (yg_number t N) i a → bytes_at (yg_number t N) i c → a =s c)" (!! ax_gen i (!! ax_gen a (!! ax_gen c yg_number_unique))))
				(e #"pNat N ∧ ∀ q (q ∈_class yg_number t N → ∃ i ∃ a zOp i a q) ∧ ∀ i (word_below N i → ∃ a bytes_at (yg_number t N) i a) ∧ ∀ i ∀ a (bytes_at (yg_number t N) i a → word_below N i ∧ a ∈_class V) ∧ ∀ i ∀ a ∀ c (bytes_at (yg_number t N) i a → bytes_at (yg_number t N) i c → a =s c) → seq_of (yg_number t N) N V" Lid)
				(by taut s o r u e)))
		(theorem F yg_number_isset ((t set) (N class)) #"pNat N → is_set (yg_number t N)"
			(proof
				(a1 #"a ∈ seq_univ" (mpbir set_mem seq_univAt))
				(r #"∀ i ∀ a (word_below N i ∧ a = pair t i → a ∈ seq_univ)" (!! ax_gen i (!! ax_gen a (La1i a1))))
				(s #"pNat N → seq_of (yg_number t N) N seq_univ" (Lmpd (La1i r) (!! yg_number_seq i a)))
				(Lsyl (!! seq_materialize v) s)))
	))
