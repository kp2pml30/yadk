(define-library (model yair raw readbytes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw special) F) model/yair/raw/special:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/readbytes"))
		(import-unit F model/yair/raw/special:F)
		# A store of the location touches every octet that the read touches
		(def F local yq_affects ((G A class) (dummy w set)) class #"{w | w ∈ ex_W G ∧ ym_touches G A w}")
		(theorem F yq_affects_at ((G A class) (w set)) #"w ∈ yq_affects G A ↔ w ∈ ex_W G ∧ ym_touches G A w"
			(proof
				(c #"v = w → (v ∈ ex_W G ∧ ym_touches G A v ↔ w ∈ ex_W G ∧ ym_touches G A w)" (by subst))
				(!! in_abs v c)))
		(theorem F yq_clear_loc ((G F I class) (r a set))
			#"ym_touches G a r → yq_clear G F I (yq_affects G a) r → yq_clear G F I (yq_stores G (ex_loc G r)) r"
			(proof
				(s #"v ∈ yq_stores G (ex_loc G r) ↔ v ∈ ex_W G ∧ ex_loc G v = ex_loc G r" yq_stores_at)
				(t #"ex_loc G v = ex_loc G r → (ym_touches G a v ↔ ym_touches G a r)" yq_touch_loc)
				(w #"v ∈ yq_affects G a ↔ v ∈ ex_W G ∧ ym_touches G a v" yq_affects_at)
				(k #"ym_touches G a r → yq_future F I v ∧ v ∈ yq_stores G (ex_loc G r) ∧ related (ex_po G) v r → yq_future F I v ∧ v ∈ yq_affects G a ∧ related (ex_po G) v r" (by taut s t w))
				(con3d (!! eximd v k))))
		(theorem F yq_clear_affects ((G M W N F class) (i w r a set) (bound v set))
			#"yq_graph G M W N F → bytes_at F i w → yq_clear G F (ms i) (yq_affects G a) r → ¬ ∃ v ((v ∈ ex_W G ∧ ym_touches G a v) ∧ (related (ex_po G) w v ∧ related (ex_po G) v r))"
			(proof
				(c #"yq_graph G M W N F → bytes_at F i w → (yq_clear G F (ms i) (yq_affects G a) r ↔ ¬ ∃ v (v ∈ yq_affects G a ∧ (related (ex_po G) w v ∧ related (ex_po G) v r)))" (!! yq_clear_po v))
				(t #"v ∈ yq_affects G a ↔ v ∈ ex_W G ∧ ym_touches G a v" yq_affects_at)
				(k #"T. → (v ∈ ex_W G ∧ ym_touches G a v) ∧ (related (ex_po G) w v ∧ related (ex_po G) v r) → v ∈ yq_affects G a ∧ (related (ex_po G) w v ∧ related (ex_po G) v r)" (by taut t))
				(n #"¬ ∃ v (v ∈ yq_affects G a ∧ (related (ex_po G) w v ∧ related (ex_po G) v r)) → ¬ ∃ v ((v ∈ ex_W G ∧ ym_touches G a v) ∧ (related (ex_po G) w v ∧ related (ex_po G) v r))" (ax_mp tru (con3d (!! eximd v k))))
				(by taut c n)))
		(theorem F yq_future_own ((G M W N F I class) (x set)) #"yq_graph G M W N F → yq_future F I x → x ∈ ex_R G ∨ x ∈ ex_W G → raw_own G x"
			(proof
				(e #"yq_graph G M W N F → yq_future F I x → x ∈ ex_E G ∧ ¬ x ∈ ex_init G" yq_future_event)
				(h #"x ∈ ex_access G ↔ x ∈ ex_R G ∨ x ∈ ex_W G" in_ex_access)
				(by taut e h (raw_own G x))))
		# The last store touching the octet supplies the entire value of the read
		(theorem F yq_affects_source ((G M W N F class) (i w a r set))
			#"yq_graph G M W N F → bytes_at F i w → w ∈ yq_affects G a → yq_regular (ex_loc G w) → yq_future F (ms i) r ∧ r ∈ ex_R G ∧ yq_regular (ex_loc G r) ∧ ym_touches G a r ∧ yq_clear G F (ms i) (yq_affects G a) r → ex_loc G w = ex_loc G r ∧ ex_val G w = ex_val G r"
			(proof
				(s #"yq_graph G M W N F → single_consistent G ∧ imm_wf G" yq_graph_single)
				(g #"yq_graph G M W N F → ¬ raw_reuse G ym_shared ∧ ¬ ym_loose G M" yq_graph_safe)
				(f #"yq_graph G M W N F → bytes_at F i w → yq_future F i w" yq_future_here)
				(t #"w ∈ yq_affects G a ↔ w ∈ ex_W G ∧ ym_touches G a w" yq_affects_at)
				(l #"yq_graph G M W N F → yq_future F i w → w ∈ ex_R G ∨ w ∈ ex_W G → raw_own G w" yq_future_own)
				(h #"yq_graph G M W N F → yq_future F (ms i) r → r ∈ ex_R G ∨ r ∈ ex_W G → raw_own G r" yq_future_own)
				(p #"yq_graph G M W N F → bytes_at F i w → (yq_future F (ms i) r ↔ related (ex_po G) w r)" yq_future_po)
				(c #"yq_graph G M W N F → bytes_at F i w → yq_clear G F (ms i) (yq_affects G a) r → ¬ ∃ v ((v ∈ ex_W G ∧ ym_touches G a v) ∧ (related (ex_po G) w v ∧ related (ex_po G) v r))" (!! yq_clear_affects v))
				(rf #"single_consistent G ∧ imm_wf G → ¬ raw_reuse G ym_shared → ((raw_own G w ∧ w ∈ ex_W G) ∧ (raw_own G r ∧ r ∈ ex_R G)) ∧ related (ex_po G) w r → (yq_regular (ex_loc G w) ∧ yq_regular (ex_loc G r)) ∧ (ym_touches G a w ∧ ym_touches G a r) → ¬ ∃ v ((v ∈ ex_W G ∧ ym_touches G a v) ∧ (related (ex_po G) w v ∧ related (ex_po G) v r)) → related (ex_rf G) w r" (!! yq_touch_rf v))
				(q #"yq_graph G M W N F → ex_wf G ∧ ex_complete G" yq_graph_wf)
				(e #"ex_wf G → related (ex_rf G) w r → (w ∈ ex_W G ∧ r ∈ ex_R G) ∧ (ex_loc G w = ex_loc G r ∧ ex_val G w = ex_val G r)" ex_rf_at)
				(by taut s g f t l h p c rf q e)))
		# The value of an event agrees with the memory at one address
		(def F local yq_byte ((G U class) (r a set) (dummy x p k j b set)) wff
			#"∀ x (ex_val G r = x ∧ ex_loc G r = ym_octet a → bytes_at U a x) ∧ ∀ x ∀ p ∀ k ∀ j ∀ b (ex_val G r = x ∧ ex_loc G r = ym_word p k ∧ word_below k j ∧ pAdd p j = a ∧ bytes_at U a b → word_octet x j b)")
		(theorem F yq_byte_intro ((G U class) (r a set) (bound x p k j b set) (H wff)
				(o #"H → ex_val G r = x ∧ ex_loc G r = ym_octet a → bytes_at U a x")
				(w #"H → ex_val G r = x ∧ ex_loc G r = ym_word p k ∧ word_below k j ∧ pAdd p j = a ∧ bytes_at U a b → word_octet x j b")) #"H → yq_byte G U r a"
			'(iand (!! iald x o) (!! iald x (!! iald p (!! iald k (!! iald j (!! iald b w)))))))
		(theorem F yq_byte_octets ((G U class) (r a set) (bound v set)) #"yq_byte G U r a → ∀ v (ex_val G r = v ∧ ex_loc G r = ym_octet a → bytes_at U a v)"
			(with-dummies (p k j b) 'anl))
		(theorem F yq_byte_octet ((G U class) (r a x set)) #"yq_byte G U r a → ex_val G r = x ∧ ex_loc G r = ym_octet a → bytes_at U a x"
			(proof
				(h #"yq_byte G U r a → ∀ v (ex_val G r = v ∧ ex_loc G r = ym_octet a → bytes_at U a v)" (!! yq_byte_octets v))
				(by inst h x)))
		(theorem F yq_byte_word ((G U class) (r a x p k j b set))
			#"yq_byte G U r a → ex_val G r = x ∧ ex_loc G r = ym_word p k ∧ word_below k j ∧ pAdd p j = a ∧ bytes_at U a b → word_octet x j b"
			(proof
				(h #"yq_byte G U r a → ∀ v ∀ q ∀ n ∀ i ∀ c (ex_val G r = v ∧ ex_loc G r = ym_word q n ∧ word_below n i ∧ pAdd q i = a ∧ bytes_at U a c → word_octet v i c)" anr)
				(by inst h x p k j b)))
		(theorem F yq_byte_source ((G U class) (w r a set)) #"ex_loc G w = ex_loc G r ∧ ex_val G w = ex_val G r → yq_byte G U w a → yq_byte G U r a"
			(proof
				(v #"ex_val G w = ex_val G r → ex_val G r = x → ex_val G w = x" Teqtr)
				(l #"ex_loc G w = ex_loc G r → ex_loc G r = ym_octet a → ex_loc G w = ym_octet a" Teqtr)
				(m #"ex_loc G w = ex_loc G r → ex_loc G r = ym_word p k → ex_loc G w = ym_word p k" Teqtr)
				(t #"yq_byte G U w a → ex_val G w = x ∧ ex_loc G w = ym_octet a → bytes_at U a x" yq_byte_octet)
				(u #"yq_byte G U w a → ex_val G w = x ∧ ex_loc G w = ym_word p k ∧ word_below k j ∧ pAdd p j = a ∧ bytes_at U a b → word_octet x j b" yq_byte_word)
				(o #"(ex_loc G w = ex_loc G r ∧ ex_val G w = ex_val G r) ∧ yq_byte G U w a → ex_val G r = x ∧ ex_loc G r = ym_octet a → bytes_at U a x" (by taut t l v))
				(d #"(ex_loc G w = ex_loc G r ∧ ex_val G w = ex_val G r) ∧ yq_byte G U w a → ex_val G r = x ∧ ex_loc G r = ym_word p k ∧ word_below k j ∧ pAdd p j = a ∧ bytes_at U a b → word_octet x j b" (by taut u m v))
				(exp (!! yq_byte_intro x p k j b o d))))
		(theorem F yq_byte_copy ((bound b set) (H wff) (G U V class) (r a set) (h #"H → (bytes_at U a b ↔ bytes_at V a b)"))
			#"H → yq_byte G U r a → yq_byte G V r a"
			(proof
				(c #"H → ∀ b (bytes_at U a b ↔ bytes_at V a b)" (!! iald b h))
				(e #"H → (bytes_at U a x ↔ bytes_at V a x)" (by inst c x))
				(t #"yq_byte G U r a → ex_val G r = x ∧ ex_loc G r = ym_octet a → bytes_at U a x" yq_byte_octet)
				(u #"yq_byte G U r a → ex_val G r = x ∧ ex_loc G r = ym_word p k ∧ word_below k j ∧ pAdd p j = a ∧ bytes_at U a b → word_octet x j b" yq_byte_word)
				(o #"H ∧ yq_byte G U r a → ex_val G r = x ∧ ex_loc G r = ym_octet a → bytes_at V a x" (by taut t e))
				(w #"H ∧ yq_byte G U r a → ex_val G r = x ∧ ex_loc G r = ym_word p k ∧ word_below k j ∧ pAdd p j = a ∧ bytes_at V a b → word_octet x j b" (by taut u h))
				(exp (!! yq_byte_intro x p k j b o w))))
		(theorem F yq_byte_init ((G M class) (w a set)) #"ym_init G M → w ∈ ex_init G → value_defined M a → yq_byte G M w a"
			(proof
				(t #"ym_init G M → w ∈ ex_init G → ex_loc G w = ym_octet a → value_defined M a → ex_val G w = x → bytes_at M a x" yq_init_octet)
				(u #"ym_init G M → w ∈ ex_init G → ex_loc G w = ym_word p k → ex_val G w = x → word_below k j ∧ pAdd p j = a ∧ bytes_at M a b → word_octet x j b" yq_init_word)
				(o #"ym_init G M ∧ w ∈ ex_init G ∧ value_defined M a → ex_val G w = x ∧ ex_loc G w = ym_octet a → bytes_at M a x" (by taut t))
				(d #"ym_init G M ∧ w ∈ ex_init G ∧ value_defined M a → ex_val G w = x ∧ ex_loc G w = ym_word p k ∧ word_below k j ∧ pAdd p j = a ∧ bytes_at M a b → word_octet x j b" (by taut u))
				(exp (exp (!! yq_byte_intro x p k j b o d)))))
	))
