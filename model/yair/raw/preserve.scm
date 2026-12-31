(define-library (model yair raw preserve)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw readbytes) F) model/yair/raw/readbytes:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/preserve"))
		(import-unit F model/yair/raw/readbytes:F)
		# A read not behind another touching write still sees the old octet where this event leaves it alone
		(theorem F yq_reads_keeps ((G M W N F U class) (i v r a set))
			#"yq_graph G M W N F → bytes_at F i v → yq_reads G F i U → ¬ v ∈ yq_affects G a → yq_future F (ms i) r ∧ r ∈ ex_R G ∧ yq_regular (ex_loc G r) ∧ ym_touches G a r ∧ value_defined U a ∧ yq_clear G F (ms i) (yq_affects G a) r → yq_byte G U r a"
			(proof
				(f #"yq_graph G M W N F → bytes_at F i v → (yq_future F i r ↔ r = v ∨ yq_future F (ms i) r)" yq_future_step)
				(c #"yq_graph G M W N F → bytes_at F i v → ¬ v ∈ yq_affects G a → yq_clear G F (ms i) (yq_affects G a) r → yq_clear G F i (yq_affects G a) r" yq_clear_step)
				(h #"yq_reads G F i U → yq_future F i r ∧ r ∈ ex_R G ∧ yq_regular (ex_loc G r) ∧ ym_touches G a r ∧ value_defined U a ∧ yq_clear G F i (yq_affects G a) r → yq_byte G U r a" yq_reads_at)
				(by taut f c h)))
		(theorem F yq_reads_same ((G M W N F U class) (i v set) (bound a set) (H wff) (n #"H → ¬ v ∈ yq_affects G a"))
			#"yq_graph G M W N F → bytes_at F i v → yq_reads G F i U → H → yq_reads G F (ms i) U"
			(proof
				(k #"yq_graph G M W N F → bytes_at F i v → yq_reads G F i U → ¬ v ∈ yq_affects G a → yq_future F (ms i) r ∧ r ∈ ex_R G ∧ yq_regular (ex_loc G r) ∧ ym_touches G a r ∧ value_defined U a ∧ yq_clear G F (ms i) (yq_affects G a) r → yq_byte G U r a" yq_reads_keeps)
				(t #"yq_graph G M W N F ∧ bytes_at F i v ∧ yq_reads G F i U ∧ H → yq_future F (ms i) r ∧ r ∈ ex_R G ∧ yq_regular (ex_loc G r) ∧ ym_touches G a r ∧ value_defined U a ∧ yq_clear G F (ms i) (yq_affects G a) r → yq_byte G U r a" (by taut n k))
				(exp (exp (exp (!! iald r (!! iald a t)))))))
		(theorem F yq_reads_step ((G M W N F U class) (i v set))
			#"yq_graph G M W N F → bytes_at F i v → yq_reads G F i U → ¬ v ∈ ex_W G → yq_reads G F (ms i) U"
			(proof
				(d #"v ∈ yq_affects G a ↔ v ∈ ex_W G ∧ ym_touches G a v" yq_affects_at)
				(n #"¬ v ∈ ex_W G → ¬ v ∈ yq_affects G a" (by taut d))
				(!! yq_reads_same a n)))
		(theorem F yq_reads_io ((G M W N F U class) (i v set))
			#"yq_graph G M W N F → bytes_at F i v → yq_reads G F i U → ex_loc G v = ym_io → yq_reads G F (ms i) U"
			(proof
				(d #"v ∈ yq_affects G a ↔ v ∈ ex_W G ∧ ym_touches G a v" yq_affects_at)
				(t #"ex_loc G v = ym_io → ¬ ym_touches G a v" yq_touch_io)
				(n #"ex_loc G v = ym_io → ¬ v ∈ yq_affects G a" (by taut d t))
				(!! yq_reads_same a n)))
		# Every octet in the new mapping with a read before its next write is already mapped
		(def F local yq_covered ((G F I U Z class) (dummy r a set)) wff
			#"∀ r ∀ a (yq_future F I r ∧ r ∈ ex_R G ∧ ym_touches G a r ∧ a ∈ Z ∧ yq_clear G F I (yq_affects G a) r → value_defined U a)")
		(theorem F yq_covered_at ((G F I U Z class) (r a set))
			#"yq_covered G F I U Z → yq_future F I r ∧ r ∈ ex_R G ∧ ym_touches G a r ∧ a ∈ Z ∧ yq_clear G F I (yq_affects G a) r → value_defined U a"
			(proof
				(h #"yq_covered G F I U Z → ∀ x ∀ j (yq_future F I x ∧ x ∈ ex_R G ∧ ym_touches G j x ∧ j ∈ Z ∧ yq_clear G F I (yq_affects G j) x → value_defined U j)" Lid)
				(by inst h r a)))
		(theorem F yq_reads_covered ((G F I U Z class))
			#"yq_reads G F I U → yq_functional U → yq_covered G F I U Z → yq_reads G F I (yq_remap U Z)"
			(proof
				(c #"yq_covered G F I U Z → yq_future F I r ∧ r ∈ ex_R G ∧ ym_touches G a r ∧ a ∈ Z ∧ yq_clear G F I (yq_affects G a) r → value_defined U a" yq_covered_at)
				(d #"yq_functional U → (value_defined (yq_remap U Z) a ↔ a ∈ Z)" yq_remap_defined)
				(h #"yq_reads G F I U → yq_future F I r ∧ r ∈ ex_R G ∧ yq_regular (ex_loc G r) ∧ ym_touches G a r ∧ value_defined U a ∧ yq_clear G F I (yq_affects G a) r → yq_byte G U r a" yq_reads_at)
				(e #"a ∈ Z ∧ value_defined U a → yq_byte G U r a → yq_byte G (yq_remap U Z) r a" (!! yq_byte_copy b (bicomd yq_remap_keeps)))
				(k #"yq_reads G F I U ∧ yq_functional U ∧ yq_covered G F I U Z → yq_future F I r ∧ r ∈ ex_R G ∧ yq_regular (ex_loc G r) ∧ ym_touches G a r ∧ value_defined (yq_remap U Z) a ∧ yq_clear G F I (yq_affects G a) r → yq_byte G (yq_remap U Z) r a" (by taut c d h e))
				(exp (exp (!! iald r (!! iald a k))))))
		(theorem F yq_reads_remap ((G M W N F U class) (i v z set))
			#"yq_graph G M W N F → bytes_at F i v → yq_reads G F i U → ex_loc G v = ym_space → yq_functional U → yq_covered G F (ms i) U z → yq_reads G F (ms i) (yq_remap U z)"
			(proof
				(d #"v ∈ yq_affects G a ↔ v ∈ ex_W G ∧ ym_touches G a v" yq_affects_at)
				(t #"ex_loc G v = ym_space → ¬ ym_touches G a v" yq_touch_space)
				(n #"ex_loc G v = ym_space → ¬ v ∈ yq_affects G a" (by taut d t))
				(s #"yq_graph G M W N F → bytes_at F i v → yq_reads G F i U → ex_loc G v = ym_space → yq_reads G F (ms i) U" (!! yq_reads_same a n))
				(c #"yq_reads G F (ms i) U → yq_functional U → yq_covered G F (ms i) U z → yq_reads G F (ms i) (yq_remap U z)" yq_reads_covered)
				(by taut s c)))
		# Where the store touches the read, it is its source; elsewhere the lookup stays the same
		(theorem F yq_reads_store ((G M W N F U V class) (i v set) (bound a b set) (H wff)
				(s #"H → yq_regular (ex_loc G v)") (w #"H → yq_byte G V v a")
				(o #"H ∧ ¬ ym_touches G a v → (bytes_at V a b ↔ bytes_at U a b)"))
			#"yq_graph G M W N F → bytes_at F i v → yq_reads G F i U → v ∈ ex_W G → H → yq_reads G F (ms i) V"
			(proof
				(d #"v ∈ yq_affects G a ↔ v ∈ ex_W G ∧ ym_touches G a v" yq_affects_at)
				(f #"yq_graph G M W N F → bytes_at F i v → v ∈ yq_affects G a → yq_regular (ex_loc G v) → yq_future F (ms i) r ∧ r ∈ ex_R G ∧ yq_regular (ex_loc G r) ∧ ym_touches G a r ∧ yq_clear G F (ms i) (yq_affects G a) r → ex_loc G v = ex_loc G r ∧ ex_val G v = ex_val G r" yq_affects_source)
				(l #"ex_loc G v = ex_loc G r ∧ ex_val G v = ex_val G r → yq_byte G V v a → yq_byte G V r a" yq_byte_source)
				(t #"yq_graph G M W N F → bytes_at F i v → yq_reads G F i U → ¬ v ∈ yq_affects G a → yq_future F (ms i) r ∧ r ∈ ex_R G ∧ yq_regular (ex_loc G r) ∧ ym_touches G a r ∧ value_defined U a ∧ yq_clear G F (ms i) (yq_affects G a) r → yq_byte G U r a" yq_reads_keeps)
				(e #"H ∧ ¬ ym_touches G a v → (value_defined V a ↔ value_defined U a)" (!! yq_defined_copy b o))
				(c #"H ∧ ¬ ym_touches G a v → yq_byte G U r a → yq_byte G V r a" (!! yq_byte_copy b (bicomd o)))
				(k #"yq_graph G M W N F ∧ bytes_at F i v ∧ yq_reads G F i U ∧ v ∈ ex_W G ∧ H → yq_future F (ms i) r ∧ r ∈ ex_R G ∧ yq_regular (ex_loc G r) ∧ ym_touches G a r ∧ value_defined V a ∧ yq_clear G F (ms i) (yq_affects G a) r → yq_byte G V r a" (by taut d f s l w t e c))
				(exp (exp (exp (exp (!! iald r (!! iald a k))))))))
		(theorem F yq_byte_store_octet ((G U class) (v p x a set))
			#"ex_loc G v = ym_octet p ∧ ex_val G v = x → yq_byte G (seq_write U p (bytes_one x) u1) v a"
			(proof
				(t #"ex_loc G v = ym_octet a → ex_loc G v = ym_octet p → ym_octet a = ym_octet p" Teqtr3)
				(i #"ym_octet a = ym_octet p → a = p" yq_octet_inj)
				(e #"ex_val G v = y → ex_val G v = x → y = x" Teqtr3)
				(d #"a = p → (bytes_at (seq_write U p (bytes_one x) u1) a y ↔ y = x)" yq_octet_in)
				(o #"ex_loc G v = ym_octet p ∧ ex_val G v = x → ex_val G v = y ∧ ex_loc G v = ym_octet a → bytes_at (seq_write U p (bytes_one x) u1) a y" (by taut t i e d))
				(l #"ex_loc G v = ym_octet p → ex_loc G v = ym_word q n → ym_octet p = ym_word q n" Teqtr3)
				(m #"¬ ym_octet p = ym_word q n" yq_octet_no_word)
				(w #"ex_loc G v = ym_octet p ∧ ex_val G v = x → ex_val G v = y ∧ ex_loc G v = ym_word q n ∧ word_below n j ∧ pAdd q j = a ∧ bytes_at (seq_write U p (bytes_one x) u1) a b → word_octet y j b" (by taut l m))
				(!! yq_byte_intro y q n j b o w)))
		(theorem F yq_reads_store_octet ((G M W N F U class) (i v p x set))
			#"yq_graph G M W N F → bytes_at F i v → yq_reads G F i U → v ∈ ex_W G → ex_loc G v = ym_octet p → ex_val G v = x → yq_reads G F (ms i) (seq_write U p (bytes_one x) u1)"
			(proof
				(s #"ex_loc G v = ym_octet p ∧ ex_val G v = x → yq_regular (ex_loc G v)" (Lsyl yq_regular_octet anl))
				(t #"ex_loc G v = ym_octet p → (ym_touches G a v ↔ a = p)" yq_touch_octet)
				(d #"¬ a = p → (bytes_at (seq_write U p (bytes_one x) u1) a b ↔ bytes_at U a b)" yq_octet_out)
				(o #"(ex_loc G v = ym_octet p ∧ ex_val G v = x) ∧ ¬ ym_touches G a v → (bytes_at (seq_write U p (bytes_one x) u1) a b ↔ bytes_at U a b)" (by taut t d))
				(h #"yq_graph G M W N F → bytes_at F i v → yq_reads G F i U → v ∈ ex_W G → ex_loc G v = ym_octet p ∧ ex_val G v = x → yq_reads G F (ms i) (seq_write U p (bytes_one x) u1)" (!! yq_reads_store a b s yq_byte_store_octet o))
				(by taut h)))
		(theorem F yq_byte_store_word ((G U class) (v p k x a set))
			#"ex_loc G v = ym_word p k ∧ ex_val G v = x ∧ (pNat p ∧ pNat k ∧ pNat x) → yq_byte G (seq_write U p (mem_raw_le k x) k) v a"
			(proof
				(l #"ex_loc G v = ym_octet a → ex_loc G v = ym_word p k → ym_octet a = ym_word p k" Teqtr3)
				(m #"¬ ym_octet a = ym_word p k" yq_octet_no_word)
				(o #"ex_loc G v = ym_word p k ∧ ex_val G v = x ∧ (pNat p ∧ pNat k ∧ pNat x) → ex_val G v = y ∧ ex_loc G v = ym_octet a → bytes_at (seq_write U p (mem_raw_le k x) k) a y" (by taut l m))
				(t #"ex_loc G v = ym_word q n → ex_loc G v = ym_word p k → ym_word q n = ym_word p k" Teqtr3)
				(i #"ym_word q n = ym_word p k → q = p ∧ n = k" yq_word_inj)
				(c #"q = p ∧ n = k → (word_below n j ∧ pAdd q j = a ↔ word_below k j ∧ pAdd p j = a)" (by congr))
				(e #"ex_val G v = y → ex_val G v = x → y = x" Teqtr3)
				(f #"y = x → (word_octet y j b ↔ word_octet x j b)" (by subst))
				(d #"pNat p → word_below k j → pAdd p j = a → (bytes_at (seq_write U p (mem_raw_le k x) k) a b ↔ word_octet x j b)" yq_word_in)
				(w #"ex_loc G v = ym_word p k ∧ ex_val G v = x ∧ (pNat p ∧ pNat k ∧ pNat x) → ex_val G v = y ∧ ex_loc G v = ym_word q n ∧ word_below n j ∧ pAdd q j = a ∧ bytes_at (seq_write U p (mem_raw_le k x) k) a b → word_octet y j b" (by taut t i c e f d))
				(!! yq_byte_intro y q n j b o w)))
		(theorem F yq_reads_store_word ((G M W N F U class) (i v p k x set))
			#"yq_graph G M W N F → bytes_at F i v → yq_reads G F i U → v ∈ ex_W G → ex_loc G v = ym_word p k → ex_val G v = x → pNat p ∧ pNat k ∧ pNat x → yq_reads G F (ms i) (seq_write U p (mem_raw_le k x) k)"
			(proof
				(r #"ex_loc G v = ym_word p k → pNat p ∧ pNat k → yq_regular (ex_loc G v)" yq_regular_word)
				(s #"ex_loc G v = ym_word p k ∧ ex_val G v = x ∧ (pNat p ∧ pNat k ∧ pNat x) → yq_regular (ex_loc G v)" (by taut r))
				(t #"ex_loc G v = ym_word p k → (ym_touches G a v ↔ a ∈ ym_window p k)" yq_touch_word)
				(d #"¬ a ∈ ym_window p k → (bytes_at (seq_write U p (mem_raw_le k x) k) a b ↔ bytes_at U a b)" yq_write_out)
				(o #"(ex_loc G v = ym_word p k ∧ ex_val G v = x ∧ (pNat p ∧ pNat k ∧ pNat x)) ∧ ¬ ym_touches G a v → (bytes_at (seq_write U p (mem_raw_le k x) k) a b ↔ bytes_at U a b)" (by taut t d))
				(h #"yq_graph G M W N F → bytes_at F i v → yq_reads G F i U → v ∈ ex_W G → ex_loc G v = ym_word p k ∧ ex_val G v = x ∧ (pNat p ∧ pNat k ∧ pNat x) → yq_reads G F (ms i) (seq_write U p (mem_raw_le k x) k)" (!! yq_reads_store a b s yq_byte_store_word o))
				(by taut h)))
	))
