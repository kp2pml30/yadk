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
	))
