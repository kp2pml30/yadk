(define-library (model yair raw probefilled)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw probeoctets) F) model/yair/raw/probeoctets:)
		(prefix (only (model yair raw shapelist) F) model/yair/raw/shapelist:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/probefilled"))
		(import-unit F model/yair/raw/probeoctets:F)
		(import-unit F model/yair/raw/shapelist:F)
		(theorem F yc_filled_value ((T P K Z A C U class) (i set) (bound b set))
			#"bytes_seq Z K ∧ U = ym_filled T P K Z A C → word_below K i → ∃ b (bytes_at Z i b ∧ value U i = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) empty_class A C)"
			(proof
				(t #"bytes_seq Z K → word_below K i → ∃ v bytes_at (ym_filled T P K Z A C) i v" (Lsyl (!! seq_total v) ym_filled_seq))
				(a #"bytes_at (ym_filled T P K Z A C) i v ↔ word_below K i ∧ ∃ b (bytes_at Z i b ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) empty_class A C)" (!! ym_filled_at b))
				(val #"bytes_seq Z K → bytes_at (ym_filled T P K Z A C) i v → value (ym_filled T P K Z A C) i = v" (Lsyl yc_value_at ym_filled_seq))
				(e #"U = ym_filled T P K Z A C → (value U i = v ↔ value (ym_filled T P K Z A C) i = v)" (by congr))
				(f #"value U i = v → ∃ b (bytes_at Z i b ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) empty_class A C) → ∃ b (bytes_at Z i b ∧ value U i = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) empty_class A C)" (!! eximd b (anim2d Teqtr)))
				(h #"bytes_seq Z K ∧ U = ym_filled T P K Z A C → bytes_at (ym_filled T P K Z A C) i v → ∃ b (bytes_at Z i b ∧ value U i = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) empty_class A C)" (by taut a val e f))
				(syld (anwl t) (!! opsElim v h))))
		# A fill has only stores, even at a base that is not a number
		(theorem F yc_tail_fill ((P K Z A C U class)) #"ym_fill P K Z A C U → yc_tail U K mz"
			(proof
				(v #"bytes_seq Z K ∧ U = ym_filled kind_write P K Z A C → word_below K i → ∃ b (bytes_at Z i b ∧ value U i = ym_action (ym_label kind_write (ym_octet (pAdd P i)) ord_na b) empty_class A C)" (!! yc_filled_value b))
				(n #"¬ yc_kind (ym_action (ym_label kind_write (ym_octet (pAdd P i)) ord_na b) empty_class A C) = kind_read" yc_plain_not_read)
				(c #"value U i = ym_action (ym_label kind_write (ym_octet (pAdd P i)) ord_na b) empty_class A C → (yc_kind (value U i) = kind_read ↔ yc_kind (ym_action (ym_label kind_write (ym_octet (pAdd P i)) ord_na b) empty_class A C) = kind_read)" (by congr))
				(h #"bytes_at Z i b ∧ value U i = ym_action (ym_label kind_write (ym_octet (pAdd P i)) ord_na b) empty_class A C → ¬ yc_kind (value U i) = kind_read" (by taut n c))
				(r #"bytes_seq Z K ∧ U = ym_filled kind_write P K Z A C → yc_tail U K mz" (!! yc_tail_intro i (syl5 anl (syl6 (!! eex b h) v))))
				r))
		(theorem F yc_probe_fill ((M W N K Z A C U class) (p set))
			#"ym_fill p K Z A C U → yc_block M W N U K U K mz"
			(proof
				(s #"ym_fill p K Z A C U → seq_of U K seq_univ" (Lsyl yc_shape_seq yc_shape_fill))
				(t #"ym_fill p K Z A C U → yc_tail U K mz" yc_tail_fill)
				(b #"seq_of U K seq_univ → seq_of U K seq_univ → yc_tail U K mz → yc_tail U K mz → yc_block M W N U K U K mz" yc_block_none)
				(by taut s t b)))
	))
