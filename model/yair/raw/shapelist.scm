(define-library (model yair raw shapelist)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw shapeacts) F) model/yair/raw/shapeacts:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/shapelist"))
		(import-unit F model/yair/raw/shapeacts:F)
		(theorem F yc_na_order () #"yc_access_order ord_na"
			'(ax_mp (ax_mp (ax_mp (ax_mp mEqId orl) orl) orl) yc_access_order_of))
		(theorem F yc_filled_at ((T K Z A C class) (p i a set) (ht #"is_set T") (hk #"yc_access_kind T"))
			#"bytes_seq Z K → bytes_at (ym_filled T p K Z A C) i a → yc_valid a ∧ yc_adj (ym_filled T p K Z A C) i a"
			(proof
				(s #"bytes_seq Z K ↔ seq_of Z K seq_octets" seq_bytes)
				(d #"seq_of Z K seq_octets → bytes_at Z i b → word_below K i ∧ b ∈_class seq_octets" seq_bound)
				(n #"b ∈_class seq_octets ↔ word_below word_mod8 b" seq_octetsAt)
				(o #"yc_access_order ord_na" yc_na_order)
				(v #"yc_access_order ord_na ∧ word_below K i → word_below word_mod8 b ∧ a = ym_action (ym_label T (ym_octet (pAdd p i)) ord_na b) empty_class A C → yc_valid a ∧ yc_adj (ym_filled T p K Z A C) i a" (yc_plain_octet ht ym_no_set hk))
				(h #"bytes_seq Z K → bytes_at Z i b ∧ a = ym_action (ym_label T (ym_octet (pAdd p i)) ord_na b) empty_class A C → yc_valid a ∧ yc_adj (ym_filled T p K Z A C) i a" (by taut s d n o v))
				(g #"bytes_seq Z K → ∃ b (bytes_at Z i b ∧ a = ym_action (ym_label T (ym_octet (pAdd p i)) ord_na b) empty_class A C) → yc_valid a ∧ yc_adj (ym_filled T p K Z A C) i a" (!! opsElim b h))
				(j #"bytes_at (ym_filled T p K Z A C) i a ↔ word_below K i ∧ ∃ b (bytes_at Z i b ∧ a = ym_action (ym_label T (ym_octet (pAdd p i)) ord_na b) empty_class A C)" (!! ym_filled_at b))
				(by taut g j)))
		(theorem F yc_shape_filled ((T K Z A C W class) (p set) (ht #"is_set T") (hk #"yc_access_kind T"))
			#"bytes_seq Z K ∧ W = ym_filled T p K Z A C → yc_shape W K"
			(proof
				(s #"bytes_seq Z K → yc_shape (ym_filled T p K Z A C) K" (!! yc_shape_of i a ym_filled_seq (yc_filled_at ht hk)))
				(c #"W = ym_filled T p K Z A C → (yc_shape W K ↔ yc_shape (ym_filled T p K Z A C) K)" (by congr))
				(by taut s c)))
		(theorem F yc_shape_fill ((K Z A C W class) (p set)) #"ym_fill p K Z A C W → yc_shape W K"
			(proof
				(h #"bytes_seq Z K ∧ W = ym_filled kind_write p K Z A C → yc_shape W K" (yc_shape_filled ym_write_set (ax_mp mEqId orr)))
				h))
		(theorem F yc_shape_take ((K Z A C W class) (p set)) #"ym_take p K Z A C W → yc_shape W K"
			(proof
				(h #"bytes_seq Z K ∧ W = ym_filled kind_read p K Z A C → yc_shape W K" (yc_shape_filled ym_read_set (ax_mp mEqId orl)))
				h))
	))
