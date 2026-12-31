(define-library (model yair raw shapetwo)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw shapeone) F) model/yair/raw/shapeone:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/shapetwo"))
		(import-unit F model/yair/raw/shapeone:F)
		(theorem F yc_two_first ((a b set)) #"value (ym_two a b) mz = a"
			(proof
				(t #"bytes_at (ym_two a b) z a ↔ (z = mz ∧ a = a) ∨ (z = u1 ∧ a = b)" ym_two_at)
				(h #"z = mz → bytes_at (ym_two a b) z a" (Lsyl (bi2i t) (orld (iand Lid (La1i mEqId)))))
				(v #"bytes_at (ym_two a b) z a → value (ym_two a b) z = a" (ax_mp (ym_two_seq set_is_set set_is_set) yc_value_at))
				(c #"z = mz → (value (ym_two a b) z = a ↔ value (ym_two a b) mz = a)" (by congr))
				(ax_mp ym_no_set (!! eex z (mpbid c (Lsyl v h))))))
		(theorem F yc_two_adj ((a b set)) #"yc_rex a ∧ yc_loc a = yc_loc b → yc_adj (ym_two a b) u1 b"
			(proof
				(c #"value (ym_two a b) mz = a → (yc_rex (value (ym_two a b) mz) ∧ yc_loc (value (ym_two a b) mz) = yc_loc b ↔ yc_rex a ∧ yc_loc a = yc_loc b)" (by congr))
				(m #"ms mz = u1" (by lia))
				(Lsyl (ax_mp m (ax_mp pZeroNat yc_adj_of)) (bi2i (ax_mp yc_two_first c)))))
		(theorem F yc_two_shape ((a b set))
			#"yc_valid a ∧ yc_valid b → yc_rex a ∧ yc_wex b ∧ yc_loc a = yc_loc b → yc_shape (ym_two a b) u2"
			(proof
				(s #"yc_valid a ∧ yc_valid b ∧ (yc_rex a ∧ yc_wex b ∧ yc_loc a = yc_loc b) → seq_of (ym_two a b) u2 seq_univ" (La1i (ym_two_seq set_is_set set_is_set)))
				(t #"bytes_at (ym_two a b) i x ↔ (i = mz ∧ x = a) ∨ (i = u1 ∧ x = b)" ym_two_at)
				(n #"yc_rex a → yc_adj (ym_two a b) i a" (Lsyl yc_adj_plain yc_rex_not_wex))
				(v #"yc_rex a ∧ yc_loc a = yc_loc b → yc_adj (ym_two a b) u1 b" yc_two_adj)
				(l #"x = a → (yc_valid x ∧ yc_adj (ym_two a b) i x ↔ yc_valid a ∧ yc_adj (ym_two a b) i a)" (by congr))
				(r #"i = u1 ∧ x = b → (yc_valid x ∧ yc_adj (ym_two a b) i x ↔ yc_valid b ∧ yc_adj (ym_two a b) u1 b)" (by congr))
				(h #"yc_valid a ∧ yc_valid b ∧ (yc_rex a ∧ yc_wex b ∧ yc_loc a = yc_loc b) → bytes_at (ym_two a b) i x → yc_valid x ∧ yc_adj (ym_two a b) i x" (by taut t n v l r))
				(exp (!! yc_shape_of i x s h))))
		(theorem F yc_shape_two ((A B class))
			#"is_set A ∧ is_set B → yc_valid A ∧ yc_valid B → yc_rex A ∧ yc_wex B ∧ yc_loc A = yc_loc B → yc_shape (ym_two A B) u2"
			(proof
				(h #"yc_valid a ∧ yc_valid b → yc_rex a ∧ yc_wex b ∧ yc_loc a = yc_loc b → yc_shape (ym_two a b) u2" yc_two_shape)
				(c #"a = A ∧ b = B → ((yc_valid a ∧ yc_valid b → yc_rex a ∧ yc_wex b ∧ yc_loc a = yc_loc b → yc_shape (ym_two a b) u2) ↔ (yc_valid A ∧ yc_valid B → yc_rex A ∧ yc_wex B ∧ yc_loc A = yc_loc B → yc_shape (ym_two A B) u2))" (by congr))
				(imp (!! eex a (!! opsElim b (exp (mpbid c (La1i h))))))))
	))
