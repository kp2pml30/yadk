(define-library (model yair raw shapeupdate)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw shapesys) F) model/yair/raw/shapesys:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/shapeupdate"))
		(import-unit F model/yair/raw/shapesys:F)
		(theorem F yc_update_orders ((O R W class)) #"ym_update_orders O R W → yc_access_order R ∧ yc_access_order W"
			(proof
				(r #"ym_update_orders O R W → ym_load_order R" (by taut (ym_update_orders O R W) (ym_load_order R)))
				(w #"ym_update_orders O R W → ym_store_order W" (by taut (ym_update_orders O R W) (ym_store_order W)))
				(iand (Lsyl yc_load_order r) (Lsyl yc_store_order w))))
		(theorem F yc_shape_success ((P K O D H A C M Q class) (y z r w set))
			#"ym_access P K K ord_rlx ∧ yb_bits (pMul u8 K) y → ym_update_orders O r w ∧ yb_bits (pMul u8 K) z → M = u2 ∧ Q = ym_two (ym_ex kind_read P K r y D A C) (ym_ex kind_write P K w z H A C) → yc_shape Q M"
			(proof
				(o #"ym_update_orders O r w → yc_access_order r ∧ yc_access_order w" yc_update_orders)
				(t #"ym_access P K K ord_rlx → yb_bits (pMul u8 K) y → yc_typed (ym_word P K) y" yc_access_typed)
				(u #"ym_access P K K ord_rlx → yb_bits (pMul u8 K) z → yc_typed (ym_word P K) z" yc_access_typed)
				(v #"(yc_access_order r ∧ yc_typed (ym_word P K) y) ∧ (yc_access_order w ∧ yc_typed (ym_word P K) z) → yc_shape (ym_two (ym_action (ym_label_ex kind_read (ym_word P K) r y) D A C) (ym_action (ym_label_ex kind_write (ym_word P K) w z) H A C)) u2" (yc_shape_ex_pair ym_word_set set_is_set set_is_set set_is_set set_is_set))
				(j #"(yc_access_order r ∧ yc_typed (ym_word P K) y) ∧ (yc_access_order w ∧ yc_typed (ym_word P K) z) → yc_shape (ym_two (ym_ex kind_read P K r y D A C) (ym_ex kind_write P K w z H A C)) u2" v)
				(c #"M = u2 ∧ Q = ym_two (ym_ex kind_read P K r y D A C) (ym_ex kind_write P K w z H A C) → (yc_shape Q M ↔ yc_shape (ym_two (ym_ex kind_read P K r y D A C) (ym_ex kind_write P K w z H A C)) u2)" (by congr))
				(by taut o t u j c)))
		(theorem F yc_shape_failure ((P K D A C M Q class) (y t set))
			#"ym_access P K K ord_rlx ∧ yb_bits (pMul u8 K) y → t = ord_rlx ∨ t = ord_acq → M = u1 ∧ Q = bytes_one (ym_ex kind_read P K t y D A C) → yc_shape Q M"
			(proof
				(o #"t = ord_rlx ∨ t = ord_acq → ym_load_order t" (by taut (ym_load_order t)))
				(l #"ym_load_order t → yc_access_order t" yc_load_order)
				(u #"ym_access P K K ord_rlx → yb_bits (pMul u8 K) y → yc_typed (ym_word P K) y" yc_access_typed)
				(v #"yc_access_order t ∧ yc_typed (ym_word P K) y → yc_shape (bytes_one (ym_action (ym_label_ex kind_read (ym_word P K) t y) D A C)) u1" (yc_shape_ex_one ym_word_set set_is_set set_is_set))
				(j #"yc_access_order t ∧ yc_typed (ym_word P K) y → yc_shape (bytes_one (ym_ex kind_read P K t y D A C)) u1" v)
				(c #"M = u1 ∧ Q = bytes_one (ym_ex kind_read P K t y D A C) → (yc_shape Q M ↔ yc_shape (bytes_one (ym_ex kind_read P K t y D A C)) u1)" (by congr))
				(by taut o l u j c)))
		(theorem F yc_combine_bits ((T N Y B Z class)) #"ym_combine T N Y B Z → yb_bits N Z"
			(with-dummies (i) 'anl))
		(theorem F yc_shape_rmw ((F D C A K B P H M Q class) (y set))
			#"ym_access P K K ord_rlx ∧ yb_bits (pMul u8 K) y → ym_rmw_way F D C A K B P y H M Q → yc_shape Q M"
			(proof
				(b #"ym_combine t (pMul u8 K) y H z → yb_bits (pMul u8 K) z" yc_combine_bits)
				(v #"ym_access P K K ord_rlx ∧ yb_bits (pMul u8 K) y → ym_update_orders o r w ∧ yb_bits (pMul u8 K) z → M = u2 ∧ Q = ym_two (ym_ex kind_read P K r y empty_class (ym_deps D A) C) (ym_ex kind_write P K w z (ym_deps D B) (ym_deps D A) C) → yc_shape Q M" yc_shape_success)
				(h #"ym_access P K K ord_rlx ∧ yb_bits (pMul u8 K) y → (F = ym_rmw t A K B o ∧ ym_update_orders o r w ∧ ym_combine t (pMul u8 K) y H z) ∧ (M = u2 ∧ Q = ym_two (ym_ex kind_read P K r y empty_class (ym_deps D A) C) (ym_ex kind_write P K w z (ym_deps D B) (ym_deps D A) C)) → yc_shape Q M" (by taut b v))
				(!! opsElim t (!! opsElim o (!! opsElim r (!! opsElim w (!! opsElim z h)))))))
		(theorem F yc_shape_cas ((G F D C A K B P H M Q class) (y set))
			#"ym_access P K K ord_rlx ∧ yb_bits (pMul u8 K) y → ym_cas_way G F D C A K B P y H M Q → yc_shape Q M"
			(proof
				(v #"ym_access P K K ord_rlx ∧ yb_bits (pMul u8 K) y → ym_update_orders o r w ∧ yb_bits (pMul u8 K) z → M = u2 ∧ Q = ym_two (ym_ex kind_read P K r y (ym_deps D B) (ym_deps D A) C) (ym_ex kind_write P K w z (ym_deps D c) (ym_deps D A) C) → yc_shape Q M" yc_shape_success)
				(n #"ym_access P K K ord_rlx ∧ yb_bits (pMul u8 K) y → t = ord_rlx ∨ t = ord_acq → M = u1 ∧ Q = bytes_one (ym_ex kind_read P K t y (ym_deps D B) (ym_deps D A) C) → yc_shape Q M" yc_shape_failure)
				(j #"ym_access P K K ord_rlx ∧ yb_bits (pMul u8 K) y ∧ yb_bits (pMul u8 K) z ∧ (t = ord_rlx ∨ t = ord_acq) → ym_update_orders o r w ∧ ym_cas_does D c C A K B P y H z r w t M Q → yc_shape Q M" (by taut v n (ym_cas_does D c C A K B P y H z r w t M Q)))
				(e #"ym_access P K K ord_rlx ∧ yb_bits (pMul u8 K) y ∧ yb_bits (pMul u8 K) z ∧ (t = ord_rlx ∨ t = ord_acq) → ∃ r ∃ w (ym_update_orders o r w ∧ ym_cas_does D c C A K B P y H z r w t M Q) → yc_shape Q M" (!! opsElim r (!! opsElim w j)))
				(h #"ym_access P K K ord_rlx ∧ yb_bits (pMul u8 K) y → (F = ym_cas A K B c o t ∧ (t = ord_rlx ∨ t = ord_acq)) ∧ (yb_at G c (yb_bv (pMul u8 K)) z ∧ yb_bits (pMul u8 K) z ∧ ∃ r ∃ w (ym_update_orders o r w ∧ ym_cas_does D c C A K B P y H z r w t M Q)) → yc_shape Q M" (by taut e))
				(!! opsElim c (!! opsElim o (!! opsElim t (!! opsElim z h))))))
		(theorem F yc_shape_update ((G F D C A K B P H M Q class) (y set))
			#"ym_access P K K ord_rlx ∧ yb_bits (pMul u8 K) y → ym_rmw_way F D C A K B P y H M Q ∨ ym_cas_way G F D C A K B P y H M Q → yc_shape Q M"
			'(eord yc_shape_rmw yc_shape_cas))
	))
