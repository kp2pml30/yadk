(define-library (model yair raw shapestepops)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw shapeupdate) F) model/yair/raw/shapeupdate:)
		(prefix (only (model yair raw transfer) F) model/yair/raw/transfer:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/shapestepops"))
		(import-unit F model/yair/raw/shapeupdate:F)
		(import-unit F model/yair/raw/transfer:F)
		# The source has a shape and the target names the actions after the step
		(def F local yc_shape_from ((T I class) (u s j set)) wff #"yc_shape T I ∧ yq_target u s j")
		(theorem F yc_shape_quiet ((G D C E T I K class) (u s j set) (hk #"is_set K"))
			#"yc_shape_from T I u s j → u = ym_state G D C E T I K → yc_shape s j"
			(proof
				(a #"yq_target u s j → u = ym_state G D C E T I K → T = s ∧ I = j" (yq_target_align hk))
				(c #"T = s ∧ I = j → (yc_shape T I ↔ yc_shape s j)" (by congr))
				(by taut a c (yc_shape_from T I u s j))))
		(theorem F yc_shape_append ((G D C E T I K W N class) (u s j set) (hk #"is_set K"))
			#"yc_shape_from T I u s j → yc_shape W N → u = ym_state G D C E (bytes_cat T I W) (pAdd I N) K → yc_shape s j"
			(proof
				(c #"yc_shape T I → yc_shape W N → yc_shape (bytes_cat T I W) (pAdd I N)" yc_shape_cat)
				(q #"yc_shape_from (bytes_cat T I W) (pAdd I N) u s j → u = ym_state G D C E (bytes_cat T I W) (pAdd I N) K → yc_shape s j" (yc_shape_quiet hk))
				(by taut c q (yc_shape_from T I u s j) (yc_shape_from (bytes_cat T I W) (pAdd I N) u s j))))
		(theorem F yc_shape_load_body ((M class) (g d c e t i x f l u s j a k r o p set))
			#"yc_shape_from t i u s j → yq_load_body M g d c e t i x f l u a k r o p → yc_shape s j"
			(proof
				(v #"ym_access p k r o ∧ ym_load_order o ∧ yb_bits (pMul u8 k) y → ym_actions kind_read p k o y empty_class (ym_deps d a) c w n → yc_shape w n" yc_shape_load)
				(q #"yc_shape_from t i u s j → yc_shape w n → u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new i n)) c e (bytes_cat t i w) (pAdd i n) l → yc_shape s j" (yc_shape_append set_is_set))
				(h #"yc_shape_from t i u s j ∧ ym_access p k r o ∧ ym_load_order o → yb_bits (pMul u8 k) y ∧ ym_actions kind_read p k o y empty_class (ym_deps d a) c w n ∧ u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new i n)) c e (bytes_cat t i w) (pAdd i n) l → yc_shape s j" (by taut v q))
				(b #"yc_shape_from t i u s j ∧ ym_access p k r o ∧ ym_load_order o → yq_load_tail g d c e t i x l u a k o p → yc_shape s j" (!! opsElim y (!! opsElim w (!! opsElim n h))))
				(by taut b (yq_load_body M g d c e t i x f l u a k r o p))))
		(theorem F yc_shape_let_step ((P L M class) (g d c e t i x f l u s j set))
			#"yc_shape_from t i u s j → ym_let_step P L M g d c e t i x f l u → yc_shape s j"
			(proof
				(pure #"yc_shape_from t i u s j → ∃ v ∃ r (ym_pure P L f g d v r ∧ u = ym_state (yb_set g x v) (ym_deps_set d x r) c e t i l) → yc_shape s j" (!! opsElim v (!! opsElim r (syl5 anr (yc_shape_quiet set_is_set)))))
				(q #"yc_shape_from t i u s j → ∃ v ∃ r (ym_false P L f g v ∧ r = yq_false_deps f d ∧ u = ym_state (yb_set g x v) (ym_deps_set d x r) c u1 t i l) → yc_shape s j" (!! opsElim v (!! opsElim r (syl5 anr (yc_shape_quiet set_is_set)))))
				(h #"yc_shape_from t i u s j → ∃ a ∃ k ∃ r1 ∃ o ∃ p yq_load_body M g d c e t i x f l u a k r1 o p → yc_shape s j" (!! opsElim a (!! opsElim k (!! opsElim r1 (!! opsElim o (!! opsElim p yc_shape_load_body))))))
				(all #"yc_shape_from t i u s j → ∃ v ∃ r (ym_pure P L f g d v r ∧ u = ym_state (yb_set g x v) (ym_deps_set d x r) c e t i l) ∨ ∃ v ∃ r (ym_false P L f g v ∧ r = yq_false_deps f d ∧ u = ym_state (yb_set g x v) (ym_deps_set d x r) c u1 t i l) ∨ ∃ a ∃ k ∃ r1 ∃ o ∃ p yq_load_body M g d c e t i x f l u a k r1 o p → yc_shape s j" (eord (eord pure q) h))
				all))
		(theorem F yc_shape_do_step ((M class) (g d c e t i f l u s j set))
			#"yc_shape_from t i u s j → ym_do_step M g d c e t i f l u → yc_shape s j"
			(proof
				(v #"ym_access p k r o ∧ ym_store_order o ∧ yb_bits (pMul u8 k) y → ym_actions kind_write p k o y (ym_deps d b) (ym_deps d a) c w n → yc_shape w n" yc_shape_store)
				(q #"yc_shape_from t i u s j → yc_shape w n → u = ym_state g d c e (bytes_cat t i w) (pAdd i n) l → yc_shape s j" (yc_shape_append set_is_set))
				(h #"yc_shape_from t i u s j ∧ ym_access p k r o ∧ ym_store_order o ∧ yb_bits (pMul u8 k) y → ym_actions kind_write p k o y (ym_deps d b) (ym_deps d a) c w n ∧ u = ym_state g d c e (bytes_cat t i w) (pAdd i n) l → yc_shape s j" (by taut v q))
				(z #"yc_shape_from t i u s j ∧ ym_access p k r o ∧ ym_store_order o ∧ yb_bits (pMul u8 k) y → yq_store_tail g d c e t i l u a k b o p y → yc_shape s j" (!! opsElim w (!! opsElim n h)))
				(body #"yc_shape_from t i u s j → yq_store_args f g a k r b o p y ∧ (ym_access p k r o ∧ ym_mapped M p k ∧ ym_store_order o) ∧ yq_store_tail g d c e t i l u a k b o p y → yc_shape s j" (by taut z (yq_store_args f g a k r b o p y)))
				(all #"yc_shape_from t i u s j → ∃ a ∃ k ∃ r ∃ b ∃ o ∃ p ∃ y (yq_store_args f g a k r b o p y ∧ (ym_access p k r o ∧ ym_mapped M p k ∧ ym_store_order o) ∧ yq_store_tail g d c e t i l u a k b o p y) → yc_shape s j" (!! opsElim a (!! opsElim k (!! opsElim r (!! opsElim b (!! opsElim o (!! opsElim p (!! opsElim y body))))))))
				all))
		(theorem F yc_shape_fence_step ((g d c e t i f l u s j set))
			#"yc_shape_from t i u s j → ym_fence_step g d c e t i f l u → yc_shape s j"
			(proof
				(v #"ym_fence_order o → yc_shape (bytes_one (ym_action (ym_label_fence o) empty_class empty_class c)) u1" yc_shape_fence)
				(q #"yc_shape_from t i u s j → yc_shape (bytes_one (ym_action (ym_label_fence o) empty_class empty_class c)) u1 → u = ym_state g d c e (bytes_cat t i (bytes_one (ym_action (ym_label_fence o) empty_class empty_class c))) (pAdd i u1) l → yc_shape s j" (yc_shape_append set_is_set))
				(h #"yc_shape_from t i u s j → (f = ym_fence o ∧ ym_fence_order o) ∧ u = ym_state g d c e (bytes_cat t i (bytes_one (ym_action (ym_label_fence o) empty_class empty_class c))) (pAdd i u1) l → yc_shape s j" (by taut v q))
				(!! opsElim o h)))
		(theorem F yc_shape_update_step ((M class) (g d c e t i x f l u s j set))
			#"yc_shape_from t i u s j → ym_update_step M g d c e t i x f l u → yc_shape s j"
			(proof
				(w #"ym_access p k k ord_rlx ∧ yb_bits (pMul u8 k) y → ym_rmw_way f d c a k b p y v n q ∨ ym_cas_way g f d c a k b p y v n q → yc_shape q n" yc_shape_update)
				(z #"yc_shape_from t i u s j → yc_shape q n → u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new i u1)) c e (bytes_cat t i q) (pAdd i n) l → yc_shape s j" (yc_shape_append set_is_set))
				(h #"yc_shape_from t i u s j ∧ ym_access p k k ord_rlx ∧ yb_bits (pMul u8 k) y → (ym_rmw_way f d c a k b p y v n q ∨ ym_cas_way g f d c a k b p y v n q) ∧ u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new i u1)) c e (bytes_cat t i q) (pAdd i n) l → yc_shape s j" (by taut w z))
				(tail #"yc_shape_from t i u s j ∧ ym_access p k k ord_rlx ∧ yb_bits (pMul u8 k) y → yq_update_tail g d c e t i x f l u a k b p y v → yc_shape s j" (!! opsElim n (!! opsElim q h)))
				(body #"yc_shape_from t i u s j → yq_update_body M g d c e t i x f l u a k b p y v → yc_shape s j" (by taut tail (yq_update_body M g d c e t i x f l u a k b p y v)))
				(all #"yc_shape_from t i u s j → ∃ a ∃ k ∃ b ∃ p ∃ y ∃ v yq_update_body M g d c e t i x f l u a k b p y v → yc_shape s j" (!! opsElim a (!! opsElim k (!! opsElim b (!! opsElim p (!! opsElim y (!! opsElim v body)))))))
				all))
	))
