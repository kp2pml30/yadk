(define-library (model yair raw updatestep)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw targets) F) model/yair/raw/targets:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/updatestep"))
		(import-unit F model/yair/raw/targets:F)
		(def F local yq_update_at ((G M W N F class) (s i m h p k y q set)) wff
			#"yq_ready G M W N F s i m h ∧ yq_part s i q ∧ ym_access p k k ord_rlx ∧ yb_bits (pMul u8 k) y")
		# A successful compare and an RMW both have an exclusive store
		(theorem F yq_update_writes ((G M W N F D B A C class) (s i m h p k y q n r w z set))
			#"yq_update_at G M W N F s i m h p k y q → yb_bits (pMul u8 k) z → n = u2 ∧ q = ym_two (ym_ex kind_read p k r y D A C) (ym_ex kind_write p k w z B A C) → ym_mapped m p k ∧ yq_same G F s i m h (pAdd i n)"
			(proof
				(part #"q = ym_two (ym_ex kind_read p k r y D A C) (ym_ex kind_write p k w z B A C) → (yq_part s i q ↔ yq_part s i (ym_two (ym_ex kind_read p k r y D A C) (ym_ex kind_write p k w z B A C)))" (by congr))
				(two #"yq_ready G M W N F s i m h → yq_part s i (ym_two (ym_ex kind_read p k r y D A C) (ym_ex kind_write p k w z B A C)) → ym_access p k k ord_rlx → yb_bits (pMul u8 k) y → yb_bits (pMul u8 k) z → ym_mapped m p k ∧ yq_same G F s i m h (pAdd i u2)" yq_update_two)
				(end #"n = u2 → (yq_same G F s i m h (pAdd i n) ↔ yq_same G F s i m h (pAdd i u2))" (by congr))
				(by taut part two end (yq_update_at G M W N F s i m h p k y q))))
		(theorem F yq_combine_bits ((T N Y B Z class)) #"ym_combine T N Y B Z → yb_bits N Z"
			(proof
				(h #"ym_combine T N Y B Z → yb_bits N Z ∧ ((T = mz ∧ Z = B) ∨ (T = u1 ∧ paRem (pAdd Y B) (pow2 N) Z) ∨ (T = u2 ∧ ∀ i (word_below N i → (yb_bit Z i ↔ yb_bit Y i ∧ yb_bit B i))) ∨ (T = Tb1 u1 ∧ ∀ i (word_below N i → (yb_bit Z i ↔ yb_bit Y i ∨ yb_bit B i))))" Lid)
				(Lsyl anl h)))
		(theorem F yq_update_rmw ((G M W N F class) (s i m h f d c a k b p y v n q set))
			#"yq_update_at G M W N F s i m h p k y q → ym_rmw_way f d c a k b p y v n q → ym_mapped m p k ∧ yq_same G F s i m h (pAdd i n)"
			(proof
				(bits #"ym_combine t (pMul u8 k) y v z → yb_bits (pMul u8 k) z" yq_combine_bits)
				(two #"yq_update_at G M W N F s i m h p k y q → yb_bits (pMul u8 k) z → n = u2 ∧ q = ym_two (ym_ex kind_read p k r y empty_class (ym_deps d a) c) (ym_ex kind_write p k w z (ym_deps d b) (ym_deps d a) c) → ym_mapped m p k ∧ yq_same G F s i m h (pAdd i n)" yq_update_writes)
				(go #"yq_update_at G M W N F s i m h p k y q → (f = ym_rmw t a k b o ∧ ym_update_orders o r w ∧ ym_combine t (pMul u8 k) y v z) ∧ (n = u2 ∧ q = ym_two (ym_ex kind_read p k r y empty_class (ym_deps d a) c) (ym_ex kind_write p k w z (ym_deps d b) (ym_deps d a) c)) → ym_mapped m p k ∧ yq_same G F s i m h (pAdd i n)" (by taut bits two))
				(!! opsElim t (!! opsElim o (!! opsElim r (!! opsElim w (!! opsElim z go)))))))
		# On a mismatch the compare has the load alone, with its own order
		(theorem F yq_update_cas ((G M W N F class) (s i m h g f d c a k b p y v n q set))
			#"yq_update_at G M W N F s i m h p k y q → ym_cas_way g f d c a k b p y v n q → ym_mapped m p k ∧ yq_same G F s i m h (pAdd i n)"
			(proof
				(part #"q = bytes_one (ym_ex kind_read p k t y (ym_deps d b) (ym_deps d a) c) → (yq_part s i q ↔ yq_part s i (bytes_one (ym_ex kind_read p k t y (ym_deps d b) (ym_deps d a) c)))" (by congr))
				(one #"yq_ready G M W N F s i m h → yq_part s i (bytes_one (ym_ex kind_read p k t y (ym_deps d b) (ym_deps d a) c)) → ym_access p k k ord_rlx → yb_bits (pMul u8 k) y → ym_mapped m p k ∧ yq_same G F s i m h (pAdd i u1)" yq_update_one)
				(end #"n = u1 → (yq_same G F s i m h (pAdd i n) ↔ yq_same G F s i m h (pAdd i u1))" (by congr))
				(fail #"yq_update_at G M W N F s i m h p k y q → n = u1 ∧ q = bytes_one (ym_ex kind_read p k t y (ym_deps d b) (ym_deps d a) c) → ym_mapped m p k ∧ yq_same G F s i m h (pAdd i n)" (by taut part one end (yq_update_at G M W N F s i m h p k y q)))
				(two #"yq_update_at G M W N F s i m h p k y q → yb_bits (pMul u8 k) z → n = u2 ∧ q = ym_two (ym_ex kind_read p k r y (ym_deps d b) (ym_deps d a) c) (ym_ex kind_write p k w z (ym_deps d c2) (ym_deps d a) c) → ym_mapped m p k ∧ yq_same G F s i m h (pAdd i n)" yq_update_writes)
				(compare #"yq_update_at G M W N F s i m h p k y q ∧ yb_bits (pMul u8 k) z → ym_update_orders o r w ∧ ym_cas_does d c2 c a k b p y v z r w t n q → ym_mapped m p k ∧ yq_same G F s i m h (pAdd i n)" (by taut fail two (ym_cas_does d c2 c a k b p y v z r w t n q)))
				(orders #"yq_update_at G M W N F s i m h p k y q ∧ yb_bits (pMul u8 k) z → ∃ r ∃ w (ym_update_orders o r w ∧ ym_cas_does d c2 c a k b p y v z r w t n q) → ym_mapped m p k ∧ yq_same G F s i m h (pAdd i n)" (!! opsElim r (!! opsElim w compare)))
				(go #"yq_update_at G M W N F s i m h p k y q → (f = ym_cas a k b c2 o t ∧ (t = ord_rlx ∨ t = ord_acq)) ∧ (yb_at g c2 (yb_bv (pMul u8 k)) z ∧ yb_bits (pMul u8 k) z ∧ ∃ r ∃ w (ym_update_orders o r w ∧ ym_cas_does d c2 c a k b p y v z r w t n q)) → ym_mapped m p k ∧ yq_same G F s i m h (pAdd i n)" (by taut orders))
				(!! opsElim c2 (!! opsElim o (!! opsElim t (!! opsElim z go))))))
		# Both ways keep their witnesses when the entry memory replaces R
		(def F local yq_update_tail ((g d c e t i x f l u a k b p y v set) (dummy n q set)) wff
			#"∃ n ∃ q ((ym_rmw_way f d c a k b p y v n q ∨ ym_cas_way g f d c a k b p y v n q) ∧ u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new i u1)) c e (bytes_cat t i q) (pAdd i n) l)")
		(def F local yq_update_body ((R class) (g d c e t i x f l u a k b p y v set)) wff
			#"(yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv (pMul u8 k)) v) ∧ (ym_access p k k ord_rlx ∧ ym_mapped R p k) ∧ yb_bits (pMul u8 k) y ∧ yq_update_tail g d c e t i x f l u a k b p y v")
		(theorem F yq_from_update ((G M W N F R class) (i m h u s j g d c e t x f l set))
			#"yq_from G M W N F i m h u s j → ym_update_step R g d c e t i x f l u → ym_update_step m g d c e t i x f l u ∧ yq_done G F s i m h j"
			(proof
				(ready #"yq_from G M W N F i m h u s j → yq_ready G M W N F s i m h" yq_from_ready)
				(part #"yq_from G M W N F i m h u s j → u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new i u1)) c e (bytes_cat t i q) (pAdd i n) l → yq_part s i q ∧ pAdd i n = j" (yq_from_cat set_is_set))
				(rmw #"yq_update_at G M W N F s i m h p k y q → ym_rmw_way f d c a k b p y v n q → ym_mapped m p k ∧ yq_same G F s i m h (pAdd i n)" yq_update_rmw)
				(cas #"yq_update_at G M W N F s i m h p k y q → ym_cas_way g f d c a k b p y v n q → ym_mapped m p k ∧ yq_same G F s i m h (pAdd i n)" yq_update_cas)
				(end #"pAdd i n = j → yq_same G F s i m h (pAdd i n) → yq_done G F s i m h j" yq_same_done_eq)
				(go #"yq_from G M W N F i m h u s j ∧ ym_access p k k ord_rlx ∧ yb_bits (pMul u8 k) y → (ym_rmw_way f d c a k b p y v n q ∨ ym_cas_way g f d c a k b p y v n q) ∧ u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new i u1)) c e (bytes_cat t i q) (pAdd i n) l → ym_mapped m p k ∧ yq_done G F s i m h j" (by taut ready part rmw cas end (yq_update_at G M W N F s i m h p k y q)))
				(tail #"yq_from G M W N F i m h u s j ∧ ym_access p k k ord_rlx ∧ yb_bits (pMul u8 k) y → yq_update_tail g d c e t i x f l u a k b p y v → ym_mapped m p k ∧ yq_done G F s i m h j" (!! opsElim n (!! opsElim q go)))
				(body #"yq_update_body m g d c e t i x f l u a k b p y v → yq_update_body m g d c e t i x f l u a k b p y v" Lid)
				(pack #"yq_update_body m g d c e t i x f l u a k b p y v → ∃ a ∃ k ∃ b ∃ p ∃ y ∃ v yq_update_body m g d c e t i x f l u a k b p y v" (by exi body a k b p y v))
				(raw #"yq_update_body m g d c e t i x f l u a k b p y v → ym_update_step m g d c e t i x f l u" pack)
				(step #"yq_from G M W N F i m h u s j → yq_update_body R g d c e t i x f l u a k b p y v → ym_update_step m g d c e t i x f l u ∧ yq_done G F s i m h j"
					(by taut tail raw (yq_update_body R g d c e t i x f l u a k b p y v) (yq_update_body m g d c e t i x f l u a k b p y v)))
				(all #"yq_from G M W N F i m h u s j → ∃ a ∃ k ∃ b ∃ p ∃ y ∃ v yq_update_body R g d c e t i x f l u a k b p y v → ym_update_step m g d c e t i x f l u ∧ yq_done G F s i m h j"
					(!! opsElim a (!! opsElim k (!! opsElim b (!! opsElim p (!! opsElim y (!! opsElim v step)))))))
				all))
	))
