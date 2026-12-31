(define-library (model yair raw loadstep)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw targets) F) model/yair/raw/targets:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/loadstep"))
		(import-unit F model/yair/raw/targets:F)
		# The step keeps its witnesses and the same alternative
		(theorem F yq_step_ex ((bound x set) (C D wff) (A B (wff x)) (h #"C → A → B ∧ D"))
			#"C → ∃ x A → (∃ x B) ∧ D"
			'(exp (iand (imp (!! eximd x (syl6 anl h))) (imp (!! opsElim x (syl6 anr h))))))
		(theorem F yq_step_or ((C D A B E F wff) (h #"C → A → B ∧ D") (k #"C → E → F ∧ D"))
			#"C → A ∨ E → (B ∨ F) ∧ D"
			'(eord (syl6 (iand (orld anl) anr) h) (syl6 (iand (orrd anl) anr) k)))
		(theorem F yq_from_access ((G M W N F A D C E T B Q V class) (i m h u s j t l p k r o y w n set))
			#"yq_from G M W N F i m h u s j → u = ym_state A D C E (bytes_cat t i w) (pAdd i n) l → ym_actions T p k o y B Q V w n → T = kind_read ∨ T = kind_write → ym_access p k r o → yb_bits (pMul u8 k) y → ym_mapped m p k ∧ yq_done G F s i m h j"
			(proof
				(ready #"yq_from G M W N F i m h u s j → yq_ready G M W N F s i m h" yq_from_ready)
				(part #"yq_from G M W N F i m h u s j → u = ym_state A D C E (bytes_cat t i w) (pAdd i n) l → yq_part s i w ∧ pAdd i n = j" (yq_from_cat set_is_set))
				(go #"yq_ready G M W N F s i m h → yq_part s i w → ym_actions T p k o y B Q V w n → T = kind_read ∨ T = kind_write → ym_access p k r o → yb_bits (pMul u8 k) y → ym_mapped m p k ∧ yq_same G F s i m h (pAdd i n)" yq_accesses)
				(end #"pAdd i n = j → yq_same G F s i m h (pAdd i n) → yq_done G F s i m h j" yq_same_done_eq)
				(by taut ready part go end)))
		(def F local yq_store_args ((f g a k r b o p y set)) wff
			#"f = ym_store a k r b o ∧ yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv (pMul u8 k)) y ∧ yb_bits (pMul u8 k) y")
		(def F local yq_store_tail ((g d c e t i l u a k b o p y set) (dummy w n set)) wff
			#"∃ w ∃ n (ym_actions kind_write p k o y (ym_deps d b) (ym_deps d a) c w n ∧ u = ym_state g d c e (bytes_cat t i w) (pAdd i n) l)")
		(theorem F yq_from_do ((G M W N F R class) (i m h u s j g d c e t f l set))
			#"yq_from G M W N F i m h u s j → ym_do_step R g d c e t i f l u → ym_do_step m g d c e t i f l u ∧ yq_done G F s i m h j"
			(proof
				(kind #"kind_write = kind_write" mEqId)
				(go #"yq_from G M W N F i m h u s j → u = ym_state g d c e (bytes_cat t i w) (pAdd i n) l → ym_actions kind_write p k o y (ym_deps d b) (ym_deps d a) c w n → kind_write = kind_read ∨ kind_write = kind_write → ym_access p k r o → yb_bits (pMul u8 k) y → ym_mapped m p k ∧ yq_done G F s i m h j" yq_from_access)
				(act #"yq_from G M W N F i m h u s j ∧ ym_access p k r o ∧ yb_bits (pMul u8 k) y → ym_actions kind_write p k o y (ym_deps d b) (ym_deps d a) c w n ∧ u = ym_state g d c e (bytes_cat t i w) (pAdd i n) l → ym_mapped m p k ∧ yq_done G F s i m h j" (by taut kind go))
				(tail #"yq_from G M W N F i m h u s j ∧ ym_access p k r o ∧ yb_bits (pMul u8 k) y → yq_store_tail g d c e t i l u a k b o p y → ym_mapped m p k ∧ yq_done G F s i m h j" (!! opsElim w (!! opsElim n act)))
				(bits #"yq_store_args f g a k r b o p y → yb_bits (pMul u8 k) y" anr)
				(step #"yq_from G M W N F i m h u s j → yq_store_args f g a k r b o p y ∧ (ym_access p k r o ∧ ym_mapped R p k ∧ ym_store_order o) ∧ yq_store_tail g d c e t i l u a k b o p y → (yq_store_args f g a k r b o p y ∧ (ym_access p k r o ∧ ym_mapped m p k ∧ ym_store_order o) ∧ yq_store_tail g d c e t i l u a k b o p y) ∧ yq_done G F s i m h j" (by taut tail bits))
				(all #"yq_from G M W N F i m h u s j → ∃ a ∃ k ∃ r ∃ b ∃ o ∃ p ∃ y (yq_store_args f g a k r b o p y ∧ (ym_access p k r o ∧ ym_mapped R p k ∧ ym_store_order o) ∧ yq_store_tail g d c e t i l u a k b o p y) → (∃ a ∃ k ∃ r ∃ b ∃ o ∃ p ∃ y (yq_store_args f g a k r b o p y ∧ (ym_access p k r o ∧ ym_mapped m p k ∧ ym_store_order o) ∧ yq_store_tail g d c e t i l u a k b o p y)) ∧ yq_done G F s i m h j"
					(!! yq_step_ex a (!! yq_step_ex k (!! yq_step_ex r (!! yq_step_ex b (!! yq_step_ex o (!! yq_step_ex p (!! yq_step_ex y step))))))))
				all))
		(def F local yq_load_tail ((g d c e t i x l u a k o p set) (dummy y w n set)) wff
			#"∃ y ∃ w ∃ n (yb_bits (pMul u8 k) y ∧ ym_actions kind_read p k o y empty_class (ym_deps d a) c w n ∧ u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new i n)) c e (bytes_cat t i w) (pAdd i n) l)")
		(def F local yq_load_body ((R class) (g d c e t i x f l u a k r o p set)) wff
			#"(f = ym_load a k r o ∧ yb_at g a (yb_bv u40) p) ∧ (ym_access p k r o ∧ ym_mapped R p k ∧ ym_load_order o) ∧ yq_load_tail g d c e t i x l u a k o p")
		(def F local yq_false_deps ((f d set) (dummy z a set)) class
			#"{z | ∃ a ((ym_int_name f a ∨ ym_ptr_name f a) ∧ pair a z ∈ d)}")
		# A false obligation sets the flag but adds no action
		(theorem F yq_from_let ((G M W N F P L R class) (i m h u s j g d c e t x f l set))
			#"yq_from G M W N F i m h u s j → ym_let_step P L R g d c e t i x f l u → ym_let_step P L m g d c e t i x f l u ∧ yq_done G F s i m h j"
			(proof
				(ok #"yq_from G M W N F i m h u s j → u = ym_state (yb_set g x v) (ym_deps_set d x q) c e t i l → yq_done G F s i m h j" (yq_from_quiet set_is_set))
				(pure #"yq_from G M W N F i m h u s j → ym_pure P L f g d v q ∧ u = ym_state (yb_set g x v) (ym_deps_set d x q) c e t i l → (ym_pure P L f g d v q ∧ u = ym_state (yb_set g x v) (ym_deps_set d x q) c e t i l) ∧ yq_done G F s i m h j" (by taut ok))
				(bad #"yq_from G M W N F i m h u s j → u = ym_state (yb_set g x v) (ym_deps_set d x q) c u1 t i l → yq_done G F s i m h j" (yq_from_quiet set_is_set))
				(wrong #"yq_from G M W N F i m h u s j → ym_false P L f g v ∧ q = yq_false_deps f d ∧ u = ym_state (yb_set g x v) (ym_deps_set d x q) c u1 t i l → (ym_false P L f g v ∧ q = yq_false_deps f d ∧ u = ym_state (yb_set g x v) (ym_deps_set d x q) c u1 t i l) ∧ yq_done G F s i m h j" (by taut bad))
				(kind #"kind_read = kind_read" mEqId)
				(go #"yq_from G M W N F i m h u s j → u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new i n)) c e (bytes_cat t i w) (pAdd i n) l → ym_actions kind_read p k o y empty_class (ym_deps d a) c w n → kind_read = kind_read ∨ kind_read = kind_write → ym_access p k r o → yb_bits (pMul u8 k) y → ym_mapped m p k ∧ yq_done G F s i m h j" yq_from_access)
				(act #"yq_from G M W N F i m h u s j ∧ ym_access p k r o → yb_bits (pMul u8 k) y ∧ ym_actions kind_read p k o y empty_class (ym_deps d a) c w n ∧ u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new i n)) c e (bytes_cat t i w) (pAdd i n) l → ym_mapped m p k ∧ yq_done G F s i m h j" (by taut kind go))
				(tail #"yq_from G M W N F i m h u s j ∧ ym_access p k r o → yq_load_tail g d c e t i x l u a k o p → ym_mapped m p k ∧ yq_done G F s i m h j" (!! opsElim y (!! opsElim w (!! opsElim n act))))
				(src #"yq_load_body R g d c e t i x f l u a k r o p → (f = ym_load a k r o ∧ yb_at g a (yb_bv u40) p) ∧ (ym_access p k r o ∧ ym_mapped R p k ∧ ym_load_order o) ∧ yq_load_tail g d c e t i x l u a k o p" Lid)
				(dst #"(f = ym_load a k r o ∧ yb_at g a (yb_bv u40) p) ∧ (ym_access p k r o ∧ ym_mapped m p k ∧ ym_load_order o) ∧ yq_load_tail g d c e t i x l u a k o p → yq_load_body m g d c e t i x f l u a k r o p" Lid)
				(load #"yq_from G M W N F i m h u s j → yq_load_body R g d c e t i x f l u a k r o p → yq_load_body m g d c e t i x f l u a k r o p ∧ yq_done G F s i m h j" (by taut src tail dst))
				(all #"yq_from G M W N F i m h u s j → ∃ v ∃ q (ym_pure P L f g d v q ∧ u = ym_state (yb_set g x v) (ym_deps_set d x q) c e t i l) ∨ ∃ v ∃ q (ym_false P L f g v ∧ q = yq_false_deps f d ∧ u = ym_state (yb_set g x v) (ym_deps_set d x q) c u1 t i l) ∨ ∃ a ∃ k ∃ r ∃ o ∃ p yq_load_body R g d c e t i x f l u a k r o p → (∃ v ∃ q (ym_pure P L f g d v q ∧ u = ym_state (yb_set g x v) (ym_deps_set d x q) c e t i l) ∨ ∃ v ∃ q (ym_false P L f g v ∧ q = yq_false_deps f d ∧ u = ym_state (yb_set g x v) (ym_deps_set d x q) c u1 t i l) ∨ ∃ a ∃ k ∃ r ∃ o ∃ p yq_load_body m g d c e t i x f l u a k r o p) ∧ yq_done G F s i m h j"
					(yq_step_or (yq_step_or (!! yq_step_ex v (!! yq_step_ex q pure)) (!! yq_step_ex v (!! yq_step_ex q wrong)))
						(!! yq_step_ex a (!! yq_step_ex k (!! yq_step_ex r (!! yq_step_ex o (!! yq_step_ex p load)))))))
				all))
	))
