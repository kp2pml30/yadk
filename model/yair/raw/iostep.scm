(define-library (model yair raw iostep)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw targets) F) model/yair/raw/targets:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/iostep"))
		(import-unit F model/yair/raw/targets:F)
		# The actions give the mapping at entry; only this guard changes
		(def F local yq_forget_tail ((g d c e t i l u p k set) (dummy z w set)) wff
			#"∃ z ∃ w (ym_fill p k z empty_class c w ∧ u = ym_state g d c e (bytes_cat t i w) (pAdd i k) l)")
		(theorem F yq_from_forget ((G M W N F R class) (i m h u s j g d c e t f l set))
			#"yq_from G M W N F i m h u s j → ym_forget_step R g d c e t i f l u → ym_forget_step m g d c e t i f l u ∧ yq_done G F s i m h j"
			(proof
				(r #"yq_from G M W N F i m h u s j → yq_ready G M W N F s i m h" yq_from_ready)
				(part #"yq_from G M W N F i m h u s j → u = ym_state g d c e (bytes_cat t i w) (pAdd i k) l → yq_part s i w ∧ pAdd i k = j" (yq_from_cat set_is_set))
				(fill #"yq_ready G M W N F s i m h → yq_part s i w → ym_fill p k z empty_class c w → ym_mapped m p k ∧ yq_same G F s i m h (pAdd i k)" yq_perform_fill)
				(end #"pAdd i k = j → yq_same G F s i m h (pAdd i k) → yq_done G F s i m h j" yq_same_done_eq)
				(go #"yq_from G M W N F i m h u s j → ym_fill p k z empty_class c w ∧ u = ym_state g d c e (bytes_cat t i w) (pAdd i k) l → ym_mapped m p k ∧ yq_done G F s i m h j" (by taut r part fill end))
				(tail #"yq_from G M W N F i m h u s j → yq_forget_tail g d c e t i l u p k → ym_mapped m p k ∧ yq_done G F s i m h j" (!! opsElim z (!! opsElim w go)))
				(body #"(f = ym_forget a n ∧ yb_at g a (yb_bv u40) p ∧ yb_at g n (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped m p k) ∧ yq_forget_tail g d c e t i l u p k → (f = ym_forget a n ∧ yb_at g a (yb_bv u40) p ∧ yb_at g n (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped m p k) ∧ yq_forget_tail g d c e t i l u p k" Lid)
				(pack #"(f = ym_forget a n ∧ yb_at g a (yb_bv u40) p ∧ yb_at g n (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped m p k) ∧ yq_forget_tail g d c e t i l u p k → ∃ a ∃ n ∃ p ∃ k ((f = ym_forget a n ∧ yb_at g a (yb_bv u40) p ∧ yb_at g n (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped m p k) ∧ yq_forget_tail g d c e t i l u p k)" (by exi body a n p k))
				(raw #"(f = ym_forget a n ∧ yb_at g a (yb_bv u40) p ∧ yb_at g n (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped m p k) ∧ yq_forget_tail g d c e t i l u p k → ym_forget_step m g d c e t i f l u" pack)
				(step #"yq_from G M W N F i m h u s j → (f = ym_forget a n ∧ yb_at g a (yb_bv u40) p ∧ yb_at g n (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped R p k) ∧ yq_forget_tail g d c e t i l u p k → ym_forget_step m g d c e t i f l u ∧ yq_done G F s i m h j" (by taut tail raw))
				(all #"yq_from G M W N F i m h u s j → ∃ a ∃ n ∃ p ∃ k ((f = ym_forget a n ∧ yb_at g a (yb_bv u40) p ∧ yb_at g n (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped R p k) ∧ yq_forget_tail g d c e t i l u p k) → ym_forget_step m g d c e t i f l u ∧ yq_done G F s i m h j"
					(!! opsElim a (!! opsElim n (!! opsElim p (!! opsElim k step)))))
				all))
	))
