(define-library (model yair raw widen)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw transfer) F) model/yair/raw/transfer:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/widen"))
		(import-unit F model/yair/raw/transfer:F)
		# The base of the buffer is a set, not necessarily a number
		(theorem F yc_widen_defined ((U V A class)) #"ym_domain U ⊆ ym_domain V → is_set A → value_defined U A → value_defined V A"
			(proof
				(u #"a ∈ ym_domain U ↔ value_defined U a" yq_domain_at)
				(v #"a ∈ ym_domain V ↔ value_defined V a" yq_domain_at)
				(d #"ym_domain U ⊆ ym_domain V → a ∈ ym_domain U → a ∈ ym_domain V" sub_mem)
				(c #"a = A → ((value_defined U a → value_defined V a) ↔ (value_defined U A → value_defined V A))" (by congr))
				(h #"ym_domain U ⊆ ym_domain V → a = A → value_defined U A → value_defined V A" (by taut u v d c))
				(!! opsElim a h)))
		(theorem F yc_widen_mapped ((U V K class) (p set)) #"ym_domain U ⊆ ym_domain V → ym_mapped U p K → ym_mapped V p K"
			(proof
				(n #"word_below K i → pNat i" (word_belowNat Lid))
				(s #"pNat i → is_set (pAdd p i)" (ax_mp set_is_set yq_add_set))
				(m #"ym_mapped U p K → word_below K i → value_defined U (pAdd p i)" yq_mapped_at)
				(d #"ym_domain U ⊆ ym_domain V → is_set (pAdd p i) → value_defined U (pAdd p i) → value_defined V (pAdd p i)" yc_widen_defined)
				(h #"ym_domain U ⊆ ym_domain V ∧ ym_mapped U p K → word_below K i → value_defined V (pAdd p i)" (by taut n s m d))
				(exp (!! iald i h))))
		# Each guard weakens with all witnesses unchanged
		(theorem F yc_widen_do ((U V class) (g d c e t i f l u set))
			#"ym_domain U ⊆ ym_domain V → ym_do_step U g d c e t i f l u → ym_do_step V g d c e t i f l u"
			(proof
				(h #"ym_domain U ⊆ ym_domain V → (yq_store_args f g a k r b o p y ∧ (ym_access p k r o ∧ ym_mapped U p k ∧ ym_store_order o) ∧ yq_store_tail g d c e t i l u a k b o p y) → (yq_store_args f g a k r b o p y ∧ (ym_access p k r o ∧ ym_mapped V p k ∧ ym_store_order o) ∧ yq_store_tail g d c e t i l u a k b o p y)" (anim1d (anim2d (anim1d (anim2d yc_widen_mapped)))))
				(all #"ym_domain U ⊆ ym_domain V → ∃ a ∃ k ∃ r ∃ b ∃ o ∃ p ∃ y (yq_store_args f g a k r b o p y ∧ (ym_access p k r o ∧ ym_mapped U p k ∧ ym_store_order o) ∧ yq_store_tail g d c e t i l u a k b o p y) → ∃ a ∃ k ∃ r ∃ b ∃ o ∃ p ∃ y (yq_store_args f g a k r b o p y ∧ (ym_access p k r o ∧ ym_mapped V p k ∧ ym_store_order o) ∧ yq_store_tail g d c e t i l u a k b o p y)"
					(!! eximd a (!! eximd k (!! eximd r (!! eximd b (!! eximd o (!! eximd p (!! eximd y h))))))))
				all))
		(theorem F yc_widen_forget ((U V class) (g d c e t i f l u set))
			#"ym_domain U ⊆ ym_domain V → ym_forget_step U g d c e t i f l u → ym_forget_step V g d c e t i f l u"
			(proof
				(h #"ym_domain U ⊆ ym_domain V → ((f = ym_forget a n ∧ yb_at g a (yb_bv u40) p ∧ yb_at g n (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped U p k) ∧ yq_forget_tail g d c e t i l u p k) → ((f = ym_forget a n ∧ yb_at g a (yb_bv u40) p ∧ yb_at g n (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped V p k) ∧ yq_forget_tail g d c e t i l u p k)" (anim1d (anim2d (anim2d yc_widen_mapped))))
				(all #"ym_domain U ⊆ ym_domain V → ∃ a ∃ n ∃ p ∃ k ((f = ym_forget a n ∧ yb_at g a (yb_bv u40) p ∧ yb_at g n (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped U p k) ∧ yq_forget_tail g d c e t i l u p k) → ∃ a ∃ n ∃ p ∃ k ((f = ym_forget a n ∧ yb_at g a (yb_bv u40) p ∧ yb_at g n (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped V p k) ∧ yq_forget_tail g d c e t i l u p k)"
					(!! eximd a (!! eximd n (!! eximd p (!! eximd k h)))))
				all))
		(theorem F yc_widen_let ((P L U V class) (g d c e t i x f l u set))
			#"ym_domain U ⊆ ym_domain V → ym_let_step P L U g d c e t i x f l u → ym_let_step P L V g d c e t i x f l u"
			(proof
				(m #"ym_domain U ⊆ ym_domain V → ym_mapped U p k → ym_mapped V p k" yc_widen_mapped)
				(h #"ym_domain U ⊆ ym_domain V → yq_load_body U g d c e t i x f l u a k r o p → yq_load_body V g d c e t i x f l u a k r o p" (by taut m (yq_load_body U g d c e t i x f l u a k r o p) (yq_load_body V g d c e t i x f l u a k r o p)))
				(all #"ym_domain U ⊆ ym_domain V → (∃ v ∃ q (ym_pure P L f g d v q ∧ u = ym_state (yb_set g x v) (ym_deps_set d x q) c e t i l) ∨ ∃ v ∃ q (ym_false P L f g v ∧ q = yq_false_deps f d ∧ u = ym_state (yb_set g x v) (ym_deps_set d x q) c u1 t i l) ∨ ∃ a ∃ k ∃ r ∃ o ∃ p yq_load_body U g d c e t i x f l u a k r o p) → (∃ v ∃ q (ym_pure P L f g d v q ∧ u = ym_state (yb_set g x v) (ym_deps_set d x q) c e t i l) ∨ ∃ v ∃ q (ym_false P L f g v ∧ q = yq_false_deps f d ∧ u = ym_state (yb_set g x v) (ym_deps_set d x q) c u1 t i l) ∨ ∃ a ∃ k ∃ r ∃ o ∃ p yq_load_body V g d c e t i x f l u a k r o p)"
					(orim2d (!! eximd a (!! eximd k (!! eximd r (!! eximd o (!! eximd p h)))))))
				all))
		(theorem F yc_widen_update ((U V class) (g d c e t i x f l u set))
			#"ym_domain U ⊆ ym_domain V → ym_update_step U g d c e t i x f l u → ym_update_step V g d c e t i x f l u"
			(proof
				(m #"ym_domain U ⊆ ym_domain V → ym_mapped U p k → ym_mapped V p k" yc_widen_mapped)
				(h #"ym_domain U ⊆ ym_domain V → yq_update_body U g d c e t i x f l u a k b p y v → yq_update_body V g d c e t i x f l u a k b p y v" (by taut m (yq_update_body U g d c e t i x f l u a k b p y v) (yq_update_body V g d c e t i x f l u a k b p y v)))
				(all #"ym_domain U ⊆ ym_domain V → ∃ a ∃ k ∃ b ∃ p ∃ y ∃ v yq_update_body U g d c e t i x f l u a k b p y v → ∃ a ∃ k ∃ b ∃ p ∃ y ∃ v yq_update_body V g d c e t i x f l u a k b p y v"
					(!! eximd a (!! eximd k (!! eximd b (!! eximd p (!! eximd y (!! eximd v h)))))))
				all))
		(theorem F yc_widen_read ((U V class) (g d c e t i x f l u set))
			#"ym_domain U ⊆ ym_domain V → ym_read_step U g d c e t i x f l u → ym_read_step V g d c e t i x f l u"
			(proof
				(m #"ym_domain U ⊆ ym_domain V → ym_mapped U p k → ym_mapped V p k" yc_widen_mapped)
				(h #"ym_domain U ⊆ ym_domain V → yq_read_body U g d c e t i x f l u b a n v p k → yq_read_body V g d c e t i x f l u b a n v p k" (by taut m (yq_read_body U g d c e t i x f l u b a n v p k) (yq_read_body V g d c e t i x f l u b a n v p k)))
				(all #"ym_domain U ⊆ ym_domain V → ∃ b ∃ a ∃ n ∃ v ∃ p ∃ k yq_read_body U g d c e t i x f l u b a n v p k → ∃ b ∃ a ∃ n ∃ v ∃ p ∃ k yq_read_body V g d c e t i x f l u b a n v p k"
					(!! eximd b (!! eximd a (!! eximd n (!! eximd v (!! eximd p (!! eximd k h)))))))
				all))
		(theorem F yc_widen_write ((U V class) (g d c e t i x f l u set))
			#"ym_domain U ⊆ ym_domain V → ym_write_step U g d c e t i x f l u → ym_write_step V g d c e t i x f l u"
			(proof
				(m #"ym_domain U ⊆ ym_domain V → ym_mapped U p k → ym_mapped V p k" yc_widen_mapped)
				(h #"ym_domain U ⊆ ym_domain V → yq_write_body U g d c e t i x f l u b a n v p k → yq_write_body V g d c e t i x f l u b a n v p k" (by taut m (yq_write_body U g d c e t i x f l u b a n v p k) (yq_write_body V g d c e t i x f l u b a n v p k)))
				(all #"ym_domain U ⊆ ym_domain V → ∃ b ∃ a ∃ n ∃ v ∃ p ∃ k yq_write_body U g d c e t i x f l u b a n v p k → ∃ b ∃ a ∃ n ∃ v ∃ p ∃ k yq_write_body V g d c e t i x f l u b a n v p k"
					(!! eximd b (!! eximd a (!! eximd n (!! eximd v (!! eximd p (!! eximd k h)))))))
				all))
		(theorem F yc_widen_lets ((P L U V class) (g d c e t i x f l u set))
			#"ym_domain U ⊆ ym_domain V → ym_lets P L U g d c e t i x f l u → ym_lets P L V g d c e t i x f l u"
			'(orimd (orim1d (orimd yc_widen_let yc_widen_update)) (orimd yc_widen_read yc_widen_write)))
		(theorem F yc_widen_dos ((U V class) (g d c e t i f l u set))
			#"ym_domain U ⊆ ym_domain V → ym_dos U g d c e t i f l u → ym_dos V g d c e t i f l u"
			'(orimd (orim1d yc_widen_do) yc_widen_forget))
		(theorem F yc_widen_cases ((P L U V class) (g d c e t i k u set))
			#"ym_domain U ⊆ ym_domain V → q_cases P L U g d c e t i k u → q_cases P L V g d c e t i k u"
			(proof
				(lets #"ym_domain U ⊆ ym_domain V → ∃ x ∃ f ∃ l (k = yb_let x f l ∧ ym_lets P L U g d c e t i x f l u) → ∃ x ∃ f ∃ l (k = yb_let x f l ∧ ym_lets P L V g d c e t i x f l u)"
					(!! eximd x (!! eximd f (!! eximd l (anim2d yc_widen_lets)))))
				(dos #"ym_domain U ⊆ ym_domain V → ∃ f ∃ l (k = yb_do f l ∧ ym_dos U g d c e t i f l u) → ∃ f ∃ l (k = yb_do f l ∧ ym_dos V g d c e t i f l u)"
					(!! eximd f (!! eximd l (anim2d yc_widen_dos))))
				(all #"ym_domain U ⊆ ym_domain V → (∃ x ∃ f ∃ l (k = yb_let x f l ∧ ym_lets P L U g d c e t i x f l u) ∨ ym_exit_step g d c e t i k u ∨ ∃ f ∃ l (k = yb_do f l ∧ ym_dos U g d c e t i f l u) ∨ yq_branch g d c e t i k u ∨ yq_jump P L g d c e t i k u) → (∃ x ∃ f ∃ l (k = yb_let x f l ∧ ym_lets P L V g d c e t i x f l u) ∨ ym_exit_step g d c e t i k u ∨ ∃ f ∃ l (k = yb_do f l ∧ ym_dos V g d c e t i f l u) ∨ yq_branch g d c e t i k u ∨ yq_jump P L g d c e t i k u)"
					(orim1d (orim1d (orimd (orim1d lets) dos))))
				all))
		(theorem F yc_widen_step ((P L U V class) (s u set))
			#"ym_domain U ⊆ ym_domain V → related (ym_step P L U) s u → related (ym_step P L V) s u"
			(proof
				(a #"related (ym_step P L U) s u ↔ ∃ g ∃ d ∃ c ∃ e ∃ t ∃ i ∃ k (s = ym_state g d c e t i k ∧ q_cases P L U g d c e t i k u)" (!! yq_raw_step_is g d c e t i k))
				(b #"related (ym_step P L V) s u ↔ ∃ g ∃ d ∃ c ∃ e ∃ t ∃ i ∃ k (s = ym_state g d c e t i k ∧ q_cases P L V g d c e t i k u)" (!! yq_raw_step_is g d c e t i k))
				(h #"ym_domain U ⊆ ym_domain V → ∃ g ∃ d ∃ c ∃ e ∃ t ∃ i ∃ k (s = ym_state g d c e t i k ∧ q_cases P L U g d c e t i k u) → ∃ g ∃ d ∃ c ∃ e ∃ t ∃ i ∃ k (s = ym_state g d c e t i k ∧ q_cases P L V g d c e t i k u)"
					(!! eximd g (!! eximd d (!! eximd c (!! eximd e (!! eximd t (!! eximd i (!! eximd k (anim2d yc_widen_cases)))))))))
				(by taut a b h)))
	))
