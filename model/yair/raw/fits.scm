(define-library (model yair raw fits)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(prefix (only (model yair raw deps) F) model/yair/raw/deps:)
		(prefix (only (model yair raw run) F) model/yair/raw/run:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/fits"))
		(import-unit F model/yair/raw/deps:F)
		(import-unit F model/yair/raw/run:F)
		(def F ym_wf_deps ((G T class) (dummy a b e set)) wff
			#"∀ a ∀ b (a ∈ ex_thread G T ∧ b ∈ ex_thread G T → (related (imm_data G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_W G)) ∧ (related (imm_addr G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_access G)) ∧ (related (imm_ctrl G) a b → a ∈ ex_R G ∧ related (ex_po G) a b) ∧ (related (imm_casdep G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_Rex G))) ∧ ∀ a ∀ b ∀ e ((a ∈ ex_thread G T ∧ b ∈ ex_thread G T ∧ e ∈ ex_thread G T) ∧ (related (imm_ctrl G) a b ∧ related (ex_po G) b e) → related (imm_ctrl G) a e)")
		# The parts of `ym_fits`
		(theorem F ym_fits_parts ((G T S N F class) (bound a b i j z l d q c set))
			#"ym_fits G T S N F → seq_of F N (ex_thread G T) ∧ ∀ a (a ∈ ex_thread G T → ∃ i bytes_at F i a) ∧ ∀ i ∀ j ∀ a ∀ b (bytes_at F i a ∧ bytes_at F j b → (paLT i j ↔ related (ex_po G) a b)) ∧ ∀ i ∀ a (bytes_at F i a → ∃ z ∃ l ∃ d ∃ q ∃ c ((bytes_at S i z ∧ z = ym_action l d q c) ∧ l = ex_label G a ∧ ∀ j ∀ b (bytes_at F j b → ((related (imm_data G) b a ↔ j ∈ d ∧ ¬ a ∈ ex_R G) ∧ (related (imm_casdep G) b a ↔ j ∈ d ∧ a ∈ ex_R G)) ∧ (related (imm_addr G) b a ↔ j ∈ q) ∧ (related (imm_ctrl G) b a ↔ j ∈ c))))"
			(proof Lid))
		(theorem F ym_fits_number ((G T S N F class) (a set) (bound i set)) #"ym_fits G T S N F → a ∈ ex_thread G T → ∃ i bytes_at F i a"
			(proof
				(h #"ym_fits G T S N F → seq_of F N (ex_thread G T) ∧ ∀ x (x ∈ ex_thread G T → ∃ i bytes_at F i x) ∧ ∀ i ∀ j ∀ x ∀ b (bytes_at F i x ∧ bytes_at F j b → (paLT i j ↔ related (ex_po G) x b)) ∧ ∀ i ∀ x (bytes_at F i x → ∃ z ∃ l ∃ d ∃ q ∃ c ((bytes_at S i z ∧ z = ym_action l d q c) ∧ l = ex_label G x ∧ ∀ j ∀ b (bytes_at F j b → ((related (imm_data G) b x ↔ j ∈ d ∧ ¬ x ∈ ex_R G) ∧ (related (imm_casdep G) b x ↔ j ∈ d ∧ x ∈ ex_R G)) ∧ (related (imm_addr G) b x ↔ j ∈ q) ∧ (related (imm_ctrl G) b x ↔ j ∈ c))))" (!! ym_fits_parts x b i j z l d q c))
				(k #"ym_fits G T S N F → ∀ x (x ∈ ex_thread G T → ∃ i bytes_at F i x)" (by taut h))
				(by inst k a)))
		(theorem F ym_fits_po ((G T S N F class) (i j a b set)) #"ym_fits G T S N F → bytes_at F i a ∧ bytes_at F j b → (paLT i j ↔ related (ex_po G) a b)"
			(proof
				(h #"ym_fits G T S N F → seq_of F N (ex_thread G T) ∧ ∀ x (x ∈ ex_thread G T → ∃ m bytes_at F m x) ∧ ∀ m ∀ n ∀ x ∀ y (bytes_at F m x ∧ bytes_at F n y → (paLT m n ↔ related (ex_po G) x y)) ∧ ∀ m ∀ x (bytes_at F m x → ∃ z ∃ l ∃ d ∃ q ∃ c ((bytes_at S m z ∧ z = ym_action l d q c) ∧ l = ex_label G x ∧ ∀ n ∀ y (bytes_at F n y → ((related (imm_data G) y x ↔ n ∈ d ∧ ¬ x ∈ ex_R G) ∧ (related (imm_casdep G) y x ↔ n ∈ d ∧ x ∈ ex_R G)) ∧ (related (imm_addr G) y x ↔ n ∈ q) ∧ (related (imm_ctrl G) y x ↔ n ∈ c))))" (!! ym_fits_parts x y m n z l d q c))
				(k #"ym_fits G T S N F → ∀ m ∀ n ∀ x ∀ y (bytes_at F m x ∧ bytes_at F n y → (paLT m n ↔ related (ex_po G) x y))" (by taut h))
				(by inst k i j a b)))
		# The event `a` has the label of the action `z`, and `e`, whose number is `j`, is in its dependencies where `j` is in those of `z`
		(def F local ym_event ((G F class) (z a j e set) (dummy l d q c set)) wff
			#"∃ l ∃ d ∃ q ∃ c (z = ym_action l d q c ∧ l = ex_label G a ∧ (bytes_at F j e → ((related (imm_data G) e a ↔ j ∈ d ∧ ¬ a ∈ ex_R G) ∧ (related (imm_casdep G) e a ↔ j ∈ d ∧ a ∈ ex_R G)) ∧ (related (imm_addr G) e a ↔ j ∈ q) ∧ (related (imm_ctrl G) e a ↔ j ∈ c)))")
		(theorem F ym_fits_event ((G T S N F class) (i a j e set) (bound z set)) #"ym_fits G T S N F → bytes_at F i a → ∃ z (bytes_at S i z ∧ ym_event G F z a j e)"
			(proof
				(h #"ym_fits G T S N F → seq_of F N (ex_thread G T) ∧ ∀ x (x ∈ ex_thread G T → ∃ m bytes_at F m x) ∧ ∀ m ∀ n ∀ x ∀ y (bytes_at F m x ∧ bytes_at F n y → (paLT m n ↔ related (ex_po G) x y)) ∧ ∀ m ∀ x (bytes_at F m x → ∃ z ∃ l ∃ d ∃ q ∃ c ((bytes_at S m z ∧ z = ym_action l d q c) ∧ l = ex_label G x ∧ ∀ n ∀ y (bytes_at F n y → ((related (imm_data G) y x ↔ n ∈ d ∧ ¬ x ∈ ex_R G) ∧ (related (imm_casdep G) y x ↔ n ∈ d ∧ x ∈ ex_R G)) ∧ (related (imm_addr G) y x ↔ n ∈ q) ∧ (related (imm_ctrl G) y x ↔ n ∈ c))))" (!! ym_fits_parts x y m n z l d q c))
				(k #"ym_fits G T S N F → ∀ m ∀ x (bytes_at F m x → ∃ z ∃ l ∃ d ∃ q ∃ c ((bytes_at S m z ∧ z = ym_action l d q c) ∧ l = ex_label G x ∧ ∀ n ∀ y (bytes_at F n y → ((related (imm_data G) y x ↔ n ∈ d ∧ ¬ x ∈ ex_R G) ∧ (related (imm_casdep G) y x ↔ n ∈ d ∧ x ∈ ex_R G)) ∧ (related (imm_addr G) y x ↔ n ∈ q) ∧ (related (imm_ctrl G) y x ↔ n ∈ c))))" (by taut h))
				(u #"ym_fits G T S N F → (bytes_at F i a → ∃ z ∃ l ∃ d ∃ q ∃ c ((bytes_at S i z ∧ z = ym_action l d q c) ∧ l = ex_label G a ∧ ∀ n ∀ y (bytes_at F n y → ((related (imm_data G) y a ↔ n ∈ d ∧ ¬ a ∈ ex_R G) ∧ (related (imm_casdep G) y a ↔ n ∈ d ∧ a ∈ ex_R G)) ∧ (related (imm_addr G) y a ↔ n ∈ q) ∧ (related (imm_ctrl G) y a ↔ n ∈ c))))" (by inst k i a))
				(v0 #"∀ n ∀ y (bytes_at F n y → ((related (imm_data G) y a ↔ n ∈ d ∧ ¬ a ∈ ex_R G) ∧ (related (imm_casdep G) y a ↔ n ∈ d ∧ a ∈ ex_R G)) ∧ (related (imm_addr G) y a ↔ n ∈ q) ∧ (related (imm_ctrl G) y a ↔ n ∈ c)) → ∀ n ∀ y (bytes_at F n y → ((related (imm_data G) y a ↔ n ∈ d ∧ ¬ a ∈ ex_R G) ∧ (related (imm_casdep G) y a ↔ n ∈ d ∧ a ∈ ex_R G)) ∧ (related (imm_addr G) y a ↔ n ∈ q) ∧ (related (imm_ctrl G) y a ↔ n ∈ c))" Lid)
				(v #"∀ n ∀ y (bytes_at F n y → ((related (imm_data G) y a ↔ n ∈ d ∧ ¬ a ∈ ex_R G) ∧ (related (imm_casdep G) y a ↔ n ∈ d ∧ a ∈ ex_R G)) ∧ (related (imm_addr G) y a ↔ n ∈ q) ∧ (related (imm_ctrl G) y a ↔ n ∈ c)) → (bytes_at F j e → ((related (imm_data G) e a ↔ j ∈ d ∧ ¬ a ∈ ex_R G) ∧ (related (imm_casdep G) e a ↔ j ∈ d ∧ a ∈ ex_R G)) ∧ (related (imm_addr G) e a ↔ j ∈ q) ∧ (related (imm_ctrl G) e a ↔ j ∈ c))" (by inst v0 j e))
				(w #"(bytes_at S i z ∧ z = ym_action l d q c) ∧ l = ex_label G a ∧ ∀ n ∀ y (bytes_at F n y → ((related (imm_data G) y a ↔ n ∈ d ∧ ¬ a ∈ ex_R G) ∧ (related (imm_casdep G) y a ↔ n ∈ d ∧ a ∈ ex_R G)) ∧ (related (imm_addr G) y a ↔ n ∈ q) ∧ (related (imm_ctrl G) y a ↔ n ∈ c)) → z = ym_action l d q c ∧ l = ex_label G a ∧ (bytes_at F j e → ((related (imm_data G) e a ↔ j ∈ d ∧ ¬ a ∈ ex_R G) ∧ (related (imm_casdep G) e a ↔ j ∈ d ∧ a ∈ ex_R G)) ∧ (related (imm_addr G) e a ↔ j ∈ q) ∧ (related (imm_ctrl G) e a ↔ j ∈ c))" (by taut v))
				(w2 #"(bytes_at S i z ∧ z = ym_action l d q c) ∧ l = ex_label G a ∧ ∀ n ∀ y (bytes_at F n y → ((related (imm_data G) y a ↔ n ∈ d ∧ ¬ a ∈ ex_R G) ∧ (related (imm_casdep G) y a ↔ n ∈ d ∧ a ∈ ex_R G)) ∧ (related (imm_addr G) y a ↔ n ∈ q) ∧ (related (imm_ctrl G) y a ↔ n ∈ c)) → ym_event G F z a j e" (by exi w l d q c))
				(w3 #"(bytes_at S i z ∧ z = ym_action l d q c) ∧ l = ex_label G a ∧ ∀ n ∀ y (bytes_at F n y → ((related (imm_data G) y a ↔ n ∈ d ∧ ¬ a ∈ ex_R G) ∧ (related (imm_casdep G) y a ↔ n ∈ d ∧ a ∈ ex_R G)) ∧ (related (imm_addr G) y a ↔ n ∈ q) ∧ (related (imm_ctrl G) y a ↔ n ∈ c)) → bytes_at S i z ∧ ym_event G F z a j e" (by taut w2))
				(w4 #"∃ l ∃ d ∃ q ∃ c ((bytes_at S i z ∧ z = ym_action l d q c) ∧ l = ex_label G a ∧ ∀ n ∀ y (bytes_at F n y → ((related (imm_data G) y a ↔ n ∈ d ∧ ¬ a ∈ ex_R G) ∧ (related (imm_casdep G) y a ↔ n ∈ d ∧ a ∈ ex_R G)) ∧ (related (imm_addr G) y a ↔ n ∈ q) ∧ (related (imm_ctrl G) y a ↔ n ∈ c))) → bytes_at S i z ∧ ym_event G F z a j e" (!! eex l (!! eex d (!! eex q (!! eex c w3)))))
				(w5 #"∃ z ∃ l ∃ d ∃ q ∃ c ((bytes_at S i z ∧ z = ym_action l d q c) ∧ l = ex_label G a ∧ ∀ n ∀ y (bytes_at F n y → ((related (imm_data G) y a ↔ n ∈ d ∧ ¬ a ∈ ex_R G) ∧ (related (imm_casdep G) y a ↔ n ∈ d ∧ a ∈ ex_R G)) ∧ (related (imm_addr G) y a ↔ n ∈ q) ∧ (related (imm_ctrl G) y a ↔ n ∈ c))) → ∃ z (bytes_at S i z ∧ ym_event G F z a j e)" (!! eximi z w4))
				(by taut u w5)))
		# What an event is, from the parts of its action
		(theorem F ym_event_at ((G F M class) (z a j e k x p y set))
			#"ym_event G F z a j e → z = ym_action (pair k M) x p y → ex_kind G a = k ∧ (bytes_at F j e → ((related (imm_data G) e a ↔ j ∈ x ∧ ¬ a ∈ ex_R G) ∧ (related (imm_casdep G) e a ↔ j ∈ x ∧ a ∈ ex_R G)) ∧ (related (imm_addr G) e a ↔ j ∈ p) ∧ (related (imm_ctrl G) e a ↔ j ∈ y))"
			(proof
				(t #"z = ym_action (pair k M) x p y → z = ym_action l d q c → ym_action (pair k M) x p y = ym_action l d q c" Teqtr3)
				(p0 #"ym_action (pair k M) x p y = ym_action l d q c → pair k M = l ∧ pair x (pair p y) = pair d (pair q c)" (ym_pair_sets ym_pair_set ym_pair_set))
				(p1 #"pair x (pair p y) = pair d (pair q c) → x = d ∧ pair p y = pair q c" (ym_pair_sets ym_pair_set ym_pair_set))
				(p2 #"pair p y = pair q c → p = q ∧ y = c" pair_inj_set)
				(b0 #"pair k M = l → l = ex_label G a → ex_label G a = pair k M" (exp (mEqTrd (opsSym anr) (opsSym anl))))
				(b1 #"ex_label G a = pair k M → ex_kind G a = k" ym_pair_left)
				(c1 #"x = d → (j ∈ x ↔ j ∈ d)" (by congr))
				(c2 #"p = q → (j ∈ p ↔ j ∈ q)" (by congr))
				(c3 #"y = c → (j ∈ y ↔ j ∈ c)" (by congr))
				(f #"z = ym_action l d q c ∧ l = ex_label G a ∧ (bytes_at F j e → ((related (imm_data G) e a ↔ j ∈ d ∧ ¬ a ∈ ex_R G) ∧ (related (imm_casdep G) e a ↔ j ∈ d ∧ a ∈ ex_R G)) ∧ (related (imm_addr G) e a ↔ j ∈ q) ∧ (related (imm_ctrl G) e a ↔ j ∈ c)) → z = ym_action (pair k M) x p y → ex_kind G a = k ∧ (bytes_at F j e → ((related (imm_data G) e a ↔ j ∈ x ∧ ¬ a ∈ ex_R G) ∧ (related (imm_casdep G) e a ↔ j ∈ x ∧ a ∈ ex_R G)) ∧ (related (imm_addr G) e a ↔ j ∈ p) ∧ (related (imm_ctrl G) e a ↔ j ∈ y))"
					(by taut t p0 p1 p2 b0 b1 c1 c2 c3))
				(!! eex l (!! eex d (!! eex q (!! eex c f))))))
		(theorem F ym_excl_right ((A B class) (h v w set)) #"h = B → (pair A B = pair v w → B = w)"
			(proof
				(e #"h = B → pair A h = pair A B" (by congr))
				(t #"pair A h = pair A B → pair A B = pair v w → pair A h = pair v w" Teqtr)
				(p #"pair A h = pair v w → A = v ∧ h = w" (ym_pair_sets set_is_set set_is_set))
				(c #"h = B → h = w → B = w" Teqtr3)
				(by taut e t p c)))
		# The label of an event has the exclusiveness of its action, where that of the event is a set: `pair` is no pair of a proper class
		(theorem F ym_event_excl ((G F class) (z a j e k u r v w x p y set))
			#"ym_event G F z a j e → z = ym_action (pair k (pair u (pair r (pair v w)))) x p y → is_set (ex_excl G a) → ex_excl G a = w"
			(proof
				(t #"z = ym_action (pair k (pair u (pair r (pair v w)))) x p y → z = ym_action l d q c → ym_action (pair k (pair u (pair r (pair v w)))) x p y = ym_action l d q c" Teqtr3)
				(p0 #"ym_action (pair k (pair u (pair r (pair v w)))) x p y = ym_action l d q c → pair k (pair u (pair r (pair v w))) = l ∧ pair x (pair p y) = pair d (pair q c)" (ym_pair_sets ym_pair_set ym_pair_set))
				(b0 #"pair k (pair u (pair r (pair v w))) = l → l = ex_label G a → ex_label G a = pair k (pair u (pair r (pair v w)))" (exp (mEqTrd (opsSym anr) (opsSym anl))))
				(b1 #"ex_label G a = pair k (pair u (pair r (pair v w))) → ex_kind G a = k ∧ pair (ex_loc G a) (pair (ex_ord G a) (pair (ex_val G a) (ex_excl G a))) = pair u (pair r (pair v w))" (ym_pair_sets ym_pair_set ym_pair_set))
				(b2 #"pair (ex_loc G a) (pair (ex_ord G a) (pair (ex_val G a) (ex_excl G a))) = pair u (pair r (pair v w)) → ex_loc G a = u ∧ pair (ex_ord G a) (pair (ex_val G a) (ex_excl G a)) = pair r (pair v w)" (ym_pair_sets ym_pair_set ym_pair_set))
				(b3 #"pair (ex_ord G a) (pair (ex_val G a) (ex_excl G a)) = pair r (pair v w) → ex_ord G a = r ∧ pair (ex_val G a) (ex_excl G a) = pair v w" (ym_pair_sets ym_pair_set ym_pair_set))
				(b4 #"h = ex_excl G a → (pair (ex_val G a) (ex_excl G a) = pair v w → ex_excl G a = w)" ym_excl_right)
				(b5 #"is_set (ex_excl G a) → (pair (ex_val G a) (ex_excl G a) = pair v w → ex_excl G a = w)" (!! eex h b4))
				(f #"z = ym_action l d q c ∧ l = ex_label G a ∧ (bytes_at F j e → ((related (imm_data G) e a ↔ j ∈ d ∧ ¬ a ∈ ex_R G) ∧ (related (imm_casdep G) e a ↔ j ∈ d ∧ a ∈ ex_R G)) ∧ (related (imm_addr G) e a ↔ j ∈ q) ∧ (related (imm_ctrl G) e a ↔ j ∈ c)) → z = ym_action (pair k (pair u (pair r (pair v w)))) x p y → is_set (ex_excl G a) → ex_excl G a = w"
					(by taut t p0 b0 b1 b2 b3 b5))
				(!! eex l (!! eex d (!! eex q (!! eex c f))))))
		(theorem F ym_event_ctrl ((G F class) (z a j e set)) #"ym_event G F z a j e → bytes_at F j e → (related (imm_ctrl G) e a ↔ j ∈ ym_ctrl z)"
			(proof
				(i #"z = ym_action l d q c → ym_ctrl z = c" ym_ctrl_is)
				(g #"ym_ctrl z = c → (j ∈ ym_ctrl z ↔ j ∈ c)" (by congr))
				(f #"z = ym_action l d q c ∧ l = ex_label G a ∧ (bytes_at F j e → ((related (imm_data G) e a ↔ j ∈ d ∧ ¬ a ∈ ex_R G) ∧ (related (imm_casdep G) e a ↔ j ∈ d ∧ a ∈ ex_R G)) ∧ (related (imm_addr G) e a ↔ j ∈ q) ∧ (related (imm_ctrl G) e a ↔ j ∈ c)) → bytes_at F j e → (related (imm_ctrl G) e a ↔ j ∈ ym_ctrl z)" (by taut i g))
				(!! eex l (!! eex d (!! eex q (!! eex c f))))))
		(theorem F ym_fits_read ((G T D C S N F class) (j e set)) #"ym_deps_ok D C S N ∧ ym_fits G T S N F → bytes_at F j e → j ∈ ym_loads S → ex_kind G e = kind_read"
			(proof
				(s #"ym_deps_ok D C S N → seq_of S N seq_univ ∧ (range_class D ⊆ ym_loads S ∧ C ⊆ ym_loads S)" ym_ok_seq)
				(v #"ym_fits G T S N F → bytes_at F j e → ∃ z (bytes_at S j z ∧ ym_event G F z e j e)" (!! ym_fits_event z))
				(l #"j ∈ ym_loads S ↔ ∃ w (bytes_at S j w ∧ ym_of_kind w kind_read)" (!! ym_loads_at w))
				(u #"seq_of S N seq_univ → bytes_at S j z → bytes_at S j w → z =s w" seq_unique)
				(ue #"z = w ↔ z =s w" mSetEq)
				(ks #"is_set kind_read" ym_read_set)
				(a #"ym_event G F z e j e → z = ym_action (pair k m) x p y → ex_kind G e = k ∧ (bytes_at F j e → ((related (imm_data G) e e ↔ j ∈ x ∧ ¬ e ∈ ex_R G) ∧ (related (imm_casdep G) e e ↔ j ∈ x ∧ e ∈ ex_R G)) ∧ (related (imm_addr G) e e ↔ j ∈ p) ∧ (related (imm_ctrl G) e e ↔ j ∈ y))" ym_event_at)
				(c1 #"k = kind_read → ym_action (pair k m) x p y = ym_action (pair kind_read m) x p y" (by congr))
				(c2 #"k = kind_read → (ex_kind G e = k ↔ ex_kind G e = kind_read)" (by congr))
				(c3 #"(z = w ∧ w = ym_action (pair kind_read m) x p y) ∧ ym_action (pair k m) x p y = ym_action (pair kind_read m) x p y → z = ym_action (pair k m) x p y" (mEqTrd anll (mEqTrd anlr (opsSym anr))))
				(f #"k = kind_read → (w = ym_action (pair kind_read m) x p y → ym_event G F z e j e ∧ z = w → ex_kind G e = kind_read)" (by taut a c1 c2 c3))
				(f2 #"w = ym_action (pair kind_read m) x p y → ym_event G F z e j e ∧ z = w → ex_kind G e = kind_read" (ax_mp ks (!! eex k f)))
				(f3 #"ym_of_kind w kind_read → ym_event G F z e j e ∧ z = w → ex_kind G e = kind_read" (!! eex m (!! eex x (!! eex p (!! eex y f2)))))
				(g #"bytes_at S j w ∧ ym_of_kind w kind_read → (seq_of S N seq_univ → bytes_at S j z ∧ ym_event G F z e j e → ex_kind G e = kind_read)" (by taut u ue f3))
				(g2 #"∃ w (bytes_at S j w ∧ ym_of_kind w kind_read) → (seq_of S N seq_univ → bytes_at S j z ∧ ym_event G F z e j e → ex_kind G e = kind_read)" (!! eex w g))
				(g3 #"j ∈ ym_loads S ∧ seq_of S N seq_univ → (bytes_at S j z ∧ ym_event G F z e j e → ex_kind G e = kind_read)" (by taut l g2))
				(g4 #"j ∈ ym_loads S ∧ seq_of S N seq_univ → (∃ z (bytes_at S j z ∧ ym_event G F z e j e) → ex_kind G e = kind_read)" (!! opsElim z g3))
				(by taut s v g4)))
		# What the dependencies of the event `b` on the event `a` are. That `b` is exclusive takes a value of its exclusiveness
		(def F local ym_dep_ok ((G class) (a b set)) wff
			#"(related (imm_data G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_W G)) ∧ (related (imm_addr G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_access G)) ∧ (related (imm_ctrl G) a b → a ∈ ex_R G ∧ related (ex_po G) a b) ∧ (related (imm_casdep G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ (b ∈ ex_R G ∧ (is_set (ex_excl G b) → ex_excl G b = excl_yes))))")
		# The event `e` with the number `j` that the event `a` with the number `i` depends on
		(theorem F ym_fits_dep0 ((G F class) (z a j e k u r v w x p y set))
			#"ym_shape k w x p → a ∈ ex_E G → ym_event G F z a j e → z = ym_action (pair k (pair u (pair r (pair v w)))) x p y → bytes_at F j e → (related (imm_data G) e a → j ∈ x ∧ a ∈ ex_W G) ∧ (related (imm_addr G) e a → j ∈ p ∧ a ∈ ex_access G) ∧ (related (imm_ctrl G) e a → j ∈ y) ∧ (related (imm_casdep G) e a → j ∈ x ∧ (a ∈ ex_R G ∧ (is_set (ex_excl G a) → ex_excl G a = excl_yes)))"
			(proof
				(b1 #"ym_event G F z a j e → z = ym_action (pair k (pair u (pair r (pair v w)))) x p y → ex_kind G a = k ∧ (bytes_at F j e → ((related (imm_data G) e a ↔ j ∈ x ∧ ¬ a ∈ ex_R G) ∧ (related (imm_casdep G) e a ↔ j ∈ x ∧ a ∈ ex_R G)) ∧ (related (imm_addr G) e a ↔ j ∈ p) ∧ (related (imm_ctrl G) e a ↔ j ∈ y))" ym_event_at)
				(b2 #"ym_event G F z a j e → z = ym_action (pair k (pair u (pair r (pair v w)))) x p y → is_set (ex_excl G a) → ex_excl G a = w" ym_event_excl)
				(n1 #"x = empty_class → (j ∈ x ↔ j ∈ empty_class)" (by congr))
				(n2 #"p = empty_class → (j ∈ p ↔ j ∈ empty_class)" (by congr))
				(n3 #"¬ j ∈ empty_class" in_empty)
				(m1 #"x = empty_class → ¬ j ∈ x" (by taut n1 n3))
				(m2 #"p = empty_class → ¬ j ∈ p" (by taut n2 n3))
				(c1 #"k = kind_read → (ex_kind G a = k ↔ ex_kind G a = kind_read)" (by congr))
				(c2 #"k = kind_write → (ex_kind G a = k ↔ ex_kind G a = kind_write)" (by congr))
				(ra #"a ∈ ex_R G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_read" in_ex_R)
				(wa #"a ∈ ex_W G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_write" in_ex_W)
				(xa #"a ∈ ex_access G ↔ a ∈ ex_R G ∨ a ∈ ex_W G" in_ex_access)
				(nw #"a ∈ ex_R G → ¬ a ∈ ex_W G" ex_R_not_W)
				(ww #"w = excl_yes → (ex_excl G a = w ↔ ex_excl G a = excl_yes)" (by congr))
				(k1 #"a ∈ ex_E G ∧ ex_kind G a = k → (k = kind_read → a ∈ ex_R G) ∧ (k = kind_write → a ∈ ex_W G)" (by taut c1 c2 ra wa))
				(s1 #"ym_shape k w x p ∧ (a ∈ ex_E G ∧ ex_kind G a = k) → (j ∈ x ∧ ¬ a ∈ ex_R G → a ∈ ex_W G)" (by taut k1 m1 (ym_shape k w x p)))
				(s2 #"ym_shape k w x p ∧ (a ∈ ex_E G ∧ ex_kind G a = k) → (j ∈ p → a ∈ ex_access G)" (by taut k1 m2 xa (ym_shape k w x p)))
				(s3 #"ym_shape k w x p ∧ (a ∈ ex_E G ∧ ex_kind G a = k) → (j ∈ x ∧ a ∈ ex_R G → w = excl_yes)" (by taut k1 m1 nw (ym_shape k w x p)))
				(by taut b1 b2 s1 s2 s3 ww)))
		(theorem F ym_fits_dep ((G T D C S N F class) (i j a e set))
			#"ym_deps_ok D C S N ∧ ym_fits G T S N F → (a ∈ ex_E G ∧ e ∈ ex_E G) ∧ (bytes_at F i a ∧ bytes_at F j e) → ym_dep_ok G e a"
			(proof
				(ev #"ym_fits G T S N F → bytes_at F i a → ∃ z (bytes_at S i z ∧ ym_event G F z a j e)" (!! ym_fits_event z))
				(o #"ym_deps_ok D C S N → bytes_at S i z → ym_action_ok z (ym_before S i) C" ym_ok_action)
				(d0 #"ym_shape k w x p → a ∈ ex_E G → ym_event G F z a j e → z = ym_action (pair k (pair u (pair r (pair v w)))) x p y → bytes_at F j e → (related (imm_data G) e a → j ∈ x ∧ a ∈ ex_W G) ∧ (related (imm_addr G) e a → j ∈ p ∧ a ∈ ex_access G) ∧ (related (imm_ctrl G) e a → j ∈ y) ∧ (related (imm_casdep G) e a → j ∈ x ∧ (a ∈ ex_R G ∧ (is_set (ex_excl G a) → ex_excl G a = excl_yes)))" ym_fits_dep0)
				(s1 #"x ⊆ ym_before S i → j ∈ x → j ∈ ym_before S i" sub_mem)
				(s2 #"p ⊆ ym_before S i → j ∈ p → j ∈ ym_before S i" sub_mem)
				(s3 #"y ⊆ ym_before S i → j ∈ y → j ∈ ym_before S i" sub_mem)
				(bw #"j ∈ ym_before S i ↔ j ∈ ym_loads S ∧ paLT j i" ym_before_at)
				(rd #"ym_deps_ok D C S N ∧ ym_fits G T S N F → bytes_at F j e → j ∈ ym_loads S → ex_kind G e = kind_read" ym_fits_read)
				(po #"ym_fits G T S N F → bytes_at F j e ∧ bytes_at F i a → (paLT j i ↔ related (ex_po G) e a)" ym_fits_po)
				(re #"e ∈ ex_R G ↔ e ∈ ex_E G ∧ ex_kind G e = kind_read" in_ex_R)
				(t #"(ym_deps_ok D C S N ∧ ym_fits G T S N F) ∧ (e ∈ ex_E G ∧ (bytes_at F i a ∧ bytes_at F j e)) → (j ∈ ym_before S i → e ∈ ex_R G ∧ related (ex_po G) e a)" (by taut bw rd po re))
				(f0 #"(x ⊆ ym_before S i ∧ p ⊆ ym_before S i) ∧ (y ⊆ ym_before S i ∧ y ⊆ C) → (j ∈ ym_before S i → e ∈ ex_R G ∧ related (ex_po G) e a) → (j ∈ x → e ∈ ex_R G ∧ related (ex_po G) e a) ∧ (j ∈ p → e ∈ ex_R G ∧ related (ex_po G) e a) ∧ (j ∈ y → e ∈ ex_R G ∧ related (ex_po G) e a)" (by taut s1 s2 s3))
				(f1 #"(j ∈ x → e ∈ ex_R G ∧ related (ex_po G) e a) ∧ (j ∈ p → e ∈ ex_R G ∧ related (ex_po G) e a) ∧ (j ∈ y → e ∈ ex_R G ∧ related (ex_po G) e a) → (related (imm_data G) e a → j ∈ x ∧ a ∈ ex_W G) ∧ (related (imm_addr G) e a → j ∈ p ∧ a ∈ ex_access G) ∧ (related (imm_ctrl G) e a → j ∈ y) ∧ (related (imm_casdep G) e a → j ∈ x ∧ (a ∈ ex_R G ∧ (is_set (ex_excl G a) → ex_excl G a = excl_yes))) → ym_dep_ok G e a" (by taut (ym_dep_ok G e a)))
				(f #"z = ym_action (pair k (pair u (pair r (pair v w)))) x p y ∧ ym_shape k w x p ∧ ((x ⊆ ym_before S i ∧ p ⊆ ym_before S i) ∧ (y ⊆ ym_before S i ∧ y ⊆ C)) → (a ∈ ex_E G ∧ bytes_at F j e) ∧ ym_event G F z a j e → (j ∈ ym_before S i → e ∈ ex_R G ∧ related (ex_po G) e a) → ym_dep_ok G e a" (by taut d0 f0 f1))
				(g #"ym_action_ok z (ym_before S i) C → (a ∈ ex_E G ∧ bytes_at F j e) ∧ ym_event G F z a j e → (j ∈ ym_before S i → e ∈ ex_R G ∧ related (ex_po G) e a) → ym_dep_ok G e a" (!! ym_action_ok_use k u r v w x p y f))
				(h #"(ym_deps_ok D C S N ∧ ym_fits G T S N F) ∧ ((a ∈ ex_E G ∧ e ∈ ex_E G) ∧ (bytes_at F i a ∧ bytes_at F j e)) → (bytes_at S i z ∧ ym_event G F z a j e → ym_dep_ok G e a)" (by taut o g t))
				(h2 #"(ym_deps_ok D C S N ∧ ym_fits G T S N F) ∧ ((a ∈ ex_E G ∧ e ∈ ex_E G) ∧ (bytes_at F i a ∧ bytes_at F j e)) → (∃ z (bytes_at S i z ∧ ym_event G F z a j e) → ym_dep_ok G e a)" (!! opsElim z h))
				(by taut ev h2)))
		(theorem F ym_fits_events ((G T D C S N F class) (a b set)) #"ym_deps_ok D C S N ∧ ym_fits G T S N F → a ∈ ex_thread G T ∧ b ∈ ex_thread G T → ym_dep_ok G a b"
			(proof
				(na #"ym_fits G T S N F → a ∈ ex_thread G T → ∃ j bytes_at F j a" (!! ym_fits_number j))
				(nb #"ym_fits G T S N F → b ∈ ex_thread G T → ∃ i bytes_at F i b" (!! ym_fits_number i))
				(d #"ym_deps_ok D C S N ∧ ym_fits G T S N F → (b ∈ ex_E G ∧ a ∈ ex_E G) ∧ (bytes_at F i b ∧ bytes_at F j a) → ym_dep_ok G a b" ym_fits_dep)
				(ta #"a ∈ ex_thread G T ↔ a ∈ ex_E G ∧ ex_tid G a = T" in_ex_thread)
				(tb #"b ∈ ex_thread G T ↔ b ∈ ex_E G ∧ ex_tid G b = T" in_ex_thread)
				(f #"((ym_deps_ok D C S N ∧ ym_fits G T S N F) ∧ (a ∈ ex_thread G T ∧ b ∈ ex_thread G T)) ∧ bytes_at F i b → (bytes_at F j a → ym_dep_ok G a b)" (by taut d ta tb))
				(g #"((ym_deps_ok D C S N ∧ ym_fits G T S N F) ∧ (a ∈ ex_thread G T ∧ b ∈ ex_thread G T)) ∧ bytes_at F i b → (∃ j bytes_at F j a → ym_dep_ok G a b)" (!! opsElim j f))
				(h #"(ym_deps_ok D C S N ∧ ym_fits G T S N F) ∧ (a ∈ ex_thread G T ∧ b ∈ ex_thread G T) → (bytes_at F i b → ym_dep_ok G a b)" (by taut na g))
				(k #"(ym_deps_ok D C S N ∧ ym_fits G T S N F) ∧ (a ∈ ex_thread G T ∧ b ∈ ex_thread G T) → (∃ i bytes_at F i b → ym_dep_ok G a b)" (!! opsElim i h))
				(by taut nb k)))
		(theorem F pub ym_fits_data ((G T D C S N F class) (a b set)) #"ym_deps_ok D C S N ∧ ym_fits G T S N F → a ∈ ex_thread G T ∧ b ∈ ex_thread G T → related (imm_data G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_W G)"
			(proof
				(e #"ym_deps_ok D C S N ∧ ym_fits G T S N F → a ∈ ex_thread G T ∧ b ∈ ex_thread G T → ym_dep_ok G a b" ym_fits_events)
				(by taut e (ym_dep_ok G a b))))
		(theorem F pub ym_fits_addr ((G T D C S N F class) (a b set)) #"ym_deps_ok D C S N ∧ ym_fits G T S N F → a ∈ ex_thread G T ∧ b ∈ ex_thread G T → related (imm_addr G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_access G)"
			(proof
				(e #"ym_deps_ok D C S N ∧ ym_fits G T S N F → a ∈ ex_thread G T ∧ b ∈ ex_thread G T → ym_dep_ok G a b" ym_fits_events)
				(by taut e (ym_dep_ok G a b))))
		(theorem F ym_excl_set ((G T class) (b set)) #"wf_labels G → b ∈ ex_thread G T → is_set (ex_excl G b)"
			(proof
				(w #"wf_labels G → label_on G (ex_tids G) ∧ label_on G (ex_kinds G) ∧ label_on G (ex_locs G) ∧ label_on G (ex_ords G) ∧ label_on G (ex_vals G) ∧ label_on G (ex_excls G)" Lid)
				(l #"label_on G (ex_excls G) → function_on (ex_E G) (ex_excls G) ∧ domain_in (ex_E G) (ex_excls G)" Lid)
				(f #"function_on (ex_E G) (ex_excls G) → b ∈ ex_E G → value_defined (ex_excls G) b" function_on_at)
				(s #"value_defined (ex_excls G) b → is_set (ex_excl G b)" value_is_set)
				(t #"b ∈ ex_thread G T ↔ b ∈ ex_E G ∧ ex_tid G b = T" in_ex_thread)
				(by taut w l f s t)))
		(theorem F pub ym_fits_casdep ((G T D C S N F class) (a b set)) #"wf_labels G → ym_deps_ok D C S N ∧ ym_fits G T S N F → a ∈ ex_thread G T ∧ b ∈ ex_thread G T → related (imm_casdep G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_Rex G)"
			(proof
				(e #"ym_deps_ok D C S N ∧ ym_fits G T S N F → a ∈ ex_thread G T ∧ b ∈ ex_thread G T → ym_dep_ok G a b" ym_fits_events)
				(s #"wf_labels G → b ∈ ex_thread G T → is_set (ex_excl G b)" ym_excl_set)
				(x #"b ∈ ex_Rex G ↔ b ∈ ex_R G ∧ ex_excl G b = excl_yes" in_ex_Rex)
				(by taut e s x (ym_dep_ok G a b))))
		(theorem F pub ym_fits_ctrl ((G T D C S N F class) (a b set)) #"ym_deps_ok D C S N ∧ ym_fits G T S N F → a ∈ ex_thread G T ∧ b ∈ ex_thread G T → related (imm_ctrl G) a b → a ∈ ex_R G ∧ related (ex_po G) a b"
			(proof
				(e #"ym_deps_ok D C S N ∧ ym_fits G T S N F → a ∈ ex_thread G T ∧ b ∈ ex_thread G T → ym_dep_ok G a b" ym_fits_events)
				(by taut e (ym_dep_ok G a b))))
		(theorem F ym_fits_later ((G T D C S N F class) (h i j a b e set))
			#"ym_deps_ok D C S N ∧ ym_fits G T S N F → (bytes_at F h a ∧ bytes_at F i b ∧ bytes_at F j e) ∧ (related (imm_ctrl G) a b ∧ related (ex_po G) b e) → related (imm_ctrl G) a e"
			(proof
				(v1 #"ym_fits G T S N F → bytes_at F i b → ∃ y (bytes_at S i y ∧ ym_event G F y b h a)" (!! ym_fits_event y))
				(v2 #"ym_fits G T S N F → bytes_at F j e → ∃ z (bytes_at S j z ∧ ym_event G F z e h a)" (!! ym_fits_event z))
				(q #"ym_fits G T S N F → bytes_at F i b ∧ bytes_at F j e → (paLT i j ↔ related (ex_po G) b e)" ym_fits_po)
				(c1 #"ym_event G F y b h a → bytes_at F h a → (related (imm_ctrl G) a b ↔ h ∈ ym_ctrl y)" ym_event_ctrl)
				(c2 #"ym_event G F z e h a → bytes_at F h a → (related (imm_ctrl G) a e ↔ h ∈ ym_ctrl z)" ym_event_ctrl)
				(o #"ym_deps_ok D C S N → bytes_at S i y ∧ bytes_at S j z ∧ paLT i j → ym_ctrl y ⊆ ym_ctrl z" ym_ok_ctrl)
				(m #"ym_ctrl y ⊆ ym_ctrl z → h ∈ ym_ctrl y → h ∈ ym_ctrl z" sub_mem)
				(f #"(ym_deps_ok D C S N ∧ ym_fits G T S N F) ∧ ((bytes_at F h a ∧ bytes_at F i b ∧ bytes_at F j e) ∧ (related (imm_ctrl G) a b ∧ related (ex_po G) b e)) → (bytes_at S i y ∧ ym_event G F y b h a → bytes_at S j z ∧ ym_event G F z e h a → related (imm_ctrl G) a e)" (by taut q c1 c2 o m))
				(g #"((ym_deps_ok D C S N ∧ ym_fits G T S N F) ∧ ((bytes_at F h a ∧ bytes_at F i b ∧ bytes_at F j e) ∧ (related (imm_ctrl G) a b ∧ related (ex_po G) b e))) ∧ (bytes_at S i y ∧ ym_event G F y b h a) → (∃ z (bytes_at S j z ∧ ym_event G F z e h a) → related (imm_ctrl G) a e)" (!! opsElim z (imp f)))
				(k #"(ym_deps_ok D C S N ∧ ym_fits G T S N F) ∧ ((bytes_at F h a ∧ bytes_at F i b ∧ bytes_at F j e) ∧ (related (imm_ctrl G) a b ∧ related (ex_po G) b e)) → (bytes_at S i y ∧ ym_event G F y b h a → related (imm_ctrl G) a e)" (by taut v2 g))
				(l #"(ym_deps_ok D C S N ∧ ym_fits G T S N F) ∧ ((bytes_at F h a ∧ bytes_at F i b ∧ bytes_at F j e) ∧ (related (imm_ctrl G) a b ∧ related (ex_po G) b e)) → (∃ y (bytes_at S i y ∧ ym_event G F y b h a) → related (imm_ctrl G) a e)" (!! opsElim y k))
				(by taut v1 l)))
		(theorem F pub ym_fits_ctrl_po ((G T D C S N F class) (a b e set))
			#"ym_deps_ok D C S N ∧ ym_fits G T S N F → a ∈ ex_thread G T ∧ b ∈ ex_thread G T ∧ e ∈ ex_thread G T → related (imm_ctrl G) a b ∧ related (ex_po G) b e → related (imm_ctrl G) a e"
			(proof
				(na #"ym_fits G T S N F → a ∈ ex_thread G T → ∃ h bytes_at F h a" (!! ym_fits_number h))
				(nb #"ym_fits G T S N F → b ∈ ex_thread G T → ∃ i bytes_at F i b" (!! ym_fits_number i))
				(ne #"ym_fits G T S N F → e ∈ ex_thread G T → ∃ j bytes_at F j e" (!! ym_fits_number j))
				(d #"ym_deps_ok D C S N ∧ ym_fits G T S N F → (bytes_at F h a ∧ bytes_at F i b ∧ bytes_at F j e) ∧ (related (imm_ctrl G) a b ∧ related (ex_po G) b e) → related (imm_ctrl G) a e" ym_fits_later)
				(f1 #"(((ym_deps_ok D C S N ∧ ym_fits G T S N F) ∧ (related (imm_ctrl G) a b ∧ related (ex_po G) b e)) ∧ bytes_at F h a) ∧ bytes_at F i b → (bytes_at F j e → related (imm_ctrl G) a e)" (by taut d))
				(f2 #"(((ym_deps_ok D C S N ∧ ym_fits G T S N F) ∧ (related (imm_ctrl G) a b ∧ related (ex_po G) b e)) ∧ bytes_at F h a) ∧ bytes_at F i b → (∃ j bytes_at F j e → related (imm_ctrl G) a e)" (!! opsElim j f1))
				(f3 #"(((ym_deps_ok D C S N ∧ ym_fits G T S N F) ∧ (related (imm_ctrl G) a b ∧ related (ex_po G) b e)) ∧ ∃ j bytes_at F j e) ∧ bytes_at F h a → (bytes_at F i b → related (imm_ctrl G) a e)" (by taut f2))
				(f4 #"(((ym_deps_ok D C S N ∧ ym_fits G T S N F) ∧ (related (imm_ctrl G) a b ∧ related (ex_po G) b e)) ∧ ∃ j bytes_at F j e) ∧ bytes_at F h a → (∃ i bytes_at F i b → related (imm_ctrl G) a e)" (!! opsElim i f3))
				(f5 #"(((ym_deps_ok D C S N ∧ ym_fits G T S N F) ∧ (related (imm_ctrl G) a b ∧ related (ex_po G) b e)) ∧ ∃ j bytes_at F j e) ∧ ∃ i bytes_at F i b → (bytes_at F h a → related (imm_ctrl G) a e)" (by taut f4))
				(f6 #"(((ym_deps_ok D C S N ∧ ym_fits G T S N F) ∧ (related (imm_ctrl G) a b ∧ related (ex_po G) b e)) ∧ ∃ j bytes_at F j e) ∧ ∃ i bytes_at F i b → (∃ h bytes_at F h a → related (imm_ctrl G) a e)" (!! opsElim h f5))
				(by taut na nb ne f6)))
		(theorem F ym_fits_wf ((G T D C S N F class)) #"wf_labels G ∧ (ym_deps_ok D C S N ∧ ym_fits G T S N F) → ym_wf_deps G T"
			(proof
				(e #"ym_deps_ok D C S N ∧ ym_fits G T S N F → a ∈ ex_thread G T ∧ b ∈ ex_thread G T → ym_dep_ok G a b" ym_fits_events)
				(s #"wf_labels G → ym_deps_ok D C S N ∧ ym_fits G T S N F → a ∈ ex_thread G T ∧ b ∈ ex_thread G T → related (imm_casdep G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_Rex G)" ym_fits_casdep)
				(w #"wf_labels G ∧ (ym_deps_ok D C S N ∧ ym_fits G T S N F) → (a ∈ ex_thread G T ∧ b ∈ ex_thread G T → (related (imm_data G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_W G)) ∧ (related (imm_addr G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_access G)) ∧ (related (imm_ctrl G) a b → a ∈ ex_R G ∧ related (ex_po G) a b) ∧ (related (imm_casdep G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_Rex G)))" (by taut e s (ym_dep_ok G a b)))
				(p #"ym_deps_ok D C S N ∧ ym_fits G T S N F → a ∈ ex_thread G T ∧ b ∈ ex_thread G T ∧ i ∈ ex_thread G T → related (imm_ctrl G) a b ∧ related (ex_po G) b i → related (imm_ctrl G) a i" ym_fits_ctrl_po)
				(q #"wf_labels G ∧ (ym_deps_ok D C S N ∧ ym_fits G T S N F) → ((a ∈ ex_thread G T ∧ b ∈ ex_thread G T ∧ i ∈ ex_thread G T) ∧ (related (imm_ctrl G) a b ∧ related (ex_po G) b i) → related (imm_ctrl G) a i)" (by taut p))
				(iand (!! iald a (!! iald b w)) (!! iald a (!! iald b (!! iald i q))))))
		(theorem F pub ym_thread_wf_deps ((P L M G T B class) (s set)) #"wf_labels G → ym_thread_at P L M G T B s → ym_wf_deps G T"
			(proof
				(h #"ym_thread_at P L M G T B s → ym_at P L M B s ∧ ∃ g ∃ d ∃ c ∃ e ∃ w ∃ n ∃ k ∃ f (s = ym_state g d c e w n k ∧ ym_fits G T w n f)" Lid)
				(i #"ym_at P L M B s → ym_inv s" ym_at_deps)
				(j #"ym_inv s → s = ym_state g d c e w n k → ym_deps_ok d c w n" ym_inv_at)
				(m #"wf_labels G ∧ (ym_deps_ok d c w n ∧ ym_fits G T w n f) → ym_wf_deps G T" ym_fits_wf)
				(o #"wf_labels G ∧ ym_inv s → (s = ym_state g d c e w n k ∧ ym_fits G T w n f → ym_wf_deps G T)" (by taut j m))
				(r #"wf_labels G ∧ ym_inv s → (∃ g ∃ d ∃ c ∃ e ∃ w ∃ n ∃ k ∃ f (s = ym_state g d c e w n k ∧ ym_fits G T w n f) → ym_wf_deps G T)" (!! opsElim g (!! opsElim d (!! opsElim c (!! opsElim e (!! opsElim w (!! opsElim n (!! opsElim k (!! opsElim f o)))))))))
				(by taut h i r)))
		# The graphs of runs
		(theorem F ym_thread_total ((G class) (a c set)) #"ex_wf G → (c ∈ ex_E G ∧ ¬ c ∈ ex_init G) ∧ (a ∈ ex_E G ∧ ex_tid G a = ex_tid G c) → a = c ∨ related (ex_po G) a c ∨ related (ex_po G) c a"
			(proof
				(o #"ex_wf G → ¬ t = tid_init → total_on (ex_thread G t) (ex_po G)" ex_po_total)
				(l #"total_on (ex_thread G t) (ex_po G) → a ∈ ex_thread G t ∧ c ∈ ex_thread G t ∧ ¬ a = c → related (ex_po G) a c ∨ related (ex_po G) c a" total_on_at)
				(ta #"a ∈ ex_thread G t ↔ a ∈ ex_E G ∧ ex_tid G a = t" in_ex_thread)
				(tc #"c ∈ ex_thread G t ↔ c ∈ ex_E G ∧ ex_tid G c = t" in_ex_thread)
				(i #"c ∈ ex_init G ↔ c ∈ ex_E G ∧ ex_tid G c = tid_init" in_ex_init)
				(q1 #"t = ex_tid G c → (ex_tid G a = t ↔ ex_tid G a = ex_tid G c)" (by congr))
				(q2 #"t = ex_tid G c → ex_tid G c = t" Teqcom)
				(q3 #"t = ex_tid G c → t = tid_init → ex_tid G c = tid_init" Teqtr3)
				(k #"t = ex_tid G c → ex_wf G → (c ∈ ex_E G ∧ ¬ c ∈ ex_init G) ∧ (a ∈ ex_E G ∧ ex_tid G a = ex_tid G c) → a = c ∨ related (ex_po G) a c ∨ related (ex_po G) c a" (by taut o l ta tc i q1 q2 q3))
				(k2 #"is_set (ex_tid G c) → ex_wf G → (c ∈ ex_E G ∧ ¬ c ∈ ex_init G) ∧ (a ∈ ex_E G ∧ ex_tid G a = ex_tid G c) → a = c ∨ related (ex_po G) a c ∨ related (ex_po G) c a" (!! eex t k))
				(w #"wf_labels G → label_on G (ex_tids G) ∧ label_on G (ex_kinds G) ∧ label_on G (ex_locs G) ∧ label_on G (ex_ords G) ∧ label_on G (ex_vals G) ∧ label_on G (ex_excls G)" Lid)
				(m #"label_on G (ex_tids G) → function_on (ex_E G) (ex_tids G) ∧ domain_in (ex_E G) (ex_tids G)" Lid)
				(f #"function_on (ex_E G) (ex_tids G) → c ∈ ex_E G → value_defined (ex_tids G) c" function_on_at)
				(s #"value_defined (ex_tids G) c → is_set (ex_tid G c)" value_is_set)
				(z #"ex_wf G → wf_labels G" ex_labels)
				(d #"ex_wf G → c ∈ ex_E G → is_set (ex_tid G c)" (by taut w m f s z))
				(by taut k2 d)))
		# What the memory and the calls of a graph map
		(define F (congr-lemmas F '((ym_ever 2 #false))))
		(theorem F ym_ever_at ((G M class) (a v set) (bound x set)) #"pair a v ∈ ym_ever G M ↔ pair a v ∈ M ∨ (v = mz ∧ ¬ value_defined M a ∧ ∃ x ym_maps G a x)"
			(proof
				(c #"b = a ∧ w = v → (w = mz ∧ ¬ value_defined M b ∧ ∃ x ym_maps G b x ↔ v = mz ∧ ¬ value_defined M a ∧ ∃ x ym_maps G a x)" (by subst))
				(l #"pair a v ∈ relationClass b w (w = mz ∧ ¬ value_defined M b ∧ ∃ x ym_maps G b x) ↔ v = mz ∧ ¬ value_defined M a ∧ ∃ x ym_maps G a x" (!! ym_rel_class b w c))
				(u #"p ∈ union_class M (relationClass b w (w = mz ∧ ¬ value_defined M b ∧ ∃ x ym_maps G b x)) ↔ p ∈ M ∨ p ∈ relationClass b w (w = mz ∧ ¬ value_defined M b ∧ ∃ x ym_maps G b x)" in_union)
				(u2 #"p ∈ ym_ever G M ↔ p ∈ M ∨ p ∈ relationClass b w (w = mz ∧ ¬ value_defined M b ∧ ∃ x ym_maps G b x)" u)
				(c1 #"p = pair a v → (p ∈ ym_ever G M ↔ pair a v ∈ ym_ever G M)" (by congr))
				(c2 #"p = pair a v → (p ∈ M ↔ pair a v ∈ M)" (by congr))
				(c3 #"p = pair a v → (p ∈ relationClass b w (w = mz ∧ ¬ value_defined M b ∧ ∃ x ym_maps G b x) ↔ pair a v ∈ relationClass b w (w = mz ∧ ¬ value_defined M b ∧ ∃ x ym_maps G b x))" (by congr))
				(k #"p = pair a v → (pair a v ∈ ym_ever G M ↔ pair a v ∈ M ∨ (v = mz ∧ ¬ value_defined M a ∧ ∃ x ym_maps G a x))" (by taut l u2 c1 c2 c3))
				(ax_mp ym_pair_set (!! eex p k))))
		(theorem F pub ym_ever_defined ((G M class) (a set)) #"value_defined M a → value_defined (ym_ever G M) a"
			(proof
				(d #"value_defined M a → ∃ y ∀ u (pair a u ∈ M ↔ u =s y)" Lid)
				(m #"pair a v ∈ ym_ever G M ↔ pair a v ∈ M ∨ (v = mz ∧ ¬ value_defined M a ∧ ∃ x ym_maps G a x)" (!! ym_ever_at x))
				(i0 #"∀ u (pair a u ∈ M ↔ u =s y) → ∀ u (pair a u ∈ M ↔ u =s y)" Lid)
				(i #"∀ u (pair a u ∈ M ↔ u =s y) → (pair a v ∈ M ↔ v =s y)" (by inst i0 v))
				(k #"value_defined M a ∧ ∀ u (pair a u ∈ M ↔ u =s y) → (pair a v ∈ ym_ever G M ↔ v =s y)" (by taut m i))
				(k1 #"value_defined M a ∧ ∀ u (pair a u ∈ M ↔ u =s y) → ∀ v (pair a v ∈ ym_ever G M ↔ v =s y)" (!! iald v k))
				(k2 #"value_defined M a → ∃ y ∀ u (pair a u ∈ M ↔ u =s y) → ∃ y ∀ v (pair a v ∈ ym_ever G M ↔ v =s y)" (!! eximd y (exp k1)))
				(r #"∃ y ∀ v (pair a v ∈ ym_ever G M ↔ v =s y) → value_defined (ym_ever G M) a" Lid)
				(by taut d k2 r)))
		(theorem F pub ym_ever_mapped ((G M P K class)) #"pNat P ∧ ym_mapped M P K → ym_mapped (ym_ever G M) P K"
			(proof
				(h #"ym_mapped M P K → word_below K i → value_defined M (pAdd P i)" (by inst (ym_mapped M P K) i))
				(d #"value_defined M a → value_defined (ym_ever G M) a" ym_ever_defined)
				(c1 #"a = pAdd P i → (value_defined M a ↔ value_defined M (pAdd P i))" (by congr))
				(c2 #"a = pAdd P i → (value_defined (ym_ever G M) a ↔ value_defined (ym_ever G M) (pAdd P i))" (by congr))
				(k #"a = pAdd P i → value_defined M (pAdd P i) → value_defined (ym_ever G M) (pAdd P i)" (by taut d c1 c2))
				(k0 #"finiteNat a ∧ a = pAdd P i → value_defined M (pAdd P i) → value_defined (ym_ever G M) (pAdd P i)" (by taut k))
				(k1 #"∃ a (finiteNat a ∧ a = pAdd P i) → value_defined M (pAdd P i) → value_defined (ym_ever G M) (pAdd P i)" (!! eex a k0))
				(k3 #"pNat (pAdd P i) → value_defined M (pAdd P i) → value_defined (ym_ever G M) (pAdd P i)" k1)
				(b #"word_below K i → finiteNat i ∧ paLT i K" Lid)
				(n #"finiteNat i → pNat i" indNatCv)
				(s #"pNat P ∧ pNat i → pNat (pAdd P i)" (sylc pAddNat anl anr))
				(k2 #"pNat P ∧ ym_mapped M P K → (word_below K i → value_defined (ym_ever G M) (pAdd P i))" (by taut h k3 b n s))
				(!! iald i k2)))
		(theorem F pub ym_ever_same ((G M class) (bound x set)) #"∀ x (x ∈ ex_W G → ¬ ex_loc G x = ym_space) → ym_ever G M = M"
			(proof
				(i0 #"∀ x (x ∈ ex_W G → ¬ ex_loc G x = ym_space) → ∀ x (x ∈ ex_W G → ¬ ex_loc G x = ym_space)" Lid)
				(i #"∀ x (x ∈ ex_W G → ¬ ex_loc G x = ym_space) → (z ∈ ex_W G → ¬ ex_loc G z = ym_space)" (by inst i0 z))
				(n1 #"ym_maps G b z → ¬ ∀ x (x ∈ ex_W G → ¬ ex_loc G x = ym_space)" (by taut i (ym_maps G b z)))
				(n2 #"∃ z ym_maps G b z → ¬ ∀ x (x ∈ ex_W G → ¬ ex_loc G x = ym_space)" (!! eex z n1))
				(m #"pair b w ∈ ym_ever G M ↔ pair b w ∈ M ∨ (w = mz ∧ ¬ value_defined M b ∧ ∃ z ym_maps G b z)" (!! ym_ever_at z))
				(l #"pair b w ∈ relationClass b1 w1 (w1 = mz ∧ ¬ value_defined M b1 ∧ ∃ z ym_maps G b1 z) ↔ w = mz ∧ ¬ value_defined M b ∧ ∃ z ym_maps G b z" (!! ym_rel_class b1 w1 (by subst)))
				(e #"zOp b w s → s = pair b w" (bi1i pair_op))
				(c #"s = pair b w → (s ∈ relationClass b1 w1 (w1 = mz ∧ ¬ value_defined M b1 ∧ ∃ z ym_maps G b1 z) ↔ pair b w ∈ relationClass b1 w1 (w1 = mz ∧ ¬ value_defined M b1 ∧ ∃ z ym_maps G b1 z))" (by congr))
				(k #"zOp b w s → s ∈ relationClass b1 w1 (w1 = mz ∧ ¬ value_defined M b1 ∧ ∃ z ym_maps G b1 z) → ¬ ∀ x (x ∈ ex_W G → ¬ ex_loc G x = ym_space)" (by taut n2 l e c))
				(k2 #"∃ b ∃ w zOp b w s → s ∈ relationClass b1 w1 (w1 = mz ∧ ¬ value_defined M b1 ∧ ∃ z ym_maps G b1 z) → ¬ ∀ x (x ∈ ex_W G → ¬ ex_loc G x = ym_space)" (!! eex b (!! eex w k)))
				(q #"s ∈ relationClass b1 w1 (w1 = mz ∧ ¬ value_defined M b1 ∧ ∃ z ym_maps G b1 z) ↔ s ∈_class relationClass b1 w1 (w1 = mz ∧ ¬ value_defined M b1 ∧ ∃ z ym_maps G b1 z)" set_mem)
				(o #"s ∈_class relationClass b1 w1 (w1 = mz ∧ ¬ value_defined M b1 ∧ ∃ z ym_maps G b1 z) → ∃ b1 ∃ w1 zOp b1 w1 s" bytes_cleanRel)
				(o0 #"zOp b1 w1 s → zOp b1 w1 s" Lid)
				(o1 #"zOp b1 w1 s → ∃ b ∃ w zOp b w s" (by exi o0 b1 w1))
				(o2 #"∃ b1 ∃ w1 zOp b1 w1 s → ∃ b ∃ w zOp b w s" (!! eex b1 (!! eex w1 o1)))
				(u #"s ∈ union_class M (relationClass b1 w1 (w1 = mz ∧ ¬ value_defined M b1 ∧ ∃ z ym_maps G b1 z)) ↔ s ∈ M ∨ s ∈ relationClass b1 w1 (w1 = mz ∧ ¬ value_defined M b1 ∧ ∃ z ym_maps G b1 z)" in_union)
				(u2 #"s ∈ ym_ever G M ↔ s ∈ M ∨ s ∈ relationClass b1 w1 (w1 = mz ∧ ¬ value_defined M b1 ∧ ∃ z ym_maps G b1 z)" u)
				(k3 #"∀ x (x ∈ ex_W G → ¬ ex_loc G x = ym_space) → (s ∈ ym_ever G M ↔ s ∈ M)" (by taut u2 q o o2 k2))
				(!! eq_of_mem s k3)))
		(theorem F pub ym_runs_wf ((P L T M G class)) #"ym_runs P L T M G → imm_wf G ∧ raw_consistent G"
			(proof
				(h #"ym_runs P L T M G → (raw_consistent G ∧ ym_init G M) ∧ ym_no_strong G ∧ ∀ t (¬ t = tid_init ∧ (∃ x x ∈ ex_thread G t) → ∃ b pair t b ∈ T) ∧ ∀ t ∀ b (pair t b ∈ T → ¬ t = tid_init ∧ ∃ s ym_thread_at P L (ym_ever G M) G t b s)" Lid)
				(c #"raw_consistent G → imm_consistent G" raw_consistent_imm)
				(w #"imm_consistent G → imm_wf G" imm_consistent_wf)
				(by taut h c w)))
		(theorem F ym_not_between ((R class) (a b c set)) #"related (immediate R) a b → ¬ (related R a c ∧ related R c b)"
			(proof
				(i #"related (immediate R) a b ↔ related R a b ∧ ¬ ∃ z (related R a z ∧ related R z b)" (!! related_immediate z))
				(e0 #"related R a c ∧ related R c b → related R a c ∧ related R c b" Lid)
				(e #"related R a c ∧ related R c b → ∃ z (related R a z ∧ related R z b)" (by exi e0 c))
				(by taut i e)))
		# 2 events right before 1, the 1st of which is a load
		(theorem F ym_before_once ((G class) (a b c set))
			#"ex_wf G → c ∈ ex_R G ∧ (related (immediate (ex_po G)) c b ∧ related (immediate (ex_po G)) a b) → a = c"
			(proof
				(sa #"related (immediate (ex_po G)) a b → ¬ (related (ex_po G) a c ∧ related (ex_po G) c b)" ym_not_between)
				(sc #"related (immediate (ex_po G)) c b → ¬ (related (ex_po G) c a ∧ related (ex_po G) a b)" ym_not_between)
				(ia #"related (immediate (ex_po G)) a b ↔ related (ex_po G) a b ∧ ¬ ∃ z (related (ex_po G) a z ∧ related (ex_po G) z b)" (!! related_immediate z))
				(ic #"related (immediate (ex_po G)) c b ↔ related (ex_po G) c b ∧ ¬ ∃ z (related (ex_po G) c z ∧ related (ex_po G) z b)" (!! related_immediate z))
				(ta #"ex_wf G → related (ex_po G) a b → (a ∈ ex_init G ∧ ¬ b ∈ ex_init G) ∨ ex_tid G a = ex_tid G b" ex_po_tid)
				(tc #"ex_wf G → related (ex_po G) c b → (c ∈ ex_init G ∧ ¬ b ∈ ex_init G) ∨ ex_tid G c = ex_tid G b" ex_po_tid)
				(o #"ex_wf G → strict_order (ex_E G) (ex_po G)" ex_po_order)
				(ea #"strict_order (ex_E G) (ex_po G) → related (ex_po G) a b → a ∈ ex_E G ∧ b ∈ ex_E G" strict_order_on)
				(iw #"ex_wf G → ex_init G ⊆ ex_W G" ex_init_write)
				(is #"ex_init G ⊆ ex_W G → c ∈ ex_init G → c ∈ ex_W G" sub_mem)
				(nw #"c ∈ ex_R G → ¬ c ∈ ex_W G" ex_R_not_W)
				(ec #"c ∈ ex_R G ↔ c ∈ ex_E G ∧ ex_kind G c = kind_read" in_ex_R)
				(n #"ex_wf G → c ∈ ex_R G → ¬ c ∈ ex_init G" (by taut iw is nw))
				(p #"ex_wf G → a ∈ ex_init G ∧ c ∈ ex_E G ∧ ¬ c ∈ ex_init G → related (ex_po G) a c" ex_po_init)
				(eq #"ex_tid G a = ex_tid G b → ex_tid G c = ex_tid G b → ex_tid G a = ex_tid G c" (exp (mEqTrd anl (opsSym anr))))
				(tt #"ex_wf G → (c ∈ ex_E G ∧ ¬ c ∈ ex_init G) ∧ (a ∈ ex_E G ∧ ex_tid G a = ex_tid G c) → a = c ∨ related (ex_po G) a c ∨ related (ex_po G) c a" ym_thread_total)
				(k0 #"ex_wf G → c ∈ ex_R G ∧ (related (ex_po G) c b ∧ related (ex_po G) a b) → related (ex_po G) a c ∨ (a ∈ ex_E G ∧ ex_tid G a = ex_tid G c)" (by taut ta tc n p eq o ea ec))
				(k1 #"ex_wf G → c ∈ ex_R G ∧ (related (ex_po G) c b ∧ related (ex_po G) a b) → a = c ∨ related (ex_po G) a c ∨ related (ex_po G) c a" (by taut k0 tt n ec))
				(by taut k1 sa sc ia ic)))
		(theorem F pub ym_runs_rmw ((P L T M G class) (a b set)) #"ym_runs P L T M G → (related (ex_rmw G) a b ↔ b ∈ ex_Wex G ∧ related (immediate (ex_po G)) a b)"
			(proof
				(r #"ym_runs P L T M G → imm_wf G ∧ raw_consistent G" ym_runs_wf)
				(w #"imm_wf G → ex_wf G" imm_wf_ex)
				(f #"ex_wf G → related (ex_rmw G) a b → (a ∈ ex_Rex G ∧ b ∈ ex_Wex G) ∧ (related (immediate (ex_po G)) a b ∧ ex_loc G a = ex_loc G b)" ex_rmw_at)
				(g #"ex_wf G → b ∈ ex_Wex G → ∃ c related (ex_rmw G) c b" (!! ex_Wex_rmw c))
				(h #"ex_wf G → related (ex_rmw G) c b → (c ∈ ex_Rex G ∧ b ∈ ex_Wex G) ∧ (related (immediate (ex_po G)) c b ∧ ex_loc G c = ex_loc G b)" ex_rmw_at)
				(x #"c ∈ ex_Rex G ↔ c ∈ ex_R G ∧ ex_excl G c = excl_yes" in_ex_Rex)
				(o #"ex_wf G → c ∈ ex_R G ∧ (related (immediate (ex_po G)) c b ∧ related (immediate (ex_po G)) a b) → a = c" ym_before_once)
				(e #"a = c → (related (ex_rmw G) a b ↔ related (ex_rmw G) c b)" (by congr))
				(k #"ex_wf G ∧ related (immediate (ex_po G)) a b → (related (ex_rmw G) c b → related (ex_rmw G) a b)" (by taut h x o e))
				(l #"ex_wf G ∧ related (immediate (ex_po G)) a b → (∃ c related (ex_rmw G) c b → related (ex_rmw G) a b)" (!! opsElim c k))
				(by taut r w f g l)))))
