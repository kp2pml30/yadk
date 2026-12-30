(define-library (model yair raw fits)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw deps) F) model/yair/raw/deps:)
		(prefix (only (model yair raw run) F) model/yair/raw/run:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/fits"))
		(import-unit F model/yair/raw/deps:F)
		(import-unit F model/yair/raw/run:F)
		(def F ym_wf_deps ((G T class) (dummy a b e set)) wff
			#"∀ a ∀ b (a ∈ ex_thread G T ∧ b ∈ ex_thread G T → (related (imm_data G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_W G)) ∧ (related (imm_addr G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_access G)) ∧ (related (imm_ctrl G) a b → a ∈ ex_R G ∧ related (ex_po G) a b)) ∧ ∀ a ∀ b ∀ e ((a ∈ ex_thread G T ∧ b ∈ ex_thread G T ∧ e ∈ ex_thread G T) ∧ (related (imm_ctrl G) a b ∧ related (ex_po G) b e) → related (imm_ctrl G) a e)")
		# The parts of `ym_fits`
		(theorem F ym_fits_parts ((G T S N F class) (bound a b i j z l d q c set))
			#"ym_fits G T S N F → seq_of F N (ex_thread G T) ∧ ∀ a (a ∈ ex_thread G T → ∃ i bytes_at F i a) ∧ ∀ i ∀ j ∀ a ∀ b (bytes_at F i a ∧ bytes_at F j b → (paLT i j ↔ related (ex_po G) a b)) ∧ ∀ i ∀ a (bytes_at F i a → ∃ z ∃ l ∃ d ∃ q ∃ c ((bytes_at S i z ∧ z = ym_action l d q c) ∧ l = ex_label G a ∧ ∀ j ∀ b (bytes_at F j b → (related (imm_data G) b a ↔ j ∈ d) ∧ (related (imm_addr G) b a ↔ j ∈ q) ∧ (related (imm_ctrl G) b a ↔ j ∈ c))))"
			(proof Lid))
		(theorem F ym_fits_number ((G T S N F class) (a set) (bound i set)) #"ym_fits G T S N F → a ∈ ex_thread G T → ∃ i bytes_at F i a"
			(proof
				(h #"ym_fits G T S N F → seq_of F N (ex_thread G T) ∧ ∀ x (x ∈ ex_thread G T → ∃ i bytes_at F i x) ∧ ∀ i ∀ j ∀ x ∀ b (bytes_at F i x ∧ bytes_at F j b → (paLT i j ↔ related (ex_po G) x b)) ∧ ∀ i ∀ x (bytes_at F i x → ∃ z ∃ l ∃ d ∃ q ∃ c ((bytes_at S i z ∧ z = ym_action l d q c) ∧ l = ex_label G x ∧ ∀ j ∀ b (bytes_at F j b → (related (imm_data G) b x ↔ j ∈ d) ∧ (related (imm_addr G) b x ↔ j ∈ q) ∧ (related (imm_ctrl G) b x ↔ j ∈ c))))" (!! ym_fits_parts x b i j z l d q c))
				(k #"ym_fits G T S N F → ∀ x (x ∈ ex_thread G T → ∃ i bytes_at F i x)" (by taut h))
				(by inst k a)))
		(theorem F ym_fits_po ((G T S N F class) (i j a b set)) #"ym_fits G T S N F → bytes_at F i a ∧ bytes_at F j b → (paLT i j ↔ related (ex_po G) a b)"
			(proof
				(h #"ym_fits G T S N F → seq_of F N (ex_thread G T) ∧ ∀ x (x ∈ ex_thread G T → ∃ m bytes_at F m x) ∧ ∀ m ∀ n ∀ x ∀ y (bytes_at F m x ∧ bytes_at F n y → (paLT m n ↔ related (ex_po G) x y)) ∧ ∀ m ∀ x (bytes_at F m x → ∃ z ∃ l ∃ d ∃ q ∃ c ((bytes_at S m z ∧ z = ym_action l d q c) ∧ l = ex_label G x ∧ ∀ n ∀ y (bytes_at F n y → (related (imm_data G) y x ↔ n ∈ d) ∧ (related (imm_addr G) y x ↔ n ∈ q) ∧ (related (imm_ctrl G) y x ↔ n ∈ c))))" (!! ym_fits_parts x y m n z l d q c))
				(k #"ym_fits G T S N F → ∀ m ∀ n ∀ x ∀ y (bytes_at F m x ∧ bytes_at F n y → (paLT m n ↔ related (ex_po G) x y))" (by taut h))
				(by inst k i j a b)))
		# The event `a` has the label of the action `z`, and `e`, whose number is `j`, is in its dependencies where `j` is in those of `z`
		(def F local ym_event ((G F class) (z a j e set) (dummy l d q c set)) wff
			#"∃ l ∃ d ∃ q ∃ c (z = ym_action l d q c ∧ l = ex_label G a ∧ (bytes_at F j e → (related (imm_data G) e a ↔ j ∈ d) ∧ (related (imm_addr G) e a ↔ j ∈ q) ∧ (related (imm_ctrl G) e a ↔ j ∈ c)))")
		(theorem F ym_fits_event ((G T S N F class) (i a j e set) (bound z set)) #"ym_fits G T S N F → bytes_at F i a → ∃ z (bytes_at S i z ∧ ym_event G F z a j e)"
			(proof
				(h #"ym_fits G T S N F → seq_of F N (ex_thread G T) ∧ ∀ x (x ∈ ex_thread G T → ∃ m bytes_at F m x) ∧ ∀ m ∀ n ∀ x ∀ y (bytes_at F m x ∧ bytes_at F n y → (paLT m n ↔ related (ex_po G) x y)) ∧ ∀ m ∀ x (bytes_at F m x → ∃ z ∃ l ∃ d ∃ q ∃ c ((bytes_at S m z ∧ z = ym_action l d q c) ∧ l = ex_label G x ∧ ∀ n ∀ y (bytes_at F n y → (related (imm_data G) y x ↔ n ∈ d) ∧ (related (imm_addr G) y x ↔ n ∈ q) ∧ (related (imm_ctrl G) y x ↔ n ∈ c))))" (!! ym_fits_parts x y m n z l d q c))
				(k #"ym_fits G T S N F → ∀ m ∀ x (bytes_at F m x → ∃ z ∃ l ∃ d ∃ q ∃ c ((bytes_at S m z ∧ z = ym_action l d q c) ∧ l = ex_label G x ∧ ∀ n ∀ y (bytes_at F n y → (related (imm_data G) y x ↔ n ∈ d) ∧ (related (imm_addr G) y x ↔ n ∈ q) ∧ (related (imm_ctrl G) y x ↔ n ∈ c))))" (by taut h))
				(u #"ym_fits G T S N F → (bytes_at F i a → ∃ z ∃ l ∃ d ∃ q ∃ c ((bytes_at S i z ∧ z = ym_action l d q c) ∧ l = ex_label G a ∧ ∀ n ∀ y (bytes_at F n y → (related (imm_data G) y a ↔ n ∈ d) ∧ (related (imm_addr G) y a ↔ n ∈ q) ∧ (related (imm_ctrl G) y a ↔ n ∈ c))))" (by inst k i a))
				(v0 #"∀ n ∀ y (bytes_at F n y → (related (imm_data G) y a ↔ n ∈ d) ∧ (related (imm_addr G) y a ↔ n ∈ q) ∧ (related (imm_ctrl G) y a ↔ n ∈ c)) → ∀ n ∀ y (bytes_at F n y → (related (imm_data G) y a ↔ n ∈ d) ∧ (related (imm_addr G) y a ↔ n ∈ q) ∧ (related (imm_ctrl G) y a ↔ n ∈ c))" Lid)
				(v #"∀ n ∀ y (bytes_at F n y → (related (imm_data G) y a ↔ n ∈ d) ∧ (related (imm_addr G) y a ↔ n ∈ q) ∧ (related (imm_ctrl G) y a ↔ n ∈ c)) → (bytes_at F j e → (related (imm_data G) e a ↔ j ∈ d) ∧ (related (imm_addr G) e a ↔ j ∈ q) ∧ (related (imm_ctrl G) e a ↔ j ∈ c))" (by inst v0 j e))
				(w #"(bytes_at S i z ∧ z = ym_action l d q c) ∧ l = ex_label G a ∧ ∀ n ∀ y (bytes_at F n y → (related (imm_data G) y a ↔ n ∈ d) ∧ (related (imm_addr G) y a ↔ n ∈ q) ∧ (related (imm_ctrl G) y a ↔ n ∈ c)) → z = ym_action l d q c ∧ l = ex_label G a ∧ (bytes_at F j e → (related (imm_data G) e a ↔ j ∈ d) ∧ (related (imm_addr G) e a ↔ j ∈ q) ∧ (related (imm_ctrl G) e a ↔ j ∈ c))" (by taut v))
				(w2 #"(bytes_at S i z ∧ z = ym_action l d q c) ∧ l = ex_label G a ∧ ∀ n ∀ y (bytes_at F n y → (related (imm_data G) y a ↔ n ∈ d) ∧ (related (imm_addr G) y a ↔ n ∈ q) ∧ (related (imm_ctrl G) y a ↔ n ∈ c)) → ym_event G F z a j e" (by exi w l d q c))
				(w3 #"(bytes_at S i z ∧ z = ym_action l d q c) ∧ l = ex_label G a ∧ ∀ n ∀ y (bytes_at F n y → (related (imm_data G) y a ↔ n ∈ d) ∧ (related (imm_addr G) y a ↔ n ∈ q) ∧ (related (imm_ctrl G) y a ↔ n ∈ c)) → bytes_at S i z ∧ ym_event G F z a j e" (by taut w2))
				(w4 #"∃ l ∃ d ∃ q ∃ c ((bytes_at S i z ∧ z = ym_action l d q c) ∧ l = ex_label G a ∧ ∀ n ∀ y (bytes_at F n y → (related (imm_data G) y a ↔ n ∈ d) ∧ (related (imm_addr G) y a ↔ n ∈ q) ∧ (related (imm_ctrl G) y a ↔ n ∈ c))) → bytes_at S i z ∧ ym_event G F z a j e" (!! eex l (!! eex d (!! eex q (!! eex c w3)))))
				(w5 #"∃ z ∃ l ∃ d ∃ q ∃ c ((bytes_at S i z ∧ z = ym_action l d q c) ∧ l = ex_label G a ∧ ∀ n ∀ y (bytes_at F n y → (related (imm_data G) y a ↔ n ∈ d) ∧ (related (imm_addr G) y a ↔ n ∈ q) ∧ (related (imm_ctrl G) y a ↔ n ∈ c))) → ∃ z (bytes_at S i z ∧ ym_event G F z a j e)" (!! eximi z w4))
				(by taut u w5)))
		# What an event is, from the parts of its action
		(theorem F ym_event_at ((G F class) (z a j e k m x p y set))
			#"ym_event G F z a j e → z = ym_action (pair k m) x p y → ex_kind G a = k ∧ (bytes_at F j e → (related (imm_data G) e a ↔ j ∈ x) ∧ (related (imm_addr G) e a ↔ j ∈ p) ∧ (related (imm_ctrl G) e a ↔ j ∈ y))"
			(proof
				(t #"z = ym_action (pair k m) x p y → z = ym_action l d q c → ym_action (pair k m) x p y = ym_action l d q c" Teqtr3)
				(p0 #"ym_action (pair k m) x p y = ym_action l d q c → pair k m = l ∧ pair x (pair p y) = pair d (pair q c)" (ym_pair_sets ym_pair_set ym_pair_set))
				(p1 #"pair x (pair p y) = pair d (pair q c) → x = d ∧ pair p y = pair q c" (ym_pair_sets ym_pair_set ym_pair_set))
				(p2 #"pair p y = pair q c → p = q ∧ y = c" pair_inj_set)
				(b0 #"pair k m = l → l = ex_label G a → ex_label G a = pair k m" (exp (mEqTrd (opsSym anr) (opsSym anl))))
				(b1 #"ex_label G a = pair k m → ex_kind G a = k" ym_pair_left)
				(c1 #"x = d → (j ∈ x ↔ j ∈ d)" (by congr))
				(c2 #"p = q → (j ∈ p ↔ j ∈ q)" (by congr))
				(c3 #"y = c → (j ∈ y ↔ j ∈ c)" (by congr))
				(f #"z = ym_action l d q c ∧ l = ex_label G a ∧ (bytes_at F j e → (related (imm_data G) e a ↔ j ∈ d) ∧ (related (imm_addr G) e a ↔ j ∈ q) ∧ (related (imm_ctrl G) e a ↔ j ∈ c)) → z = ym_action (pair k m) x p y → ex_kind G a = k ∧ (bytes_at F j e → (related (imm_data G) e a ↔ j ∈ x) ∧ (related (imm_addr G) e a ↔ j ∈ p) ∧ (related (imm_ctrl G) e a ↔ j ∈ y))"
					(by taut t p0 p1 p2 b0 b1 c1 c2 c3))
				(!! eex l (!! eex d (!! eex q (!! eex c f))))))
		(theorem F ym_event_ctrl ((G F class) (z a j e set)) #"ym_event G F z a j e → bytes_at F j e → (related (imm_ctrl G) e a ↔ j ∈ ym_ctrl z)"
			(proof
				(i #"z = ym_action l d q c → ym_ctrl z = c" ym_ctrl_is)
				(g #"ym_ctrl z = c → (j ∈ ym_ctrl z ↔ j ∈ c)" (by congr))
				(f #"z = ym_action l d q c ∧ l = ex_label G a ∧ (bytes_at F j e → (related (imm_data G) e a ↔ j ∈ d) ∧ (related (imm_addr G) e a ↔ j ∈ q) ∧ (related (imm_ctrl G) e a ↔ j ∈ c)) → bytes_at F j e → (related (imm_ctrl G) e a ↔ j ∈ ym_ctrl z)" (by taut i g))
				(!! eex l (!! eex d (!! eex q (!! eex c f))))))
		(theorem F ym_fits_read ((G T D C S N F class) (j e set)) #"ym_deps_ok D C S N ∧ ym_fits G T S N F → bytes_at F j e → j ∈ ym_loads S → ex_kind G e = kind_read"
			(proof
				(s #"ym_deps_ok D C S N → seq_of S N seq_univ ∧ (range_class D ⊆ ym_loads S ∧ C ⊆ ym_loads S)" ym_ok_seq)
				(v #"ym_fits G T S N F → bytes_at F j e → ∃ z (bytes_at S j z ∧ ym_event G F z e j e)" (!! ym_fits_event z))
				(l #"j ∈ ym_loads S ↔ ∃ w (bytes_at S j w ∧ ym_of_kind w kind_read)" (!! ym_loads_at w))
				(u #"seq_of S N seq_univ → bytes_at S j z → bytes_at S j w → z =s w" seq_unique)
				(ue #"z = w ↔ z =s w" mSetEq)
				(ks #"is_set kind_read" ym_read_set)
				(a #"ym_event G F z e j e → z = ym_action (pair k m) x p y → ex_kind G e = k ∧ (bytes_at F j e → (related (imm_data G) e e ↔ j ∈ x) ∧ (related (imm_addr G) e e ↔ j ∈ p) ∧ (related (imm_ctrl G) e e ↔ j ∈ y))" ym_event_at)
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
		# The event `e` with the number `j` that the event `a` with the number `i` depends on
		(theorem F ym_fits_dep ((G T D C S N F class) (i j a e set))
			#"ym_deps_ok D C S N ∧ ym_fits G T S N F → bytes_at F i a ∧ bytes_at F j e → (related (imm_data G) e a → (ex_kind G e = kind_read ∧ related (ex_po G) e a) ∧ ex_kind G a = kind_write) ∧ (related (imm_addr G) e a → (ex_kind G e = kind_read ∧ related (ex_po G) e a) ∧ (ex_kind G a = kind_read ∨ ex_kind G a = kind_write)) ∧ (related (imm_ctrl G) e a → ex_kind G e = kind_read ∧ related (ex_po G) e a)"
			(proof
				(v #"ym_fits G T S N F → bytes_at F i a → ∃ z (bytes_at S i z ∧ ym_event G F z a j e)" (!! ym_fits_event z))
				(o #"ym_deps_ok D C S N → bytes_at S i z → ym_action_ok z (ym_before S i) C" ym_ok_action)
				(b #"ym_event G F z a j e → z = ym_action (pair k m) x p y → ex_kind G a = k ∧ (bytes_at F j e → (related (imm_data G) e a ↔ j ∈ x) ∧ (related (imm_addr G) e a ↔ j ∈ p) ∧ (related (imm_ctrl G) e a ↔ j ∈ y))" ym_event_at)
				(s1 #"x ⊆ ym_before S i → j ∈ x → j ∈ ym_before S i" sub_mem)
				(s2 #"p ⊆ ym_before S i → j ∈ p → j ∈ ym_before S i" sub_mem)
				(s3 #"y ⊆ ym_before S i → j ∈ y → j ∈ ym_before S i" sub_mem)
				(w #"j ∈ ym_before S i ↔ j ∈ ym_loads S ∧ paLT j i" ym_before_at)
				(r #"ym_deps_ok D C S N ∧ ym_fits G T S N F → bytes_at F j e → j ∈ ym_loads S → ex_kind G e = kind_read" ym_fits_read)
				(q #"ym_fits G T S N F → bytes_at F j e ∧ bytes_at F i a → (paLT j i ↔ related (ex_po G) e a)" ym_fits_po)
				(n1 #"x = empty_class → (j ∈ x ↔ j ∈ empty_class)" (by congr))
				(n2 #"¬ j ∈ empty_class" in_empty)
				(c1 #"k = kind_read → (ex_kind G a = k ↔ ex_kind G a = kind_read)" (by congr))
				(c2 #"k = kind_write → (ex_kind G a = k ↔ ex_kind G a = kind_write)" (by congr))
				(d #"(ym_deps_ok D C S N ∧ ym_fits G T S N F) ∧ (bytes_at F i a ∧ bytes_at F j e) → (j ∈ ym_before S i → ex_kind G e = kind_read ∧ related (ex_po G) e a)" (by taut w r q))
				(f #"z = ym_action (pair k m) x p y ∧ ((k = kind_read ∧ x = empty_class) ∨ k = kind_write) ∧ ((x ⊆ ym_before S i ∧ p ⊆ ym_before S i) ∧ (y ⊆ ym_before S i ∧ y ⊆ C)) → ym_event G F z a j e → bytes_at F j e → (related (imm_data G) e a → j ∈ ym_before S i ∧ ex_kind G a = kind_write) ∧ (related (imm_addr G) e a → j ∈ ym_before S i ∧ (ex_kind G a = kind_read ∨ ex_kind G a = kind_write)) ∧ (related (imm_ctrl G) e a → j ∈ ym_before S i)"
					(by taut b s1 s2 s3 n1 n2 c1 c2))
				(g #"ym_action_ok z (ym_before S i) C → ym_event G F z a j e → bytes_at F j e → (related (imm_data G) e a → j ∈ ym_before S i ∧ ex_kind G a = kind_write) ∧ (related (imm_addr G) e a → j ∈ ym_before S i ∧ (ex_kind G a = kind_read ∨ ex_kind G a = kind_write)) ∧ (related (imm_ctrl G) e a → j ∈ ym_before S i)"
					(!! eex k (!! eex m (!! eex x (!! eex p (!! eex y f))))))
				(h #"ym_deps_ok D C S N → (bytes_at S i z ∧ ym_event G F z a j e → bytes_at F j e → (related (imm_data G) e a → j ∈ ym_before S i ∧ ex_kind G a = kind_write) ∧ (related (imm_addr G) e a → j ∈ ym_before S i ∧ (ex_kind G a = kind_read ∨ ex_kind G a = kind_write)) ∧ (related (imm_ctrl G) e a → j ∈ ym_before S i))" (by taut o g))
				(h2 #"ym_deps_ok D C S N → (∃ z (bytes_at S i z ∧ ym_event G F z a j e) → bytes_at F j e → (related (imm_data G) e a → j ∈ ym_before S i ∧ ex_kind G a = kind_write) ∧ (related (imm_addr G) e a → j ∈ ym_before S i ∧ (ex_kind G a = kind_read ∨ ex_kind G a = kind_write)) ∧ (related (imm_ctrl G) e a → j ∈ ym_before S i))" (!! opsElim z h))
				(by taut v h2 d)))
		(theorem F ym_fits_events ((G T D C S N F class) (a b set))
			#"ym_deps_ok D C S N ∧ ym_fits G T S N F → a ∈ ex_thread G T ∧ b ∈ ex_thread G T → (related (imm_data G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_W G)) ∧ (related (imm_addr G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_access G)) ∧ (related (imm_ctrl G) a b → a ∈ ex_R G ∧ related (ex_po G) a b)"
			(proof
				(na #"ym_fits G T S N F → a ∈ ex_thread G T → ∃ j bytes_at F j a" (!! ym_fits_number j))
				(nb #"ym_fits G T S N F → b ∈ ex_thread G T → ∃ i bytes_at F i b" (!! ym_fits_number i))
				(d #"ym_deps_ok D C S N ∧ ym_fits G T S N F → bytes_at F i b ∧ bytes_at F j a → (related (imm_data G) a b → (ex_kind G a = kind_read ∧ related (ex_po G) a b) ∧ ex_kind G b = kind_write) ∧ (related (imm_addr G) a b → (ex_kind G a = kind_read ∧ related (ex_po G) a b) ∧ (ex_kind G b = kind_read ∨ ex_kind G b = kind_write)) ∧ (related (imm_ctrl G) a b → ex_kind G a = kind_read ∧ related (ex_po G) a b)" ym_fits_dep)
				(ta #"a ∈ ex_thread G T ↔ a ∈ ex_E G ∧ ex_tid G a = T" in_ex_thread)
				(tb #"b ∈ ex_thread G T ↔ b ∈ ex_E G ∧ ex_tid G b = T" in_ex_thread)
				(ra #"a ∈ ex_R G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_read" in_ex_R)
				(rb #"b ∈ ex_R G ↔ b ∈ ex_E G ∧ ex_kind G b = kind_read" in_ex_R)
				(wb #"b ∈ ex_W G ↔ b ∈ ex_E G ∧ ex_kind G b = kind_write" in_ex_W)
				(xb #"b ∈ ex_access G ↔ b ∈ ex_R G ∨ b ∈ ex_W G" in_ex_access)
				(f #"(ym_deps_ok D C S N ∧ ym_fits G T S N F) ∧ (a ∈ ex_thread G T ∧ b ∈ ex_thread G T) → (bytes_at F i b → bytes_at F j a → (related (imm_data G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_W G)) ∧ (related (imm_addr G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_access G)) ∧ (related (imm_ctrl G) a b → a ∈ ex_R G ∧ related (ex_po G) a b))" (by taut d ta tb ra rb wb xb))
				(g #"((ym_deps_ok D C S N ∧ ym_fits G T S N F) ∧ (a ∈ ex_thread G T ∧ b ∈ ex_thread G T)) ∧ bytes_at F i b → (∃ j bytes_at F j a → (related (imm_data G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_W G)) ∧ (related (imm_addr G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_access G)) ∧ (related (imm_ctrl G) a b → a ∈ ex_R G ∧ related (ex_po G) a b))" (!! opsElim j (imp f)))
				(h #"(ym_deps_ok D C S N ∧ ym_fits G T S N F) ∧ (a ∈ ex_thread G T ∧ b ∈ ex_thread G T) → (bytes_at F i b → (related (imm_data G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_W G)) ∧ (related (imm_addr G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_access G)) ∧ (related (imm_ctrl G) a b → a ∈ ex_R G ∧ related (ex_po G) a b))" (by taut na g))
				(k #"(ym_deps_ok D C S N ∧ ym_fits G T S N F) ∧ (a ∈ ex_thread G T ∧ b ∈ ex_thread G T) → (∃ i bytes_at F i b → (related (imm_data G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_W G)) ∧ (related (imm_addr G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_access G)) ∧ (related (imm_ctrl G) a b → a ∈ ex_R G ∧ related (ex_po G) a b))" (!! opsElim i h))
				(by taut nb k)))
		(theorem F pub ym_fits_data ((G T D C S N F class) (a b set)) #"ym_deps_ok D C S N ∧ ym_fits G T S N F → a ∈ ex_thread G T ∧ b ∈ ex_thread G T → related (imm_data G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_W G)"
			(proof
				(e #"ym_deps_ok D C S N ∧ ym_fits G T S N F → a ∈ ex_thread G T ∧ b ∈ ex_thread G T → (related (imm_data G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_W G)) ∧ (related (imm_addr G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_access G)) ∧ (related (imm_ctrl G) a b → a ∈ ex_R G ∧ related (ex_po G) a b)" ym_fits_events)
				(by taut e)))
		(theorem F pub ym_fits_addr ((G T D C S N F class) (a b set)) #"ym_deps_ok D C S N ∧ ym_fits G T S N F → a ∈ ex_thread G T ∧ b ∈ ex_thread G T → related (imm_addr G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_access G)"
			(proof
				(e #"ym_deps_ok D C S N ∧ ym_fits G T S N F → a ∈ ex_thread G T ∧ b ∈ ex_thread G T → (related (imm_data G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_W G)) ∧ (related (imm_addr G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_access G)) ∧ (related (imm_ctrl G) a b → a ∈ ex_R G ∧ related (ex_po G) a b)" ym_fits_events)
				(by taut e)))
		(theorem F pub ym_fits_ctrl ((G T D C S N F class) (a b set)) #"ym_deps_ok D C S N ∧ ym_fits G T S N F → a ∈ ex_thread G T ∧ b ∈ ex_thread G T → related (imm_ctrl G) a b → a ∈ ex_R G ∧ related (ex_po G) a b"
			(proof
				(e #"ym_deps_ok D C S N ∧ ym_fits G T S N F → a ∈ ex_thread G T ∧ b ∈ ex_thread G T → (related (imm_data G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_W G)) ∧ (related (imm_addr G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_access G)) ∧ (related (imm_ctrl G) a b → a ∈ ex_R G ∧ related (ex_po G) a b)" ym_fits_events)
				(by taut e)))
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
		(theorem F ym_fits_wf ((G T D C S N F class)) #"ym_deps_ok D C S N ∧ ym_fits G T S N F → ym_wf_deps G T"
			(proof
				(w #"ym_deps_ok D C S N ∧ ym_fits G T S N F → (a ∈ ex_thread G T ∧ b ∈ ex_thread G T → (related (imm_data G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_W G)) ∧ (related (imm_addr G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_access G)) ∧ (related (imm_ctrl G) a b → a ∈ ex_R G ∧ related (ex_po G) a b))" ym_fits_events)
				(p #"ym_deps_ok D C S N ∧ ym_fits G T S N F → a ∈ ex_thread G T ∧ b ∈ ex_thread G T ∧ e ∈ ex_thread G T → related (imm_ctrl G) a b ∧ related (ex_po G) b e → related (imm_ctrl G) a e" ym_fits_ctrl_po)
				(q #"ym_deps_ok D C S N ∧ ym_fits G T S N F → ((a ∈ ex_thread G T ∧ b ∈ ex_thread G T ∧ e ∈ ex_thread G T) ∧ (related (imm_ctrl G) a b ∧ related (ex_po G) b e) → related (imm_ctrl G) a e)" (by taut p))
				(iand (!! iald a (!! iald b w)) (!! iald a (!! iald b (!! iald e q))))))
		(theorem F pub ym_thread_wf_deps ((P L M G T B class) (s set)) #"ym_thread_at P L M G T B s → ym_wf_deps G T"
			(proof
				(h #"ym_thread_at P L M G T B s → ym_at P L M B s ∧ ∃ g ∃ d ∃ c ∃ e ∃ w ∃ n ∃ k ∃ f (s = ym_state g d c e w n k ∧ ym_fits G T w n f)" Lid)
				(i #"ym_at P L M B s → ym_inv s" ym_at_deps)
				(j #"ym_inv s → s = ym_state g d c e w n k → ym_deps_ok d c w n" ym_inv_at)
				(m #"ym_deps_ok d c w n ∧ ym_fits G T w n f → ym_wf_deps G T" ym_fits_wf)
				(o #"ym_inv s → (s = ym_state g d c e w n k ∧ ym_fits G T w n f → ym_wf_deps G T)" (by taut j m))
				(r #"ym_inv s → (∃ g ∃ d ∃ c ∃ e ∃ w ∃ n ∃ k ∃ f (s = ym_state g d c e w n k ∧ ym_fits G T w n f) → ym_wf_deps G T)" (!! opsElim g (!! opsElim d (!! opsElim c (!! opsElim e (!! opsElim w (!! opsElim n (!! opsElim k (!! opsElim f o)))))))))
				(by taut h i r)))))
