(define-library (model yair raw thread)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair bottom machine) F) model/yair/bottom/machine:)
		(prefix (only (model memory exec trace) F) model/memory/exec/trace:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/thread"))
		(import-unit F model/yair/bottom/machine:F)
		(import-unit F model/memory/exec/trace:F)
		(def F ym_octet ((A class)) class
			#"pair mz A")
		(def F ym_word ((A K class)) class
			#"pair (ms mz) (pair A K)")
		(def F ym_label ((T L O X class)) class
			#"pair T (pair L (pair O (pair X excl_no)))")
		(def F ym_action ((L D A C class)) class
			#"pair L (pair D (pair A C))")
		(def F ym_load ((A K L O class)) class
			#"pr u2 (pr mz (pr A (pr K (pr L O))))")
		(def F ym_store ((A K L B O class)) class
			#"pr u2 (pr u1 (pr A (pr K (pr L (pr B O)))))")
		(def F ym_size ((K class)) wff
			#"K = u1 ∨ K = u2 ∨ K = u4 ∨ K = u8")
		(def F ym_access ((P K L O class) (dummy n set)) wff
			#"(ym_size K ∧ ym_size L) ∧ (¬ O = ord_na → L = K) ∧ ∃ n (finiteNat n ∧ P = pMul L n) ∧ ¬ paLT word_mod64 (pAdd P K)")
		(def F ym_mapped ((M P K class) (dummy i set)) wff
			#"∀ i (word_below K i → value_defined M (pAdd P i))")
		(def F ym_load_order ((O class)) wff
			#"O = ord_na ∨ O = ord_rlx ∨ O = ord_acq")
		(def F ym_store_order ((O class)) wff
			#"O = ord_na ∨ O = ord_rlx ∨ O = ord_rel")
		(def F ym_actions ((T P K O X D A C W N class) (dummy i b v x set)) wff
			#"(O = ord_na ∧ N = K ∧ W = relationClass i v (word_below K i ∧ ∃ b ∃ x (x = X ∧ word_octet x i b ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) O b) D A C))) ∨ (¬ O = ord_na ∧ N = u1 ∧ W = bytes_one (ym_action (ym_label T (ym_word P K) O X) D A C))")
		(def F ym_deps ((D X class) (dummy i set)) class
			#"{i | pair X i ∈ D}")
		(def F ym_unary ((T class)) wff
			#"T = u4 ∨ T = Tb1 u2 ∨ T = Tb0 (Tb1 u1) ∨ T = Tb1 (Tb1 u1) ∨ T = Tb0 (Tb0 (Tb1 u2)) ∨ T = Tb1 (Tb0 (Tb1 u2))")
		(def F ym_int_name ((F A class) (dummy t x y set)) wff
			#"∃ t ∃ x ∃ y (F = pr u1 (pr t (pr x y)) ∧ (A = y ∨ (A = x ∧ ¬ ym_unary t)))")
		(def F ym_ptr_name ((F A class) (dummy s set)) wff
			#"F = code_ptr_word A ∨ ∃ s F = code_ptr_code s A")
		(def F ym_pure ((P L F G D V R class) (dummy n x b s k w i a set)) wff
			#"(∃ n ∃ x (F = yb_const n x ∧ (yb_bits n x ∧ V = pr (yb_bv n) x)) ∧ R = empty_class) ∨ (∃ b ∃ s ∃ k ∃ w (F = yb_addr b ∧ ((pr b (pr s k) ∈ P ∧ pr b w ∈ L) ∧ V = pr (yb_code s) w)) ∧ R = empty_class) ∨ (yb_int F G V ∧ R = {i | ∃ a (ym_int_name F a ∧ pair a i ∈ D)}) ∨ (code_ptr_op P L F G V ∧ R = {i | ∃ a (ym_ptr_name F a ∧ pair a i ∈ D)})")
		(def F ym_false ((P L F G V class) (dummy a b w x y z s k v set)) wff
			#"∃ a ∃ b ∃ w ∃ x ∃ y ∃ z ((F = yb_divu a b ∨ F = yb_remu a b ∨ (yb_wide w ∧ (F = yb_divs a b ∨ F = yb_rems a b))) ∧ (yb_at G a (yb_bv w) x ∧ yb_at G b (yb_bv w) y) ∧ ¬ (∃ v yb_int F G v) ∧ (yb_bits w z ∧ V = pr (yb_bv w) z)) ∨ ∃ a ∃ s ∃ w (F = code_ptr_code s a ∧ yb_at G a (yb_bv u40) w ∧ ¬ (∃ k yb_blockAt P L s w k) ∧ V = pr (yb_code s) w)")
		(def F ym_state ((G D C E S N K class)) class
			#"pair G (pair D (pair C (pair E (pair S (pair N K)))))")
		(def F ym_deps_set ((D X R class) (dummy a i set)) class
			#"relationClass a i ((a = X ∧ i ∈ R) ∨ (¬ a = X ∧ pair a i ∈ D))")
		(def F ym_deps_args ((D A class) (dummy j i x set)) class
			#"relationClass j i (∃ x (pr j x ∈ A ∧ pair x i ∈ D))")
		(def F ym_new ((N M class) (dummy i j set)) class
			#"{i | ∃ j (word_below M j ∧ i = pAdd N j)}")
		(def F ym_let_step ((P L M G D C E S N X F J U class) (dummy i v r a k l o p y w m set)) wff
			#"∃ v ∃ r (ym_pure P L F G D v r ∧ U = ym_state (yb_set G X v) (ym_deps_set D X r) C E S N J) ∨ ∃ v ∃ r (ym_false P L F G v ∧ r = {i | ∃ a ((ym_int_name F a ∨ ym_ptr_name F a) ∧ pair a i ∈ D)} ∧ U = ym_state (yb_set G X v) (ym_deps_set D X r) C u1 S N J) ∨ ∃ a ∃ k ∃ l ∃ o ∃ p ((F = ym_load a k l o ∧ yb_at G a (yb_bv u40) p) ∧ (ym_access p k l o ∧ ym_mapped M p k ∧ ym_load_order o) ∧ ∃ y ∃ w ∃ m (yb_bits (pMul u8 k) y ∧ ym_actions kind_read p k o y empty_class (ym_deps D a) C w m ∧ U = ym_state (yb_set G X (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set D X (ym_new N m)) C E (bytes_cat S N w) (pAdd N m) J))")
		(def F ym_do_step ((M G D C E S N F J U class) (dummy a k l b o p y w m set)) wff
			#"∃ a ∃ k ∃ l ∃ b ∃ o ∃ p ∃ y ((F = ym_store a k l b o ∧ yb_at G a (yb_bv u40) p ∧ yb_at G b (yb_bv (pMul u8 k)) y ∧ yb_bits (pMul u8 k) y) ∧ (ym_access p k l o ∧ ym_mapped M p k ∧ ym_store_order o) ∧ ∃ w ∃ m (ym_actions kind_write p k o y (ym_deps D b) (ym_deps D a) C w m ∧ U = ym_state G D C E (bytes_cat S N w) (pAdd N m) J))")
		(def F ym_step ((P L M class) (dummy s u g d c e t n k x f j i a b w z set)) class
			#"relation s u ( ∃ g ∃ d ∃ c ∃ e ∃ t ∃ n ∃ k (s = ym_state g d c e t n k ∧ ( ∃ x ∃ f ∃ j (k = yb_let x f j ∧ ym_let_step P L M g d c e t n x f j u) ∨ ∃ f ∃ j (k = yb_do f j ∧ ym_do_step M g d c e t n f j u) ∨ ∃ x ∃ i ∃ j (k = yb_branch x i j ∧ ∃ z ((yb_at g x (yb_bv u1) u1 ∧ z = i ∨ yb_at g x (yb_bv u1) mz ∧ z = j) ∧ u = ym_state g d (union_class c (ym_deps d x)) e t n z)) ∨ ∃ a ∃ j (yb_argsOk g a ∧ ( ∃ b (k = yb_jump b a ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P ∧ u = ym_state (yb_args g a) (ym_deps_args d a) c e t n j) ∨ ∃ x ∃ w (k = yb_jumpInd x a ∧ (yb_at g x (yb_code (yb_types (yb_args g a))) w ∧ yb_blockAt P L (yb_types (yb_args g a)) w j) ∧ u = ym_state (yb_args g a) (ym_deps_args d a) (union_class c (ym_deps d x)) e t n j))))))")
		(def F ym_start ((K class)) class
			#"ym_state empty_class empty_class empty_class mz empty_class mz K")
		(def F ym_at ((P L M B class) (s set) (dummy k u set)) wff
			#"∃ k ∃ u (pr B (pr mz k) ∈ P ∧ u = ym_start k ∧ reaches (ym_step P L M) u s)")
		(def F ym_stuck ((P L M class) (s set) (dummy u g d c e t n set)) wff
			#"¬ (∃ u related (ym_step P L M) s u) ∧ ¬ (∃ g ∃ d ∃ c ∃ e ∃ t ∃ n s = ym_state g d c e t n mz)")
		(def F ym_wrong ((S class) (dummy g d c t n k set)) wff
			#"∃ g ∃ d ∃ c ∃ t ∃ n ∃ k S = ym_state g d c u1 t n k")))
