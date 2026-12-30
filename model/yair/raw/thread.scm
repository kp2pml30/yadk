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
		(def F ym_space () class
			#"pair (ms (ms mz)) mz")
		(def F ym_io () class
			#"pair (ms (ms (ms mz))) mz")
		(def F ym_label ((T L O X class)) class
			#"pair T (pair L (pair O (pair X excl_no)))")
		(def F ym_label_ex ((T L O X class)) class
			#"pair T (pair L (pair O (pair X excl_yes)))")
		(def F ym_label_fence ((O class)) class
			#"ym_label kind_fence mz O mz")
		(def F ym_action ((L D A C class)) class
			#"pair L (pair D (pair A C))")
		(def F ym_load ((A K L O class)) class
			#"pr u2 (pr mz (pr A (pr K (pr L O))))")
		(def F ym_store ((A K L B O class)) class
			#"pr u2 (pr u1 (pr A (pr K (pr L (pr B O)))))")
		(def F ym_size ((K class)) wff
			#"K = u1 ∨ K = u2 ∨ K = u4 ∨ K = u8")
		(def F ym_fence ((O class)) class
			#"pr u2 (pr u2 O)")
		(def F ym_cas ((A K B C O Q class)) class
			#"pr u2 (pr (Tb1 u1) (pr A (pr K (pr B (pr C (pr O Q))))))")
		(def F ym_rmw ((T A K B O class)) class
			#"pr u2 (pr u4 (pr T (pr A (pr K (pr B O)))))")
		(def F ym_forget ((A N class)) class
			#"pr u2 (pr (Tb1 u2) (pr A N))")
		(def F ym_munmap ((A N class)) class
			#"pr u4 (pr (Tb0 (Tb1 u1)) (pr A N))")
		(def F ym_running ((Y class) (dummy c t set)) wff
			#"¬ ∃ c ∃ t Y = pr (linux_amd64_exitEvent c) t")
		(def F ym_access ((P K L O class) (dummy n set)) wff
			#"(ym_size K ∧ ym_size L) ∧ (¬ O = ord_na → L = K) ∧ ∃ n (finiteNat n ∧ P = pMul L n) ∧ ¬ paLT word_mod64 (pAdd P K)")
		(def F ym_mapped ((M P K class) (dummy i set)) wff
			#"∀ i (word_below K i → value_defined M (pAdd P i))")
		(def F ym_load_order ((O class)) wff
			#"O = ord_na ∨ O = ord_rlx ∨ O = ord_acq")
		(def F ym_store_order ((O class)) wff
			#"O = ord_na ∨ O = ord_rlx ∨ O = ord_rel")
		(def F ym_fence_order ((O class)) wff
			#"O = ord_acq ∨ O = ord_rel ∨ O = ord_acqrel ∨ O = ord_sc")
		(def F ym_update_orders ((O R W class)) wff
			#"((O = ord_rlx ∧ (R = ord_rlx ∧ W = ord_rlx)) ∨ (O = ord_acq ∧ (R = ord_acq ∧ W = ord_rlx))) ∨ ((O = ord_rel ∧ (R = ord_rlx ∧ W = ord_rel)) ∨ (O = ord_acqrel ∧ (R = ord_acq ∧ W = ord_rel)))")
		(def F ym_combine ((T N Y B Z class) (dummy i set)) wff
			#"yb_bits N Z ∧ ((T = mz ∧ Z = B) ∨ (T = u1 ∧ paRem (pAdd Y B) (pow2 N) Z) ∨ (T = u2 ∧ ∀ i (word_below N i → (yb_bit Z i ↔ yb_bit Y i ∧ yb_bit B i))) ∨ (T = Tb1 u1 ∧ ∀ i (word_below N i → (yb_bit Z i ↔ yb_bit Y i ∨ yb_bit B i))))")
		(def F ym_two ((R W class) (dummy i v set)) class
			#"relationClass i v ((i = mz ∧ v = R) ∨ (i = u1 ∧ v = W))")
		(def F ym_fill ((P K Z A C W class) (dummy i b v set)) wff
			#"bytes_seq Z K ∧ W = relationClass i v (word_below K i ∧ ∃ b (bytes_at Z i b ∧ v = ym_action (ym_label kind_write (ym_octet (pAdd P i)) ord_na b) empty_class A C))")
		(def F ym_window ((P K class) (dummy i set)) class
			#"{i | seq_win P K i}")
		(def F ym_page ((P class) (dummy j set)) wff
			#"∃ j (finiteNat j ∧ P = pMul u1000 j)")
		(def F ym_space_load ((Y A C class)) class
			#"ym_action (ym_label_ex kind_read ym_space ord_acq Y) empty_class A C")
		(def F ym_space_store ((Z A C class)) class
			#"ym_action (ym_label_ex kind_write ym_space ord_rel Z) empty_class A C")
		(def F ym_take ((P K Z A C W class) (dummy i b v set)) wff
			#"bytes_seq Z K ∧ W = relationClass i v (word_below K i ∧ ∃ b (bytes_at Z i b ∧ v = ym_action (ym_label kind_read (ym_octet (pAdd P i)) ord_na b) empty_class A C))")
		(def F ym_emit ((Y E D C class)) class
			#"ym_two (ym_action (ym_label_ex kind_read ym_io ord_rlx Y) empty_class empty_class C) (ym_action (ym_label_ex kind_write ym_io ord_rlx (pr E Y)) D empty_class C)")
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
		(def F ym_update_step ((M G D C E S N X F J U class) (dummy a k b p y h t c o q r w z m set)) wff
			#"∃ a ∃ k ∃ b ∃ p ∃ y ∃ h ((yb_at G a (yb_bv u40) p ∧ yb_at G b (yb_bv (pMul u8 k)) h) ∧ (ym_access p k k ord_rlx ∧ ym_mapped M p k) ∧ yb_bits (pMul u8 k) y ∧ ∃ m ∃ q ((∃ t ∃ o ∃ r ∃ w ∃ z ((F = ym_rmw t a k b o ∧ ym_update_orders o r w ∧ ym_combine t (pMul u8 k) y h z) ∧ (m = u2 ∧ q = ym_two (ym_action (ym_label_ex kind_read (ym_word p k) r y) empty_class (ym_deps D a) C) (ym_action (ym_label_ex kind_write (ym_word p k) w z) (ym_deps D b) (ym_deps D a) C))) ∨ ∃ c ∃ o ∃ t ∃ z ((F = ym_cas a k b c o t ∧ (t = ord_rlx ∨ t = ord_acq)) ∧ (yb_at G c (yb_bv (pMul u8 k)) z ∧ yb_bits (pMul u8 k) z ∧ ∃ r ∃ w (ym_update_orders o r w ∧ ((y = h ∧ m = u2 ∧ q = ym_two (ym_action (ym_label_ex kind_read (ym_word p k) r y) (ym_deps D b) (ym_deps D a) C) (ym_action (ym_label_ex kind_write (ym_word p k) w z) (ym_deps D c) (ym_deps D a) C)) ∨ (¬ y = h ∧ m = u1 ∧ q = bytes_one (ym_action (ym_label_ex kind_read (ym_word p k) t y) (ym_deps D b) (ym_deps D a) C))))))) ∧ U = ym_state (yb_set G X (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set D X (ym_new N u1)) C E (bytes_cat S N q) (pAdd N m) J))")
		(def F ym_fence_step ((G D C E S N F J U class) (dummy o set)) wff
			#"∃ o ((F = ym_fence o ∧ ym_fence_order o) ∧ U = ym_state G D C E (bytes_cat S N (bytes_one (ym_action (ym_label_fence o) empty_class empty_class C))) (pAdd N u1) J)")
		(def F ym_mmap_step ((G D C E S N X F J U class) (dummy n k r y z w set)) wff
			#"∃ n ∃ k ∃ r ((F = linux_amd64_mmap n ∧ yb_at G n (yb_bv u40) k) ∧ ((linux_amd64_error r ∧ U = ym_state (yb_set G X (pr (yb_bv u40) r)) (ym_deps_set D X empty_class) C E S N J) ∨ ∃ y ∃ z ∃ w (((ym_page r ∧ ¬ paLT u800000000000 (pAdd r k)) ∧ inter_class y (ym_window r k) = empty_class ∧ z = union_class y (ym_window r k)) ∧ ym_fill r k (seq_rep mz k) (ym_new N u1) C w ∧ U = ym_state (yb_set G X (pr (yb_bv u40) r)) (ym_deps_set D X (ym_new N u1)) C E (bytes_cat S N (bytes_cat (ym_two (ym_space_load y (ym_deps D n) C) (ym_space_store z (ym_deps D n) C)) u2 w)) (pAdd N (pAdd u2 k)) J)))")
		(def F ym_munmap_step ((G D C E S N X F J U class) (dummy a n p k r y z set)) wff
			#"∃ a ∃ n ∃ p ∃ k ∃ r (((F = ym_munmap a n ∧ yb_at G a (yb_bv u40) p ∧ yb_at G n (yb_bv u40) k) ∧ (ym_page p ∧ ym_page k)) ∧ ((linux_amd64_error r ∧ U = ym_state (yb_set G X (pr (yb_bv u40) r)) (ym_deps_set D X empty_class) C E S N J) ∨ ∃ y (r = mz ∧ ((ym_window p k ⊆ y ∧ ∃ z (z = minus_class y (ym_window p k) ∧ U = ym_state (yb_set G X (pr (yb_bv u40) r)) (ym_deps_set D X (ym_new N u1)) C E (bytes_cat S N (ym_two (ym_space_load y (union_class (ym_deps D a) (ym_deps D n)) C) (ym_space_store z (union_class (ym_deps D a) (ym_deps D n)) C))) (pAdd N u2) J)) ∨ (¬ ym_window p k ⊆ y ∧ U = ym_state (yb_set G X (pr (yb_bv u40) r)) (ym_deps_set D X (ym_new N u1)) C u1 (bytes_cat S N (bytes_one (ym_space_load y (union_class (ym_deps D a) (ym_deps D n)) C))) (pAdd N u1) J)))))")
		(def F ym_forget_step ((M G D C E S N F J U class) (dummy a n p k z w set)) wff
			#"∃ a ∃ n ∃ p ∃ k ((F = ym_forget a n ∧ yb_at G a (yb_bv u40) p ∧ yb_at G n (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k) ∧ ∃ z ∃ w (ym_fill p k z empty_class C w ∧ U = ym_state G D C E (bytes_cat S N w) (pAdd N k) J))")
		(def F ym_read_step ((M G D C E S N X F J U class) (dummy f a n x p k r y z d e w q h set)) wff
			#"∃ f ∃ a ∃ n ∃ x ∃ p ∃ k ((yb_at G f (yb_bv u40) x ∧ yb_at G a (yb_bv u40) p ∧ yb_at G n (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k) ∧ ∃ r ∃ y ∃ z ∃ d ∃ e ∃ w ∃ q ∃ h ((ym_running y ∧ bytes_seq z k) ∧ ((linux_amd64_count k r ∧ d = bytes_slice z mz r ∧ h = q) ∨ (linux_amd64_error r ∧ d = bytes_empty ∧ h = ym_deps D f)) ∧ ((F = linux_amd64_read f a n ∧ e = linux_amd64_readEvent x k r d) ∨ (F = linux_amd64_list f a n ∧ e = linux_amd64_listEvent x k r d)) ∧ q = union_class (ym_deps D f) (union_class (ym_deps D a) (ym_deps D n)) ∧ ym_fill p k z (union_class h (ym_new N u1)) C w ∧ U = ym_state (yb_set G X (pr (yb_bv u40) r)) (ym_deps_set D X (ym_new N u1)) C E (bytes_cat S N (bytes_cat (ym_emit y e q C) u2 w)) (pAdd N (pAdd u2 k)) J))")
		(def F ym_write_step ((M G D C E S N X F J U class) (dummy f a n x p k r y z w q h set)) wff
			#"∃ f ∃ a ∃ n ∃ x ∃ p ∃ k ((F = linux_amd64_write f a n ∧ yb_at G f (yb_bv u40) x ∧ yb_at G a (yb_bv u40) p ∧ yb_at G n (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k) ∧ ∃ r ∃ y ∃ z ∃ w ∃ q ∃ h ((ym_running y ∧ ((linux_amd64_count k r ∧ h = q) ∨ (linux_amd64_error r ∧ h = ym_deps D f))) ∧ q = union_class (ym_deps D f) (union_class (ym_deps D a) (ym_deps D n)) ∧ ym_take p k z h C w ∧ U = ym_state (yb_set G X (pr (yb_bv u40) r)) (ym_deps_set D X (ym_new (pAdd N k) u1)) C E (bytes_cat S N (bytes_cat w k (ym_emit y (linux_amd64_writeEvent x z r) (union_class q (ym_new N k)) C))) (pAdd N (pAdd k u2)) J))")
		(def F ym_exit_step ((G D C E S N K U class) (dummy c x y set)) wff
			#"∃ c ∃ x ∃ y ((K = linux_amd64_exit c ∧ yb_at G c (yb_bv u40) x) ∧ ym_running y ∧ U = ym_state G D C E (bytes_cat S N (ym_emit y (linux_amd64_exitEvent x) (ym_deps D c) C)) (pAdd N u2) mz)")
		(def F ym_let_step ((P L M G D C E S N X F J U class) (dummy i v r a k l o p y w m set)) wff
			#"∃ v ∃ r (ym_pure P L F G D v r ∧ U = ym_state (yb_set G X v) (ym_deps_set D X r) C E S N J) ∨ ∃ v ∃ r (ym_false P L F G v ∧ r = {i | ∃ a ((ym_int_name F a ∨ ym_ptr_name F a) ∧ pair a i ∈ D)} ∧ U = ym_state (yb_set G X v) (ym_deps_set D X r) C u1 S N J) ∨ ∃ a ∃ k ∃ l ∃ o ∃ p ((F = ym_load a k l o ∧ yb_at G a (yb_bv u40) p) ∧ (ym_access p k l o ∧ ym_mapped M p k ∧ ym_load_order o) ∧ ∃ y ∃ w ∃ m (yb_bits (pMul u8 k) y ∧ ym_actions kind_read p k o y empty_class (ym_deps D a) C w m ∧ U = ym_state (yb_set G X (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set D X (ym_new N m)) C E (bytes_cat S N w) (pAdd N m) J))")
		(def F ym_do_step ((M G D C E S N F J U class) (dummy a k l b o p y w m set)) wff
			#"∃ a ∃ k ∃ l ∃ b ∃ o ∃ p ∃ y ((F = ym_store a k l b o ∧ yb_at G a (yb_bv u40) p ∧ yb_at G b (yb_bv (pMul u8 k)) y ∧ yb_bits (pMul u8 k) y) ∧ (ym_access p k l o ∧ ym_mapped M p k ∧ ym_store_order o) ∧ ∃ w ∃ m (ym_actions kind_write p k o y (ym_deps D b) (ym_deps D a) C w m ∧ U = ym_state G D C E (bytes_cat S N w) (pAdd N m) J))")
		(def F ym_step ((P L M class) (dummy s u g d c e t n k x f j i a b w z set)) class
			#"relation s u ( ∃ g ∃ d ∃ c ∃ e ∃ t ∃ n ∃ k (s = ym_state g d c e t n k ∧ ( ∃ x ∃ f ∃ j (k = yb_let x f j ∧ ((ym_let_step P L M g d c e t n x f j u ∨ ym_update_step M g d c e t n x f j u) ∨ (ym_mmap_step g d c e t n x f j u ∨ ym_munmap_step g d c e t n x f j u) ∨ (ym_read_step M g d c e t n x f j u ∨ ym_write_step M g d c e t n x f j u))) ∨ ym_exit_step g d c e t n k u ∨ ∃ f ∃ j (k = yb_do f j ∧ ((ym_do_step M g d c e t n f j u ∨ ym_fence_step g d c e t n f j u) ∨ ym_forget_step M g d c e t n f j u)) ∨ ∃ x ∃ i ∃ j (k = yb_branch x i j ∧ ∃ z ((yb_at g x (yb_bv u1) u1 ∧ z = i ∨ yb_at g x (yb_bv u1) mz ∧ z = j) ∧ u = ym_state g d (union_class c (ym_deps d x)) e t n z)) ∨ ∃ a ∃ j (yb_argsOk g a ∧ ( ∃ b (k = yb_jump b a ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P ∧ u = ym_state (yb_args g a) (ym_deps_args d a) c e t n j) ∨ ∃ x ∃ w (k = yb_jumpInd x a ∧ (yb_at g x (yb_code (yb_types (yb_args g a))) w ∧ yb_blockAt P L (yb_types (yb_args g a)) w j) ∧ u = ym_state (yb_args g a) (ym_deps_args d a) (union_class c (ym_deps d x)) e t n j))))))")
		(def F ym_start ((K class)) class
			#"ym_state empty_class empty_class empty_class mz empty_class mz K")
		(def F ym_at ((P L M B class) (s set) (dummy k u set)) wff
			#"∃ k ∃ u (pr B (pr mz k) ∈ P ∧ u = ym_start k ∧ reaches (ym_step P L M) u s)")
		(def F ym_stuck ((P L M class) (s set) (dummy u g d c e t n set)) wff
			#"¬ (∃ u related (ym_step P L M) s u) ∧ ¬ (∃ g ∃ d ∃ c ∃ e ∃ t ∃ n s = ym_state g d c e t n mz)")
		(def F ym_wrong ((S class) (dummy g d c t n k set)) wff
			#"∃ g ∃ d ∃ c ∃ t ∃ n ∃ k S = ym_state g d c u1 t n k")))
