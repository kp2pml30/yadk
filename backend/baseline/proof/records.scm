(define-library (backend baseline proof records)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw thread) F) model/yair/raw/thread:)
		(prefix (only (bootstrap sx enc ind) F) bootstrap/sx/enc/ind:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/records"))
		(import-unit F model/yair/raw/thread:F)
		(import-unit F bootstrap/sx/enc/ind:F)
		(def F br_word ((O P J X class)) wff
			#"mem_raw_loadRel O (pAdd P (pMul u8 J)) u8 X")
		(def F br_put ((I N A B C D V class)) class
			#"pr I (pr N (pr A (pr B (pr C (pr D V)))))")
		(def F br_record ((O P R E Q class) (dummy i n a b c d v set)) wff
			#"Q = pAdd (pAdd P u40) (pMul u8 E) ∧ ∃ i ∃ n ∃ a ∃ b ∃ c ∃ d ∃ v (R = br_put i n a b c d v ∧ ( ((br_word O P mz i ∧ br_word O P u1 n) ∧ (br_word O P u2 E ∧ br_word O P (Tb1 u1) a)) ∧ ((br_word O P u4 b ∧ br_word O P (Tb1 u2) c) ∧ (br_word O P (Tb0 (Tb1 u1)) d ∧ br_word O P (Tb1 (Tb1 u1)) v))))")
		(def F br_item ((O P J X class)) wff
			#"br_word O P (pAdd u8 J) X")
		(def F br_row ((A E class) (dummy k t w set)) wff
			#"∀ w (w ∈ A → ∃ k ∃ t (word_below E k ∧ w = pr (ms k) t)) ∧ ∀ k (word_below E k → ∃ t ∀ w (pr (ms k) w ∈ A ↔ w = t))")
		(def F br_names ((O P A E class) (dummy k x set)) wff
			#"br_row A E ∧ ∀ k (word_below E k → ∃ x (br_item O P k x ∧ pr (ms k) x ∈ A))")
		(def F br_width ((N class)) wff
			#"pNat N ∧ (paLT mz N ∧ ¬ paLT u40 N)")
		(def F br_kind ((T X class) (dummy s set)) wff
			#"(T = yb_bv X ∧ br_width X) ∨ (∃ s T = yb_code s ∧ X = mz)")
		(def F br_binary ((I W F A B N M class)) wff
			#"((I = Tb1 u1 ∧ F = yb_add A B) ∨ (I = u4 ∧ F = yb_sub A B) ∨ (I = Tb1 (Tb1 (Tb1 u2)) ∧ F = yb_mul A B)) ∧ (W = N ∧ M = N) ∨ ((I = Tb1 u2 ∧ F = yb_eq A B) ∨ (I = Tb0 (Tb1 u1) ∧ F = yb_ltu A B)) ∧ (W = mz ∧ M = u1) ∨ ((I = Tb0 (Tb0 (Tb0 (Tb1 u1))) ∧ F = yb_divu A B) ∨ (I = Tb1 (Tb0 (Tb0 (Tb1 u1))) ∧ F = yb_remu A B)) ∧ (W = mz ∧ M = N) ∨ yb_wide N ∧ ( ((I = Tb0 (Tb1 (Tb0 (Tb1 u1))) ∧ F = yb_and A B) ∨ (I = Tb1 (Tb1 (Tb0 (Tb1 u1))) ∧ F = yb_or A B) ∨ (I = Tb0 (Tb0 (Tb1 (Tb1 u1))) ∧ F = yb_xor A B)) ∧ (W = mz ∧ M = N) ∨ ((I = Tb1 (Tb0 (Tb1 (Tb1 u1))) ∧ F = yb_shlBy A B) ∨ (I = Tb0 (Tb1 (Tb1 (Tb1 u1))) ∧ F = yb_lshrBy A B) ∨ (I = Tb1 (Tb1 (Tb1 (Tb1 u1))) ∧ F = yb_ashrBy A B) ∨ (I = Tb1 (Tb1 u8) ∧ F = yb_divs A B) ∨ (I = Tb0 (Tb0 (Tb1 u4)) ∧ F = yb_rems A B)) ∧ (W = N ∧ M = N) ∨ (I = Tb1 u10 ∧ F = yb_lts A B) ∧ (W = N ∧ M = u1))")
		(def F br_unary ((I W V F A N M class)) wff
			#"((I = Tb1 (Tb1 u1) ∧ (F = yb_zext M A ∧ ¬ paLT M N)) ∨ (I = u8 ∧ (F = yb_trunc M A ∧ ¬ paLT N M))) ∧ ((W = M ∧ V = mz) ∧ br_width M) ∨ (I = Tb1 u4 ∧ F = yb_shl V A) ∧ (W = N ∧ M = N) ∨ (I = Tb0 (Tb1 u2) ∧ F = yb_lshr V A) ∧ (W = mz ∧ M = N) ∨ (I = u20 ∧ F = yb_ashr V A) ∧ ((W = N ∧ M = N) ∧ yb_wide N) ∨ (I = Tb0 (Tb1 u8) ∧ F = yb_sext M A) ∧ ((W = M ∧ V = mz) ∧ (N = u20 ∧ M = u40))")
		(def F br_align ((K O L class)) wff
			#"(O = ord_na ∧ L = u1) ∨ (¬ O = ord_na ∧ L = K)")
		(def F br_long ((G A class)) wff
			#"pr A (yb_bv u40) ∈ G")
		(def F br_octets ((G K A class)) wff
			#"pr A (yb_bv (pMul u8 K)) ∈ G")
		(def F br_update_order ((O class)) wff
			#"(O = ord_rlx ∨ O = ord_acq) ∨ (O = ord_rel ∨ O = ord_acqrel)")
		(def F br_update_kind ((T class)) wff
			#"(T = mz ∨ T = u1) ∨ (T = u2 ∨ T = Tb1 u1)")
		(def F br_op ((P G X F R T class) (dummy a b c i w n m k l s o q t v set)) wff
			#"(∃ n ∃ k ((F = yb_const n k ∧ yb_bits n k) ∧ (R = br_put u1 n X mz mz mz k ∧ T = yb_bv n)) ∨ ∃ b ∃ s ∃ k ((F = yb_addr b ∧ pr b (pr s k) ∈ P) ∧ (R = br_put u2 mz X b mz mz mz ∧ T = yb_code s)) ∨ ∃ a ∃ b ∃ i ∃ w ∃ n ∃ m ((br_binary i w F a b n m ∧ (pr a (yb_bv n) ∈ G ∧ pr b (yb_bv n) ∈ G)) ∧ (R = br_put i w X a b mz mz ∧ T = yb_bv m)) ∨ ∃ a ∃ i ∃ w ∃ n ∃ m ∃ v ((br_unary i w v F a n m ∧ pr a (yb_bv n) ∈ G) ∧ (R = br_put i w X a mz mz v ∧ T = yb_bv m)) ∨ ∃ a ∃ s ((F = code_ptr_word a ∧ pr a (yb_code s) ∈ G) ∧ (R = br_put (Tb1 (Tb1 u2)) mz X a mz mz mz ∧ T = yb_bv u40)) ∨ ∃ a ∃ s ((F = code_ptr_code s a ∧ br_long G a) ∧ (R = br_put (Tb0 (Tb0 (Tb1 u1))) mz X a mz mz mz ∧ T = yb_code s))) ∨ ∃ a ∃ k ((br_long G a ∧ ym_size k) ∧ T = yb_bv (pMul u8 k) ∧ ( ∃ l ∃ o ((F = ym_load a k l o ∧ (ym_load_order o ∧ br_align k o l)) ∧ R = br_put (Tb1 (Tb0 (Tb1 u1))) k X a mz mz o) ∨ ∃ b (br_octets G k b ∧ ( ∃ c ∃ o ∃ q (((F = ym_cas a k b c o q ∧ br_octets G k c) ∧ (br_update_order o ∧ (q = ord_rlx ∨ q = ord_acq))) ∧ R = br_put (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))) k X a b c (pAdd o (pMul u8 q))) ∨ ∃ t ∃ o ((F = ym_rmw t a k b o ∧ (br_update_order o ∧ br_update_kind t)) ∧ R = br_put (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))) k X a b mz (pAdd o (pMul u8 t))))))) ∨ T = yb_bv u40 ∧ ∃ a (br_long G a ∧ ( (F = linux_amd64_mmap a ∧ R = br_put (Tb0 (Tb1 u4)) mz X a mz mz mz) ∨ ∃ b (br_long G b ∧ ( (F = ym_munmap a b ∧ R = br_put u10 mz X a b mz (Tb1 (Tb1 u2))) ∨ ∃ c (br_long G c ∧ ( (F = linux_amd64_read a b c ∧ R = br_put u10 mz X a b c mz) ∨ (F = linux_amd64_list a b c ∧ R = br_put u10 mz X a b c (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 u1)))))))) ∨ (F = linux_amd64_write a b c ∧ (R = br_put (Tb1 u8) mz X a b c mz ∨ R = br_put u10 mz X a b c u1))))))))")
		(def F br_do ((G F R class) (dummy a b k l o set)) wff
			#"∃ a (br_long G a ∧ ( ∃ b ∃ k ∃ l ∃ o (((F = ym_store a k l b o ∧ ym_size k) ∧ ((ym_store_order o ∧ br_align k o l) ∧ br_octets G k b)) ∧ R = br_put (Tb0 (Tb1 (Tb1 u1))) k mz a b mz o) ∨ ∃ b ((F = ym_forget a b ∧ br_long G b) ∧ R = br_put (Tb1 (Tb1 (Tb1 u1))) mz mz a b mz mz))) ∨ ∃ o ((F = ym_fence o ∧ ym_fence_order o) ∧ R = br_put (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))) mz mz mz mz mz o)")
		(def F br_goes ((G A S E class) (dummy p x t set)) wff
			#"br_row S E ∧ ∀ p ∀ x ∀ t (pr p x ∈ A ∧ pr p t ∈ S → pr x t ∈ G)")
		(def F br_end ((O P W G K Q class) (dummy a b c e s k set)) wff
			#"∃ a ∃ e (( ∃ b ∃ s ∃ k ((K = yb_jump b a ∧ (pr b (pr s k) ∈ W ∧ br_goes G a s e)) ∧ br_record O P (br_put (Tb0 (Tb0 (Tb1 u2))) mz mz b mz mz mz) e Q) ∨ ∃ c ∃ s ((K = yb_jumpInd c a ∧ (pr c (yb_code s) ∈ G ∧ br_goes G a s e)) ∧ br_record O P (br_put (Tb1 (Tb0 (Tb1 u2))) mz mz c mz mz mz) e Q)) ∧ br_names O P a e) ∨ ∃ c ((K = linux_amd64_exit c ∧ br_long G c) ∧ br_record O P (br_put (Tb0 (Tb1 (Tb1 u2))) mz mz c mz mz mz) mz Q)")
		(def F br_is_body ((P D G K Q E class)) class
			#"pr mz (pr (pr P D) (pr (pr G K) (pr Q E)))")
		(def F br_is_blocks ((P D Q E class)) class
			#"pr u1 (pr (pr P D) (pr Q E))")
		(def F br_head ((O P W B S K Q class) (dummy e j t x w set)) wff
			#"∃ e ((∀ w (pr B w ∈ W ↔ w = pr S K) ∧ br_record O P (br_put mz mz mz B mz mz mz) e Q) ∧ (br_row S e ∧ ∀ j ∀ t (word_below e j ∧ pr (ms j) t ∈ S → ∃ x (br_item O P j x ∧ br_kind t x))))")
		(def F br_rule ((O W class) (dummy i y p d g k q e x f r t j u c v h b s set)) class
			#"relationClass i y ( (∃ p ∃ d ∃ g ∃ k ∃ q (br_end O p W g k q ∧ y = br_is_body p d g k q d) ∨ ∃ p ∃ d ∃ g ∃ x ∃ f ∃ k ∃ q ∃ e ∃ r ∃ t ∃ u (((br_op W g x f r t ∧ br_record O p r mz u) ∧ br_is_body u d (yb_set g x t) k q e ∈ i) ∧ y = br_is_body p d g (yb_let x f k) q e) ∨ ∃ p ∃ d ∃ g ∃ f ∃ k ∃ q ∃ e ∃ r ∃ u (((br_do g f r ∧ br_record O p r mz u) ∧ br_is_body u d g k q e ∈ i) ∧ y = br_is_body p d g (yb_do f k) q e) ∨ ∃ p ∃ d ∃ g ∃ x ∃ k ∃ j ∃ q ∃ e ∃ u ∃ v ∃ c ∃ h ∃ b (((pr x (yb_bv u1) ∈ g ∧ br_record O p (br_put (Tb1 (Tb1 u4)) mz mz x mz mz mz) mz u) ∧ (br_is_body u d g k v c ∈ i ∧ (br_is_blocks v c h b ∈ i ∧ br_is_body h b g j q e ∈ i))) ∧ y = br_is_body p d g (yb_branch x k j) q e)) ∨ (∃ p ∃ d y = br_is_blocks p d p d ∨ ∃ p ∃ d ∃ b ∃ s ∃ k ∃ u ∃ v ∃ c ∃ q ∃ e (((¬ pr b mz ∈ d ∧ br_head O p W b s k u) ∧ (br_is_body u (yb_set d b mz) s k v c ∈ i ∧ br_is_blocks v c q e ∈ i)) ∧ y = br_is_blocks p d q e)))")
		(def F br_header ((O N T S class)) wff
			#"((br_word O mz mz u1 ∧ br_word O mz u1 N) ∧ (br_word O mz u2 mz ∧ br_word O mz (Tb1 u1) T)) ∧ ((br_word O mz u4 mz ∧ br_word O mz (Tb1 u2) S) ∧ (br_word O mz (Tb0 (Tb1 u1)) mz ∧ br_word O mz (Tb1 (Tb1 u1)) mz))")
		(def F br_program ((O Z W N T class) (dummy s d k q v w set)) wff
			#"((bytes_seq O Z ∧ ∃ s br_header O N T s) ∧ ∀ w (w ∈ W → ∃ k ∃ v (w = pr k v ∧ word_below N k))) ∧ (∃ q br_record O u40 (br_put mz mz mz mz mz mz mz) mz q ∧ ∃ d (∀ k (pr k mz ∈ d ↔ word_below N k) ∧ sx_ind (br_rule O W) (br_is_blocks u40 empty_class Z d)))")))
