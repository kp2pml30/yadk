(define-library (model yair raw run)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw thread) F) model/yair/raw/thread:)
		(prefix (only (model memory raw raw) F) model/memory/raw/raw:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/run"))
		(import-unit F model/yair/raw/thread:F)
		(import-unit F model/memory/raw/raw:F)
		(def F ym_fits ((G T S N F class) (dummy a b i j z l d q c set)) wff
			#"seq_of F N (ex_thread G T) ∧ ∀ a (a ∈ ex_thread G T → ∃ i bytes_at F i a) ∧ ∀ i ∀ j ∀ a ∀ b (bytes_at F i a ∧ bytes_at F j b → (paLT i j ↔ related (ex_po G) a b)) ∧ ∀ i ∀ a (bytes_at F i a → ∃ z ∃ l ∃ d ∃ q ∃ c ((bytes_at S i z ∧ z = ym_action l d q c) ∧ l = ex_label G a ∧ ∀ j ∀ b (bytes_at F j b → (related (imm_data G) b a ↔ j ∈ d) ∧ (related (imm_addr G) b a ↔ j ∈ q) ∧ (related (imm_ctrl G) b a ↔ j ∈ c))))")
		(def F ym_thread_at ((P L M G T B class) (s set) (dummy g d c e w n k f set)) wff
			#"ym_at P L M B s ∧ ∃ g ∃ d ∃ c ∃ e ∃ w ∃ n ∃ k ∃ f (s = ym_state g d c e w n k ∧ ym_fits G T w n f)")
		(def F ym_init ((G M class) (dummy x a k v set)) wff
			#"∀ x (x ∈ ex_init G → ∃ a ∃ v (ex_val G x = v ∧ ( (ex_loc G x = ym_octet a ∧ bytes_at M a v) ∨ ∃ k (ex_loc G x = ym_word a k ∧ yb_bits (pMul u8 k) v ∧ bytes_seq (bytes_slice M a k) k ∧ bytes_slice M a k = mem_raw_le k v))))")
		(def F ym_no_updates ((G class)) wff
			#"ex_rmw G = empty_class ∧ imm_casdep G = empty_class ∧ imm_Wstrong G = empty_class")
		(def F ym_wf ((P T M class) (dummy t b k p a v l set)) wff
			#"∀ p (p ∈ T → ∃ t ∃ b (p = pair t b ∧ ¬ t = tid_init ∧ value T t = b ∧ value_defined T t ∧ ∃ k pr b (pr mz k) ∈ P)) ∧ ∀ p (p ∈ M → ∃ a ∃ v (p = pair a v ∧ word_below word_mod64 a ∧ word_below word_mod8 v ∧ value_defined M a)) ∧ ∃ l yb_layout P l")
		(def F ym_runs ((P L T M G class) (dummy t x b s set)) wff
			#"(raw_consistent G ∧ ym_init G M) ∧ ym_no_updates G ∧ ∀ t (¬ t = tid_init ∧ (∃ x x ∈ ex_thread G t) → ∃ b pair t b ∈ T) ∧ ∀ t ∀ b (pair t b ∈ T → ¬ t = tid_init ∧ ∃ s ym_thread_at P L M G t b s)")
		(def F ym_overlap ((L M class) (dummy a k b n set)) wff
			#"∃ a ∃ k ∃ b (((L = ym_octet b ∧ M = ym_word a k) ∨ (L = ym_word a k ∧ M = ym_octet b)) ∧ (¬ paLT b a ∧ paLT b (pAdd a k))) ∨ ∃ a ∃ k ∃ b ∃ n ((L = ym_word a k ∧ M = ym_word b n) ∧ (¬ L = M ∧ (paLT a (pAdd b n) ∧ paLT b (pAdd a k))))")
		(def F ym_mixed ((G class) (dummy x y set)) wff
			#"∃ x ∃ y (((x ∈ ex_access G ∧ ¬ x ∈ ex_init G) ∧ (y ∈ ex_access G ∧ ¬ y ∈ ex_init G)) ∧ ym_overlap (ex_loc G x) (ex_loc G y))")
		(def F ym_ub ((P T M class) (dummy l g t b s set)) wff
			#"∃ l ∃ g ((yb_layout P l ∧ ym_runs P l T M g) ∧ (raw_ub g ∨ ym_mixed g ∨ ∃ t ∃ b ∃ s (pair t b ∈ T ∧ ym_thread_at P l M g t b s ∧ (ym_stuck P l M s ∨ ym_wrong s))))")))
