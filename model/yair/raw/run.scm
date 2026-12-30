(define-library (model yair raw run)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw thread) F) model/yair/raw/thread:)
		(prefix (only (model memory raw reuse) F) model/memory/raw/reuse:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/run"))
		(import-unit F model/yair/raw/thread:F)
		(import-unit F model/memory/raw/reuse:F)
		(def F ym_fits ((G T S N F class) (dummy a b i j z l d q c set)) wff
			#"seq_of F N (ex_thread G T) ∧ ∀ a (a ∈ ex_thread G T → ∃ i bytes_at F i a) ∧ ∀ i ∀ j ∀ a ∀ b (bytes_at F i a ∧ bytes_at F j b → (paLT i j ↔ related (ex_po G) a b)) ∧ ∀ i ∀ a (bytes_at F i a → ∃ z ∃ l ∃ d ∃ q ∃ c ((bytes_at S i z ∧ z = ym_action l d q c) ∧ l = ex_label G a ∧ ∀ j ∀ b (bytes_at F j b → ((related (imm_data G) b a ↔ j ∈ d ∧ ¬ a ∈ ex_R G) ∧ (related (imm_casdep G) b a ↔ j ∈ d ∧ a ∈ ex_R G)) ∧ (related (imm_addr G) b a ↔ j ∈ q) ∧ (related (imm_ctrl G) b a ↔ j ∈ c))))")
		(def F ym_thread_at ((P L M G T B class) (s set) (dummy g d c e w n k f set)) wff
			#"ym_at P L M B s ∧ ∃ g ∃ d ∃ c ∃ e ∃ w ∃ n ∃ k ∃ f (s = ym_state g d c e w n k ∧ ym_fits G T w n f)")
		(def F ym_domain ((M class) (dummy a set)) class
			#"{a | value_defined M a}")
		(def F ym_init ((G M class) (dummy x a k v i b set)) wff
			#"∀ x (x ∈ ex_init G → ∃ v (ex_val G x = v ∧ (∃ a (ex_loc G x = ym_octet a ∧ (bytes_at M a v ∨ (¬ value_defined M a ∧ word_below word_mod8 v))) ∨ ∃ a ∃ k (ex_loc G x = ym_word a k ∧ yb_bits (pMul u8 k) v ∧ ∀ i ∀ b (word_below k i ∧ pair (pAdd a i) b ∈ M → word_octet v i b)) ∨ (ex_loc G x = ym_space ∧ v = ym_domain M) ∨ (ex_loc G x = ym_io ∧ v = mz))))")
		(def F ym_maps ((G A class) (x set)) wff
			#"(x ∈ ex_W G ∧ ex_loc G x = ym_space) ∧ A ∈ ex_val G x")
		(def F ym_unmaps ((G A class) (x set)) wff
			#"(x ∈ ex_W G ∧ ex_loc G x = ym_space) ∧ ¬ A ∈ ex_val G x")
		(def F ym_ever ((G M class) (dummy a v x set)) class
			#"union_class M (relationClass a v (v = mz ∧ ¬ value_defined M a ∧ ∃ x ym_maps G a x))")
		(def F ym_touches ((G A class) (a set) (dummy p k set)) wff
			#"ex_loc G a = ym_octet A ∨ ∃ p ∃ k (ex_loc G a = ym_word p k ∧ A ∈ ym_window p k)")
		(def F ym_live ((G M A class) (a set) (dummy m u set)) wff
			#"(value_defined M A ∧ ∀ u (ym_unmaps G A u → related (imm_hb G) a u)) ∨ ∃ m ((ym_maps G A m ∧ related (raw_seen G) m a) ∧ ∀ u (ym_unmaps G A u ∧ related (ex_mo G) m u → related (imm_hb G) a u))")
		(def F ym_loose ((G M class) (dummy x a set)) wff
			#"∃ x ∃ a ((raw_own G x ∧ ym_touches G a x) ∧ ¬ ym_live G M a x)")
		(def F ym_no_strong ((G class)) wff
			#"imm_Wstrong G = empty_class")
		(def F ym_wf ((P T M class) (dummy t b k p a v l set)) wff
			#"∀ p (p ∈ T → ∃ t ∃ b (p = pair t b ∧ ¬ t = tid_init ∧ value T t = b ∧ value_defined T t ∧ ∃ k pr b (pr mz k) ∈ P)) ∧ ∀ p (p ∈ M → ∃ a ∃ v (p = pair a v ∧ word_below word_mod64 a ∧ word_below word_mod8 v ∧ value_defined M a)) ∧ ∃ l yb_layout P l")
		(def F ym_runs ((P L T M G class) (dummy t x b s set)) wff
			#"(raw_consistent G ∧ ym_init G M) ∧ ym_no_strong G ∧ ∀ t (¬ t = tid_init ∧ (∃ x x ∈ ex_thread G t) → ∃ b pair t b ∈ T) ∧ ∀ t ∀ b (pair t b ∈ T → ¬ t = tid_init ∧ ∃ s ym_thread_at P L (ym_ever G M) G t b s)")
		(def F ym_trace ((G H class) (dummy x y set)) wff
			#"(H = mz ∧ ¬ ∃ x (x ∈ ex_W G ∧ ex_loc G x = ym_io)) ∨ ∃ x ((x ∈ ex_W G ∧ ex_loc G x = ym_io) ∧ ex_val G x = H ∧ ¬ ∃ y related (ex_mo G) x y)")
		(def F ym_traces ((P T M class) (dummy h l g set)) class
			#"{h | ∃ l ∃ g ((yb_layout P l ∧ ym_runs P l T M g) ∧ ym_trace g h)}")
		(def F ym_overlap ((L M class) (dummy a k b n set)) wff
			#"∃ a ∃ k ∃ b (((L = ym_octet b ∧ M = ym_word a k) ∨ (L = ym_word a k ∧ M = ym_octet b)) ∧ (¬ paLT b a ∧ paLT b (pAdd a k))) ∨ ∃ a ∃ k ∃ b ∃ n ((L = ym_word a k ∧ M = ym_word b n) ∧ (¬ L = M ∧ (paLT a (pAdd b n) ∧ paLT b (pAdd a k))))")
		(def F ym_shared ((dummy x y set)) class #"relation x y (ym_overlap x y)")
		(def F ym_ub ((P T M class) (dummy l g t b s set)) wff
			#"∃ l ∃ g ((yb_layout P l ∧ ym_runs P l T M g) ∧ ((raw_ub g ∨ raw_reuse g ym_shared ∨ ym_loose g M) ∨ ∃ t ∃ b ∃ s (pair t b ∈ T ∧ ym_thread_at P l (ym_ever g M) g t b s ∧ (ym_stuck P l (ym_ever g M) s ∨ ym_wrong s))))")))
