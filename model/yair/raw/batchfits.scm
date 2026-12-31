(define-library (model yair raw batchfits)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw batchfitsedges) F) model/yair/raw/batchfitsedges:)
		(prefix (only (model yair raw fits) F) model/yair/raw/fits:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/batchfits"))
		(import-unit F model/yair/raw/batchfitsedges:F)
		(import-unit F model/yair/raw/fits:F)
		(theorem F yg_fit_seq ((G class) (t set) (M W N class))
			#"yg_base G t M W N → seq_of (yg_number t N) N (ex_thread G t)"
			'(sylc (!! yg_number_seq i a) yg_base_nat (!! iald i (!! iald a yg_base_own_at))))
		(theorem F yg_fit_number ((G class) (t set) (M W N class) (a set) (bound i set))
			#"yg_base G t M W N → a ∈ ex_thread G t → ∃ i bytes_at (yg_number t N) i a"
			(proof
				(h #"word_below N i ∧ yc_right a = i ∧ a = pair t i → bytes_at (yg_number t N) i a" (Lsyl (bi2i yg_number_at) (iand anll anr)))
				(syl6 (!! eximi i h) (!! yg_base_own_index i))))
		# The five projections of the event give the label of its action
		(theorem F yg_fit_label ((G class) (t set) (M W N class) (a set))
			#"yg_base G t M W N → a ∈ ex_E G → ex_label G a = pair (yc_kind (yg_action M W a)) (pair (yc_loc (yg_action M W a)) (pair (yc_ord (yg_action M W a)) (pair (yc_val (yg_action M W a)) (yc_excl (yg_action M W a)))))"
			'(exp (sylc pair_eq (imp yg_base_kind) (sylc pair_eq (imp yg_base_loc)
				(sylc pair_eq (imp (Lsyl yg_batch_ord yg_base_batch)) (sylc pair_eq (imp yg_base_val) (imp (Lsyl yg_batch_excl yg_base_batch))))))))
		(theorem F yg_fit_label_at ((G class) (t set) (M W N B C class) (a z set))
			#"yg_base G t M W N ∧ a ∈ ex_thread G t → yg_action M W a = z → ym_action_ok z B C → yc_label z = ex_label G a"
			(proof
				(e #"yg_base G t M W N ∧ a ∈ ex_thread G t → ex_label G a = pair (yc_kind (yg_action M W a)) (pair (yc_loc (yg_action M W a)) (pair (yc_ord (yg_action M W a)) (pair (yc_val (yg_action M W a)) (yc_excl (yg_action M W a)))))" (imp (syl5 (Lsyl anl (bi1i in_ex_thread)) yg_fit_label)))
				(c #"yg_action M W a = z → pair (yc_kind (yg_action M W a)) (pair (yc_loc (yg_action M W a)) (pair (yc_ord (yg_action M W a)) (pair (yc_val (yg_action M W a)) (yc_excl (yg_action M W a))))) = pair (yc_kind z) (pair (yc_loc z) (pair (yc_ord z) (pair (yc_val z) (yc_excl z))))" (by congr))
				(exp (exp (mEqTrd (anwr yc_label_is) (opsSym (anwl (mEqTrd (anwl e) (anwr c)))))))))
		(def F local yg_fit_action ((G F W class) (i a set) (dummy z l d q c j b set)) wff
			#"∃ z ∃ l ∃ d ∃ q ∃ c ((bytes_at W i z ∧ z = ym_action l d q c) ∧ l = ex_label G a ∧ ∀ j ∀ b (bytes_at F j b → yg_fit_deps G d q c a j b))")
		# Name the projections by sets for the witnesses of ym_fits
		(theorem F yg_fit_action_of ((G F W class) (i a z set) (bound j b set))
			#"(bytes_at W i z ∧ z = ym_action (yc_label z) (yc_data z) (yc_addr z) (yc_ctrl z)) ∧ yc_label z = ex_label G a ∧ ∀ j ∀ b (bytes_at F j b → yg_fit_deps G (yc_data z) (yc_addr z) (yc_ctrl z) a j b) → yg_fit_action G F W i a"
			(proof
				(m #"(bytes_at W i z ∧ z = ym_action l d q c) ∧ l = ex_label G a ∧ ∀ j ∀ b (bytes_at F j b → yg_fit_deps G d q c a j b) → (bytes_at W i z ∧ z = ym_action l d q c) ∧ l = ex_label G a ∧ ∀ j ∀ b (bytes_at F j b → yg_fit_deps G d q c a j b)" Lid)
				(p #"(bytes_at W i z ∧ z = ym_action l d q c) ∧ l = ex_label G a ∧ ∀ j ∀ b (bytes_at F j b → yg_fit_deps G d q c a j b) → yg_fit_action G F W i a" (by exi m z l d q c))
				(e #"l = yc_label z ∧ d = yc_data z ∧ q = yc_addr z ∧ c = yc_ctrl z → ((bytes_at W i z ∧ z = ym_action l d q c) ∧ l = ex_label G a ∧ ∀ j ∀ b (bytes_at F j b → yg_fit_deps G d q c a j b) ↔ (bytes_at W i z ∧ z = ym_action (yc_label z) (yc_data z) (yc_addr z) (yc_ctrl z)) ∧ yc_label z = ex_label G a ∧ ∀ j ∀ b (bytes_at F j b → yg_fit_deps G (yc_data z) (yc_addr z) (yc_ctrl z) a j b))" (by congr))
				(h #"l = yc_label z ∧ d = yc_data z ∧ q = yc_addr z ∧ c = yc_ctrl z → (bytes_at W i z ∧ z = ym_action (yc_label z) (yc_data z) (yc_addr z) (yc_ctrl z)) ∧ yc_label z = ex_label G a ∧ ∀ j ∀ b (bytes_at F j b → yg_fit_deps G (yc_data z) (yc_addr z) (yc_ctrl z) a j b) → yg_fit_action G F W i a" (syl6 p (bi2d e)))
				(ax_mp yc_ctrl_set (!! eex c (ax_mp yc_addr_set (!! eex q (ax_mp yc_data_set (!! eex d (ax_mp yc_label_set (!! eex l (exp (exp (exp h)))))))))))))
		(theorem F yg_fit_deps_z ((G class) (t set) (M W N class) (a z set) (bound j b set))
			#"yg_base G t M W N ∧ a ∈ ex_thread G t → yg_action M W a = z → ∀ j ∀ b (bytes_at (yg_number t N) j b → yg_fit_deps G (yc_data z) (yc_addr z) (yc_ctrl z) a j b)"
			(proof
				(c #"yg_action M W a = z → (yg_fit_deps G (yc_data (yg_action M W a)) (yc_addr (yg_action M W a)) (yc_ctrl (yg_action M W a)) a j b ↔ yg_fit_deps G (yc_data z) (yc_addr z) (yc_ctrl z) a j b)" (by congr))
				(h #"yg_base G t M W N ∧ a ∈ ex_thread G t ∧ yg_action M W a = z → bytes_at (yg_number t N) j b → yg_fit_deps G (yc_data z) (yc_addr z) (yc_ctrl z) a j b" (exp (mpbid (anwl (anwr c)) (sylc yg_fit_deps_at anll anr))))
				(exp (!! iald j (!! iald b h)))))
		(theorem F yg_fit_at ((G class) (t set) (M W N D C class) (i a set))
			#"yg_base G t M W N ∧ ym_deps_ok D C W N → bytes_at (yg_number t N) i a → yg_fit_action G (yg_number t N) W i a"
			(proof
				(n #"bytes_at (yg_number t N) i a → word_below N i ∧ a = pair t i" (bi1i yg_number_at))
				(o #"yg_base G t M W N → bytes_at (yg_number t N) i a → a ∈ ex_thread G t" (syl5 n yg_base_own_at))
				(u #"yg_base G t M W N ∧ ym_deps_ok D C W N ∧ bytes_at (yg_number t N) i a → ∃ z bytes_at W i z" (sylc (!! seq_total z) (anwll yg_base_seq) (anwr (anld n))))
				(v #"yg_base G t M W N ∧ ym_deps_ok D C W N ∧ bytes_at (yg_number t N) i a ∧ bytes_at W i z → yg_action M W a = z" (mEqTrd (sylc yg_base_own_value an3l (Lsyl (anrd n) anlr)) (sylc yc_value_at (anw3l yg_base_seq) anr)))
				(e #"yg_base G t M W N ∧ ym_deps_ok D C W N ∧ bytes_at (yg_number t N) i a ∧ bytes_at W i z → yg_base G t M W N ∧ a ∈ ex_thread G t" (iand an3l (sylc o an3l anlr)))
				(k #"yg_base G t M W N ∧ ym_deps_ok D C W N ∧ bytes_at (yg_number t N) i a ∧ bytes_at W i z → ym_action_ok z (ym_before W i) C" (sylc ym_ok_action anllr anr))
				(exp (!! opsUse z u (Lsyl (!! yg_fit_action_of j b) (iand (iand (iand anr (Lsyl yc_action_is k)) (Lmpd k (sylc yg_fit_label_at e v))) (sylc (!! yg_fit_deps_z j b) e v)))))))
		(theorem F yg_base_fits ((G class) (t set) (M W N D C class))
			#"yg_base G t M W N → ym_deps_ok D C W N → ym_fits G t W N (yg_number t N)"
			(proof
				(s #"yg_base G t M W N → seq_of (yg_number t N) N (ex_thread G t)" yg_fit_seq)
				(n #"yg_base G t M W N → ∀ a (a ∈ ex_thread G t → ∃ i bytes_at (yg_number t N) i a)" (!! iald a (!! yg_fit_number i)))
				(p #"yg_base G t M W N → ∀ i ∀ j ∀ a ∀ b (bytes_at (yg_number t N) i a ∧ bytes_at (yg_number t N) j b → (paLT i j ↔ related (ex_po G) a b))" (!! iald i (!! iald j (!! iald a (!! iald b yg_base_po_number)))))
				(h #"yg_base G t M W N ∧ ym_deps_ok D C W N → ∀ i ∀ a (bytes_at (yg_number t N) i a → yg_fit_action G (yg_number t N) W i a)" (!! iald i (!! iald a yg_fit_at)))
				(r #"seq_of (yg_number t N) N (ex_thread G t) ∧ ∀ a (a ∈ ex_thread G t → ∃ i bytes_at (yg_number t N) i a) ∧ ∀ i ∀ j ∀ a ∀ b (bytes_at (yg_number t N) i a ∧ bytes_at (yg_number t N) j b → (paLT i j ↔ related (ex_po G) a b)) ∧ ∀ i ∀ a (bytes_at (yg_number t N) i a → yg_fit_action G (yg_number t N) W i a) → ym_fits G t W N (yg_number t N)" Lid)
				(exp (Lsyl r (iand (anwl (iand (iand s n) p)) h)))))))
