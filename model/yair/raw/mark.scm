(define-library (model yair raw mark)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(prefix (only (model yair raw tags) F) model/yair/raw/tags:)
		(prefix (only (model yair raw shapeacts) F) model/yair/raw/shapeacts:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/mark"))
		(import-unit F model/yair/raw/tags:F)
		(import-unit F model/yair/raw/shapeacts:F)
		# An init event takes the unique padded value of its location
		(def F local yg_initial ((M class) (dummy l v set)) class #"relationClass l v (yc_initial M l v)")
		(theorem F yg_initial_at ((M class) (l v set)) #"pair l v ∈ yg_initial M ↔ yc_initial M l v"
			(proof
				(c #"a = l ∧ b = v → (yc_initial M a b ↔ yc_initial M l v)" (by congr))
				(!! ym_rel_class a b c)))
		(theorem F yg_initial_value ((M class) (l v set)) #"yc_initial M l v → value (yg_initial M) l = v"
			(proof
				(p #"bytes_at (yg_initial M) l b ↔ yc_initial M l b" (bitr yq_pair_at yg_initial_at))
				(u #"yc_initial M l b → yc_initial M l v → b = v" yc_initial_one)
				(c #"b = v → (yc_initial M l b ↔ yc_initial M l v)" (by congr))
				(h #"yc_initial M l v → (bytes_at (yg_initial M) l b ↔ b = v)" (by taut p u c))
				(d #"yc_initial M l v → value_defined (yg_initial M) l" (!! yq_defined_one b h))
				(mpbid (Lsyl value_at d) (bi2i yg_initial_at))))
		(def F local yg_choose ((p wff) (B C class) (dummy z set)) class #"{z | (p ∧ z ∈ B) ∨ (¬ p ∧ z ∈ C)}")
		(theorem F yg_choose_at ((p wff) (B C class) (a set)) #"a ∈ yg_choose p B C ↔ (p ∧ a ∈ B) ∨ (¬ p ∧ a ∈ C)"
			(proof
				(c #"z = a → ((p ∧ z ∈ B) ∨ (¬ p ∧ z ∈ C) ↔ (p ∧ a ∈ B) ∨ (¬ p ∧ a ∈ C))" (by congr))
				(!! in_abs z c)))
		(theorem F yg_choose_yes ((p wff) (B C class)) #"p → yg_choose p B C = B"
			(proof
				(m #"a ∈ yg_choose p B C ↔ (p ∧ a ∈ B) ∨ (¬ p ∧ a ∈ C)" yg_choose_at)
				(h #"p → (a ∈ yg_choose p B C ↔ a ∈ B)" (by taut m))
				(!! eq_of_mem a h)))
		(theorem F yg_choose_no ((p wff) (B C class)) #"¬ p → yg_choose p B C = C"
			(proof
				(m #"a ∈ yg_choose p B C ↔ (p ∧ a ∈ B) ∨ (¬ p ∧ a ∈ C)" yg_choose_at)
				(h #"¬ p → (a ∈ yg_choose p B C ↔ a ∈ C)" (by taut m))
				(!! eq_of_mem a h)))
		# The right part names a location for init and an action number otherwise
		(def F local yg_store ((L V class)) class #"ym_action (ym_label kind_write L ord_na V) empty_class empty_class empty_class")
		(def F local yg_action ((M W A class)) class
			#"yg_choose (yc_left A = tid_init) (yg_store (yc_right A) (value (yg_initial M) (yc_right A))) (value W (yc_right A))")
		(define F (congr-lemmas F '((yg_initial 1 #false) (yg_store 2 #false) (yg_action 3 #false))))
		(theorem F yg_action_own ((M W class) (t i set)) #"¬ t = tid_init → yg_action M W (pair t i) = value W i"
			(proof
				(e #"yc_left (pair t i) = tid_init → t = tid_init" (ax_mp (anli yc_pair_parts) Teqtr3))
				(n #"¬ t = tid_init → ¬ yc_left (pair t i) = tid_init" (by taut e))
				(c #"yc_right (pair t i) = i → value W (yc_right (pair t i)) = value W i" (by congr))
				(mEqTrd (Lsyl yg_choose_no n) (La1i (ax_mp (anri yc_pair_parts) c)))))
		(theorem F yg_action_left ((M W A L class))
			#"yc_left A = tid_init ∧ yc_right A = L → yg_action M W A = yg_store L (value (yg_initial M) L)"
			(proof
				(c #"yc_right A = L → yg_store (yc_right A) (value (yg_initial M) (yc_right A)) = yg_store L (value (yg_initial M) L)" (by congr))
				(mEqTrd (Lsyl yg_choose_yes anl) (Lsyl c anr))))
		(theorem F yg_action_init ((M W class) (l set))
			#"yg_action M W (pair tid_init l) = ym_action (ym_label kind_write l ord_na (value (yg_initial M) l)) empty_class empty_class empty_class"
			'(ax_mp (yc_parts_of ym_no_set set_is_set) yg_action_left))
		(def F local yg_is_init ((M L Z class)) wff
			#"(yc_kind Z = kind_write ∧ yc_loc Z = L ∧ yc_ord Z = ord_na) ∧ (yc_excl Z = excl_no ∧ yc_initial M L (yc_val Z)) ∧ yc_valid Z")
		(define F (congr-lemmas F '((yg_is_init 3 #true))))
		(theorem F yg_init_store ((M class) (l v set)) #"yc_initial M l v → yg_is_init M l (yg_store l v)"
			(proof
				(k #"yc_kind (yg_store l v) = kind_write" (yc_kind_of ym_write_set))
				(r #"yc_loc (yg_store l v) = l" (yc_loc_of ym_write_set set_is_set))
				(o #"yc_ord (yg_store l v) = ord_na" (yc_ord_of ym_write_set set_is_set ym_no_set))
				(e #"yc_excl (yg_store l v) = excl_no" (yc_excl_of ym_write_set set_is_set ym_no_set set_is_set ym_no_set))
				(x #"yc_val (yg_store l v) = v" (yc_val_of ym_write_set set_is_set ym_no_set set_is_set ym_no_set))
				(c #"yc_val (yg_store l v) = v → (yc_initial M l (yc_val (yg_store l v)) ↔ yc_initial M l v)" (by congr))
				(n #"yc_access_order ord_na" (ax_mp (ax_mp mEqId (orld (orld orl))) yc_access_order_of))
				(h #"yc_typed l v → yc_valid (yg_store l v)" (anld (ax_mp n (yc_plain_access ym_write_set set_is_set ym_no_set set_is_set (ax_mp mEqId orr)))))
				(iand (iand (La1i (iani (iani k r) o)) (iand (La1i e) (bi2i (ax_mp x c)))) (Lsyl h yc_initial_typed))))
		(theorem F yg_init_witness ((M W A class) (l v set))
			#"yc_initial M l v → yc_left A = tid_init ∧ yc_right A = l → yg_is_init M l (yg_action M W A)"
			(proof
				(z #"yc_left A = tid_init ∧ yc_right A = l → yg_action M W A = yg_store l (value (yg_initial M) l)" yg_action_left)
				(c #"value (yg_initial M) l = v → yg_store l (value (yg_initial M) l) = yg_store l v" (by congr))
				(d #"yg_action M W A = yg_store l v → (yg_is_init M l (yg_action M W A) ↔ yg_is_init M l (yg_store l v))" (by congr))
				(exp (mpbird (Lsyl d (mEqTrd (anwr z) (anwl (Lsyl c yg_initial_value)))) (anwl yg_init_store)))))
		(theorem F yg_init ((P T M W A L Y class))
			#"ym_wf P T M → yc_typed L Y → yc_left A = tid_init ∧ yc_right A = L → yg_is_init M L (yg_action M W A)"
			(proof
				(h #"∃ v yc_initial M l v → yc_left A = tid_init ∧ yc_right A = l → yg_is_init M l (yg_action M W A)" (!! eex v yg_init_witness))
				(c #"l = L → ((∃ v yc_initial M l v → yc_left A = tid_init ∧ yc_right A = l → yg_is_init M l (yg_action M W A)) ↔ (∃ v yc_initial M L v → yc_left A = tid_init ∧ yc_right A = L → yg_is_init M L (yg_action M W A)))" (by congr))
				(g #"is_set L → ∃ v yc_initial M L v → yc_left A = tid_init ∧ yc_right A = L → yg_is_init M L (yg_action M W A)" (!! eex l (mpbid c (La1i h))))
				(exp (sylc g (anwr yc_typed_set) (imp (!! yc_initial_some v))))))
		(theorem F yg_init_kind ((P T M W A L Y class))
			#"ym_wf P T M → yc_typed L Y → yc_left A = tid_init ∧ yc_right A = L → yc_kind (yg_action M W A) = kind_write"
			'(exp (syl6 (Lsyl anll anll) (imp yg_init))))
		(theorem F yg_init_loc ((P T M W A L Y class))
			#"ym_wf P T M → yc_typed L Y → yc_left A = tid_init ∧ yc_right A = L → yc_loc (yg_action M W A) = L"
			'(exp (syl6 (Lsyl anlr anll) (imp yg_init))))
		(theorem F yg_init_ord ((P T M W A L Y class))
			#"ym_wf P T M → yc_typed L Y → yc_left A = tid_init ∧ yc_right A = L → yc_ord (yg_action M W A) = ord_na"
			'(exp (syl6 (Lsyl anr anll) (imp yg_init))))
		(theorem F yg_init_excl ((P T M W A L Y class))
			#"ym_wf P T M → yc_typed L Y → yc_left A = tid_init ∧ yc_right A = L → yc_excl (yg_action M W A) = excl_no"
			'(exp (syl6 (Lsyl anl anlr) (imp yg_init))))
		(theorem F yg_init_val ((P T M W A L Y class))
			#"ym_wf P T M → yc_typed L Y → yc_left A = tid_init ∧ yc_right A = L → yc_initial M L (yc_val (yg_action M W A))"
			'(exp (syl6 (Lsyl anr anlr) (imp yg_init))))
		(theorem F yg_init_valid ((P T M W A L Y class))
			#"ym_wf P T M → yc_typed L Y → yc_left A = tid_init ∧ yc_right A = L → yc_valid (yg_action M W A)"
			'(exp (syl6 anr (imp yg_init))))
		# Each init location occurs at a read with a valid label
		(theorem F yg_read_typed ((W N L class) (i set) (bound y set))
			#"yc_shape W N → word_below N i ∧ yc_read W i L → ∃ y yc_typed L y"
			(proof
				(v #"yc_shape W N → word_below N i → yc_valid (value W i)" yc_shape_valid)
				(r #"yc_read W i L → yc_kind (value W i) = kind_read ∧ yc_loc (value W i) = L" yc_read_at)
				(t #"yc_valid (value W i) → yc_kind (value W i) = kind_read → yc_typed (yc_loc (value W i)) (yc_val (value W i))" (syl5 orl (syl6 anr yc_valid_access)))
				(c #"yc_loc (value W i) = L ∧ y = yc_val (value W i) → (yc_typed (yc_loc (value W i)) (yc_val (value W i)) ↔ yc_typed L y)" (by congr))
				(h #"yc_shape W N ∧ (word_below N i ∧ yc_read W i L) → y = yc_val (value W i) → yc_typed L y" (by taut v r t c))
				(exp (Lmpd (La1i yc_val_set) (!! eximd y h)))))
		(theorem F yg_event_typed ((W N class) (t a set) (bound y set))
			#"yc_shape W N → ¬ t = tid_init → a ∈ yg_events t W N → yc_left a = tid_init → ∃ y yc_typed (yc_right a) y"
			(proof
				(r #"¬ t = tid_init → a ∈ yg_events t W N → yc_left a = tid_init → ∃ i (word_below N i ∧ yc_read W i (yc_right a))" (!! yg_init_read i))
				(h #"yc_shape W N → ∃ i (word_below N i ∧ yc_read W i (yc_right a)) → ∃ y yc_typed (yc_right a) y" (!! opsElim i (!! yg_read_typed y)))
				(by taut r h)))
		(theorem F yg_init_label ((P T M W N class) (t a set))
			#"ym_wf P T M ∧ yc_shape W N → ¬ t = tid_init → a ∈ yg_events t W N → yc_left a = tid_init → yg_is_init M (yc_right a) (yg_action M W a)"
			(proof
				(r #"yc_shape W N → ¬ t = tid_init → a ∈ yg_events t W N → yc_left a = tid_init → ∃ y yc_typed (yc_right a) y" (!! yg_event_typed y))
				(h #"ym_wf P T M → ∃ y yc_typed (yc_right a) y → yc_left a = tid_init ∧ yc_right a = yc_right a → yg_is_init M (yc_right a) (yg_action M W a)" (!! opsElim y yg_init))
				(e #"yc_right a = yc_right a" mEqId)
				(by taut r h e)))
		(theorem F yg_own_valid ((M W N class) (t a set))
			#"yc_shape W N → ¬ t = tid_init → a ∈ yg_events t W N → yc_left a = t → yc_valid (yg_action M W a)"
			(proof
				(p #"¬ t = tid_init → a ∈ yg_events t W N → yc_left a = t → ∃ i (word_below N i ∧ yc_right a = i ∧ a = pair t i)" (!! yg_own_index i))
				(k #"a = pair t i → yg_action M W a = yg_action M W (pair t i)" (by congr))
				(z #"¬ t = tid_init ∧ a = pair t i → yg_action M W a = value W i" (mEqTrd (anwr k) (anwl yg_action_own)))
				(c #"yg_action M W a = value W i → (yc_valid (yg_action M W a) ↔ yc_valid (value W i))" congr_yc_valid)
				(v #"yc_shape W N → word_below N i → yc_valid (value W i)" yc_shape_valid)
				(h #"yc_shape W N ∧ ¬ t = tid_init → word_below N i ∧ yc_right a = i ∧ a = pair t i → yc_valid (yg_action M W a)" (by taut z c v))
				(g #"yc_shape W N ∧ ¬ t = tid_init → ∃ i (word_below N i ∧ yc_right a = i ∧ a = pair t i) → yc_valid (yg_action M W a)" (!! opsElim i h))
				(by taut p g)))
		(theorem F yg_event_valid ((P T M W N class) (t a set))
			#"ym_wf P T M ∧ yc_shape W N → ¬ t = tid_init → a ∈ yg_events t W N → yc_valid (yg_action M W a)"
			(proof
				(p #"a ∈ yg_events t W N → yc_left a = t ∨ yc_left a = tid_init" (anrd yg_event_parts))
				(o #"yc_shape W N → ¬ t = tid_init → a ∈ yg_events t W N → yc_left a = t → yc_valid (yg_action M W a)" yg_own_valid)
				(i #"ym_wf P T M ∧ yc_shape W N → ¬ t = tid_init → a ∈ yg_events t W N → yc_left a = tid_init → yg_is_init M (yc_right a) (yg_action M W a)" yg_init_label)
				(v #"yg_is_init M (yc_right a) (yg_action M W a) → yc_valid (yg_action M W a)" anr)
				(by taut p o i v)))
	))
