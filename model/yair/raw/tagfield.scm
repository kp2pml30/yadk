(define-library (model yair raw tagfield)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(prefix (only (model yair raw mark) F) model/yair/raw/mark:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/tagfield"))
		(import-unit F model/yair/raw/mark:F)
		# A set at each event suffices, even if the class of events is not finite
		(theorem F yg_field_value ((bound v set) (E F Y class) (a set) (s #"is_set Y")
				(m #"pair a v ∈ F ↔ a ∈ E ∧ v = Y")) #"a ∈ E → value_defined F a ∧ value F a = Y"
			(proof
				(c #"b = Y → (v = b ↔ v = Y)" (by congr))
				(p #"bytes_at F a v ↔ pair a v ∈ F" yq_pair_at)
				(h #"a ∈ E ∧ b = Y → (bytes_at F a v ↔ v = b)" (by taut m c p))
				(d #"a ∈ E → value_defined F a" (!! opsUse b (La1i s) (!! yq_defined_one v h)))
				(f #"a ∈ E ∧ v = Y → value F a = v" (mpbid (anwl (Lsyl value_at d)) (bi2i m)))
				(iand d (!! opsUse v (La1i s) (mEqTrd f anr)))))
		(theorem F yg_field_on ((bound a v set) (E F class) (Y (class a)) (s #"is_set Y") (p #"yq_pairs F")
				(m #"pair a v ∈ F ↔ a ∈ E ∧ v = Y")) #"function_on E F ∧ domain_in E F"
			(proof
				(d #"a ∈ E → value_defined F a" (anld (!! yg_field_value v s m)))
				(r #"yq_pairs F → w ∈ F → ∃ a ∃ v w = pair a v" (by inst (yq_pairs F) w))
				(c #"w = pair a v → (w ∈ F ↔ pair a v ∈ F)" (by congr))
				(h #"w ∈ F ∧ w = pair a v → w = pair a v ∧ a ∈ E" (by taut m c))
				(e #"w ∈ F ∧ w = pair a v → ∃ x ∃ y (w = pair x y ∧ x ∈ E)" (by exi h a v))
				(g #"w ∈ F → ∃ a ∃ v w = pair a v → ∃ x ∃ y (w = pair x y ∧ x ∈ E)" (!! opsElim a (!! opsElim v (exp e))))
				(iani (!! ax_gen a d) (!! ax_gen w (Lmpd (ax_mp p r) g)))))
		(theorem F yg_field_at ((bound v set) (E F Y class) (a set) (s #"is_set Y")
				(m #"pair a v ∈ F ↔ a ∈ E ∧ v = Y")) #"a ∈ E → value F a = Y" '(anrd (!! yg_field_value v s m)))
		(def F local yg_tid_field ((E class) (dummy a v set)) class #"relationClass a v (a ∈ E ∧ v = yc_left a)")
		(def F local yg_kind_field ((E M W class) (dummy a v set)) class #"relationClass a v (a ∈ E ∧ v = yc_kind (yg_action M W a))")
		(def F local yg_loc_field ((E M W class) (dummy a v set)) class #"relationClass a v (a ∈ E ∧ v = yc_loc (yg_action M W a))")
		(def F local yg_ord_field ((E M W class) (dummy a v set)) class #"relationClass a v (a ∈ E ∧ v = yc_ord (yg_action M W a))")
		(def F local yg_val_field ((E M W class) (dummy a v set)) class #"relationClass a v (a ∈ E ∧ v = yc_val (yg_action M W a))")
		(def F local yg_excl_field ((E M W class) (dummy a v set)) class #"relationClass a v (a ∈ E ∧ v = yc_excl (yg_action M W a))")
		(define F (congr-lemmas F '((yg_tid_field 1 #false) (yg_kind_field 3 #false) (yg_loc_field 3 #false)
			(yg_ord_field 3 #false) (yg_val_field 3 #false) (yg_excl_field 3 #false))))
		(theorem F yg_tid_field_pair ((E class) (a v set)) #"pair a v ∈ (yg_tid_field E) ↔ a ∈ E ∧ v = yc_left a"
			(proof
				(c #"x = a ∧ z = v → (x ∈ E ∧ z = yc_left x ↔ a ∈ E ∧ v = yc_left a)" (by congr))
				(!! ym_rel_class x z c)))
		(theorem F yg_tid_field_on ((E class)) #"function_on E (yg_tid_field E) ∧ domain_in E (yg_tid_field E)"
			'(!! yg_field_on a v yc_left_set (!! yq_rel_pairs x z) yg_tid_field_pair))
		(theorem F yg_tid_field_at ((E class) (a set)) #"a ∈ E → value (yg_tid_field E) a = yc_left a"
			'(!! yg_field_at v yc_left_set yg_tid_field_pair))
		(theorem F yg_tid_field_set ((E class)) #"finite E → is_set (yg_tid_field E)" '(mpi yg_tid_field_on yg_function_set))
		(theorem F yg_kind_field_pair ((E M W class) (a v set)) #"pair a v ∈ (yg_kind_field E M W) ↔ a ∈ E ∧ v = yc_kind (yg_action M W a)"
			(proof
				(c #"x = a ∧ z = v → (x ∈ E ∧ z = yc_kind (yg_action M W x) ↔ a ∈ E ∧ v = yc_kind (yg_action M W a))" (by congr))
				(!! ym_rel_class x z c)))
		(theorem F yg_kind_field_on ((E M W class)) #"function_on E (yg_kind_field E M W) ∧ domain_in E (yg_kind_field E M W)"
			'(!! yg_field_on a v yc_kind_set (!! yq_rel_pairs x z) yg_kind_field_pair))
		(theorem F yg_kind_field_at ((E M W class) (a set)) #"a ∈ E → value (yg_kind_field E M W) a = yc_kind (yg_action M W a)"
			'(!! yg_field_at v yc_kind_set yg_kind_field_pair))
		(theorem F yg_kind_field_set ((E M W class)) #"finite E → is_set (yg_kind_field E M W)" '(mpi yg_kind_field_on yg_function_set))
		(theorem F yg_loc_field_pair ((E M W class) (a v set)) #"pair a v ∈ (yg_loc_field E M W) ↔ a ∈ E ∧ v = yc_loc (yg_action M W a)"
			(proof
				(c #"x = a ∧ z = v → (x ∈ E ∧ z = yc_loc (yg_action M W x) ↔ a ∈ E ∧ v = yc_loc (yg_action M W a))" (by congr))
				(!! ym_rel_class x z c)))
		(theorem F yg_loc_field_on ((E M W class)) #"function_on E (yg_loc_field E M W) ∧ domain_in E (yg_loc_field E M W)"
			'(!! yg_field_on a v yc_loc_set (!! yq_rel_pairs x z) yg_loc_field_pair))
		(theorem F yg_loc_field_at ((E M W class) (a set)) #"a ∈ E → value (yg_loc_field E M W) a = yc_loc (yg_action M W a)"
			'(!! yg_field_at v yc_loc_set yg_loc_field_pair))
		(theorem F yg_loc_field_set ((E M W class)) #"finite E → is_set (yg_loc_field E M W)" '(mpi yg_loc_field_on yg_function_set))
		(theorem F yg_ord_field_pair ((E M W class) (a v set)) #"pair a v ∈ (yg_ord_field E M W) ↔ a ∈ E ∧ v = yc_ord (yg_action M W a)"
			(proof
				(c #"x = a ∧ z = v → (x ∈ E ∧ z = yc_ord (yg_action M W x) ↔ a ∈ E ∧ v = yc_ord (yg_action M W a))" (by congr))
				(!! ym_rel_class x z c)))
		(theorem F yg_ord_field_on ((E M W class)) #"function_on E (yg_ord_field E M W) ∧ domain_in E (yg_ord_field E M W)"
			'(!! yg_field_on a v yc_ord_set (!! yq_rel_pairs x z) yg_ord_field_pair))
		(theorem F yg_ord_field_at ((E M W class) (a set)) #"a ∈ E → value (yg_ord_field E M W) a = yc_ord (yg_action M W a)"
			'(!! yg_field_at v yc_ord_set yg_ord_field_pair))
		(theorem F yg_ord_field_set ((E M W class)) #"finite E → is_set (yg_ord_field E M W)" '(mpi yg_ord_field_on yg_function_set))
		(theorem F yg_val_field_pair ((E M W class) (a v set)) #"pair a v ∈ (yg_val_field E M W) ↔ a ∈ E ∧ v = yc_val (yg_action M W a)"
			(proof
				(c #"x = a ∧ z = v → (x ∈ E ∧ z = yc_val (yg_action M W x) ↔ a ∈ E ∧ v = yc_val (yg_action M W a))" (by congr))
				(!! ym_rel_class x z c)))
		(theorem F yg_val_field_on ((E M W class)) #"function_on E (yg_val_field E M W) ∧ domain_in E (yg_val_field E M W)"
			'(!! yg_field_on a v yc_val_set (!! yq_rel_pairs x z) yg_val_field_pair))
		(theorem F yg_val_field_at ((E M W class) (a set)) #"a ∈ E → value (yg_val_field E M W) a = yc_val (yg_action M W a)"
			'(!! yg_field_at v yc_val_set yg_val_field_pair))
		(theorem F yg_val_field_set ((E M W class)) #"finite E → is_set (yg_val_field E M W)" '(mpi yg_val_field_on yg_function_set))
		(theorem F yg_excl_field_pair ((E M W class) (a v set)) #"pair a v ∈ (yg_excl_field E M W) ↔ a ∈ E ∧ v = yc_excl (yg_action M W a)"
			(proof
				(c #"x = a ∧ z = v → (x ∈ E ∧ z = yc_excl (yg_action M W x) ↔ a ∈ E ∧ v = yc_excl (yg_action M W a))" (by congr))
				(!! ym_rel_class x z c)))
		(theorem F yg_excl_field_on ((E M W class)) #"function_on E (yg_excl_field E M W) ∧ domain_in E (yg_excl_field E M W)"
			'(!! yg_field_on a v yc_excl_set (!! yq_rel_pairs x z) yg_excl_field_pair))
		(theorem F yg_excl_field_at ((E M W class) (a set)) #"a ∈ E → value (yg_excl_field E M W) a = yc_excl (yg_action M W a)"
			'(!! yg_field_at v yc_excl_set yg_excl_field_pair))
		(theorem F yg_excl_field_set ((E M W class)) #"finite E → is_set (yg_excl_field E M W)" '(mpi yg_excl_field_on yg_function_set))
	))
