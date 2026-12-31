(define-library (model yair raw select)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(prefix (only (model yair raw backing) F) model/yair/raw/backing:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/select"))
		(import-unit F model/yair/raw/backing:F)
		# A projection is empty where there is no pair of sets
		(def F local yc_left ((A class) (dummy a b z set)) class #"{z | ∃ a ∃ b (A = pair a b ∧ z ∈_class a)}")
		(def F local yc_right ((A class) (dummy a b z set)) class #"{z | ∃ a ∃ b (A = pair a b ∧ z ∈_class b)}")
		(define F (congr-lemmas F '((yc_left 1 #false) (yc_right 1 #false))))
		(theorem F yc_left_at ((A class) (u set) (bound a b set)) #"u ∈_class yc_left A ↔ ∃ a ∃ b (A = pair a b ∧ u ∈_class a)"
			'(!! mBeta z (!! exeqd a (!! exeqd b (aneq2d mem_at)))))
		(theorem F yc_right_at ((A class) (u set) (bound a b set)) #"u ∈_class yc_right A ↔ ∃ a ∃ b (A = pair a b ∧ u ∈_class b)"
			'(!! mBeta z (!! exeqd a (!! exeqd b (aneq2d mem_at)))))
		(theorem F yc_pair_parts ((a b set)) #"yc_left (pair a b) = a ∧ yc_right (pair a b) = b"
			(proof
				(l #"u ∈_class yc_left (pair a b) ↔ ∃ x ∃ y (pair a b = pair x y ∧ u ∈_class x)" (!! yc_left_at x y))
				(r #"u ∈_class yc_right (pair a b) ↔ ∃ x ∃ y (pair a b = pair x y ∧ u ∈_class y)" (!! yc_right_at x y))
				(e #"pair a b = pair x y → a = x ∧ b = y" pair_inj_set)
				(c #"a = x → (u ∈_class a ↔ u ∈_class x)" bCEval)
				(d #"b = y → (u ∈_class b ↔ u ∈_class y)" bCEval)
				(f #"pair a b = pair x y ∧ u ∈_class x → u ∈_class a" (by taut e c))
				(g #"pair a b = pair x y ∧ u ∈_class y → u ∈_class b" (by taut e d))
				(h #"∃ x ∃ y (pair a b = pair x y ∧ u ∈_class x) → u ∈_class a" (!! eex x (!! eex y f)))
				(i #"∃ x ∃ y (pair a b = pair x y ∧ u ∈_class y) → u ∈_class b" (!! eex x (!! eex y g)))
				(p #"u ∈_class a → pair a b = pair a b ∧ u ∈_class a" (iand (La1i mEqId) Lid))
				(q #"u ∈_class b → pair a b = pair a b ∧ u ∈_class b" (iand (La1i mEqId) Lid))
				(s #"u ∈_class a → ∃ x ∃ y (pair a b = pair x y ∧ u ∈_class x)" (by exi p a b))
				(t #"u ∈_class b → ∃ x ∃ y (pair a b = pair x y ∧ u ∈_class y)" (by exi q a b))
				(v #"u ∈_class yc_left (pair a b) ↔ u ∈_class a" (by taut l h s))
				(w #"u ∈_class yc_right (pair a b) ↔ u ∈_class b" (by taut r i t))
				(iani (!! ax_gen u v) (!! ax_gen u w))))
		(theorem F yc_parts_of ((A B class) (ha #"is_set A") (hb #"is_set B")) #"yc_left (pair A B) = A ∧ yc_right (pair A B) = B"
			(proof
				(p #"yc_left (pair a b) = a ∧ yc_right (pair a b) = b" yc_pair_parts)
				(c #"a = A ∧ b = B → (yc_left (pair a b) = a ∧ yc_right (pair a b) = b ↔ yc_left (pair A B) = A ∧ yc_right (pair A B) = B)" (by congr))
				(f #"a = A → b = B → yc_left (pair A B) = A ∧ yc_right (pair A B) = B" (by taut p c))
				(ax_mp hb (!! eex b (ax_mp ha (!! eex a f))))))
		(theorem F yc_left_of ((A B class) (ha #"is_set A") (hb #"is_set B")) #"yc_left (pair A B) = A" '(ax_mp (yc_parts_of ha hb) anl))
		(theorem F yc_right_of ((A B class) (ha #"is_set A") (hb #"is_set B")) #"yc_right (pair A B) = B" '(ax_mp (yc_parts_of ha hb) anr))
		(theorem F yc_left_next ((X A B class) (p #"X = pair A B") (ha #"is_set A") (hb #"is_set B")) #"yc_left X = A"
			'(mEqTr (ax_mp p congr_yc_left) (yc_left_of ha hb)))
		(theorem F yc_right_next ((X A B class) (p #"X = pair A B") (ha #"is_set A") (hb #"is_set B")) #"yc_right X = B"
			'(mEqTr (ax_mp p congr_yc_right) (yc_right_of ha hb)))
		(theorem F yc_parts_set ((A class)) #"is_set (yc_left A) ∧ is_set (yc_right A)"
			(proof
				(p #"yc_left (pair a b) = a ∧ yc_right (pair a b) = b" yc_pair_parts)
				(c #"A = pair a b → yc_left A = yc_left (pair a b)" congr_yc_left)
				(d #"A = pair a b → yc_right A = yc_right (pair a b)" congr_yc_right)
				(f #"A = pair a b → a = yc_left A" (opsSym (mEqTrd c (La1i (ax_mp p anl)))))
				(g #"A = pair a b → b = yc_right A" (opsSym (mEqTrd d (La1i (ax_mp p anr)))))
				(s #"A = pair a b → is_set (yc_left A) ∧ is_set (yc_right A)" (iand (Lsyl (!! iex a) f) (Lsyl (!! iex b) g)))
				(l #"u ∈_class yc_left A ↔ ∃ a ∃ b (A = pair a b ∧ u ∈_class a)" (!! yc_left_at a b))
				(r #"u ∈_class yc_right A ↔ ∃ a ∃ b (A = pair a b ∧ u ∈_class b)" (!! yc_right_at a b))
				(x #"u ∈ yc_left A → is_set (yc_left A)" (Lsyl (!! eex a (!! eex b (Lsyl (anld s) anl))) (bi1i (bitr set_mem l))))
				(y #"u ∈ yc_right A → is_set (yc_right A)" (Lsyl (!! eex a (!! eex b (Lsyl (anrd s) anl))) (bi1i (bitr set_mem r))))
				(m #"¬ is_set (yc_left A) → u ∈ yc_left A → u ∈ empty_class" (by taut x))
				(n #"¬ is_set (yc_right A) → u ∈ yc_right A → u ∈ empty_class" (by taut y))
				(v #"¬ is_set (yc_left A) → is_set (yc_left A)" (Lsyl (ax_mp empty_is_set sub_is_set) (!! iald u m)))
				(w #"¬ is_set (yc_right A) → is_set (yc_right A)" (Lsyl (ax_mp empty_is_set sub_is_set) (!! iald u n)))
				(by taut v w)))
		(theorem F yc_left_set ((A class)) #"is_set (yc_left A)" '(ax_mp yc_parts_set anl))
		(theorem F yc_right_set ((A class)) #"is_set (yc_right A)" '(ax_mp yc_parts_set anr))
		# The label and the three sets of dependencies have separate paths
		(def F local yc_label ((A class)) class #"yc_left A")
		(def F local yc_kind ((A class)) class #"yc_left (yc_label A)")
		(def F local yc_loc ((A class)) class #"yc_left (yc_right (yc_label A))")
		(def F local yc_ord ((A class)) class #"yc_left (yc_right (yc_right (yc_label A)))")
		(def F local yc_val ((A class)) class #"yc_left (yc_right (yc_right (yc_right (yc_label A))))")
		(def F local yc_excl ((A class)) class #"yc_right (yc_right (yc_right (yc_right (yc_label A))))")
		(def F local yc_data ((A class)) class #"yc_left (yc_right A)")
		(def F local yc_addr ((A class)) class #"yc_left (yc_right (yc_right A))")
		(def F local yc_ctrl ((A class)) class #"yc_right (yc_right (yc_right A))")
		(define F
			(congr-lemmas F '((yc_label 1 #false) (yc_kind 1 #false) (yc_loc 1 #false) (yc_ord 1 #false) (yc_val 1 #false)
				(yc_excl 1 #false) (yc_data 1 #false) (yc_addr 1 #false) (yc_ctrl 1 #false))))
		(theorem F yc_label_set ((A class)) #"is_set (yc_label A)" 'yc_left_set)
		(theorem F yc_kind_set ((A class)) #"is_set (yc_kind A)" 'yc_left_set)
		(theorem F yc_loc_set ((A class)) #"is_set (yc_loc A)" 'yc_left_set)
		(theorem F yc_ord_set ((A class)) #"is_set (yc_ord A)" 'yc_left_set)
		(theorem F yc_val_set ((A class)) #"is_set (yc_val A)" 'yc_left_set)
		(theorem F yc_excl_set ((A class)) #"is_set (yc_excl A)" 'yc_right_set)
		(theorem F yc_data_set ((A class)) #"is_set (yc_data A)" 'yc_left_set)
		(theorem F yc_addr_set ((A class)) #"is_set (yc_addr A)" 'yc_left_set)
		(theorem F yc_ctrl_set ((A class)) #"is_set (yc_ctrl A)" 'yc_right_set)
		(theorem F yc_label_of ((R D Q C class) (hr #"is_set R")) #"yc_label (ym_action R D Q C) = R"
			'(yc_left_of hr ym_pair_set))
		(theorem F yc_kind_pair ((T M D Q C class) (ht #"is_set T") (hm #"is_set M")) #"yc_kind (ym_action (pair T M) D Q C) = T"
			'(yc_left_next (yc_label_of ym_pair_set) ht hm))
		(theorem F yc_kind_of ((T L O X E D Q C class) (ht #"is_set T"))
			#"yc_kind (ym_action (pair T (pair L (pair O (pair X E)))) D Q C) = T" '(yc_kind_pair ht ym_pair_set))
		(theorem F yc_loc_of ((T L O X E D Q C class) (ht #"is_set T") (hl #"is_set L"))
			#"yc_loc (ym_action (pair T (pair L (pair O (pair X E)))) D Q C) = L"
			'(yc_left_next (yc_right_next (yc_label_of ym_pair_set) ht ym_pair_set) hl ym_pair_set))
		(theorem F yc_ord_of ((T L O X E D Q C class) (ht #"is_set T") (hl #"is_set L") (ho #"is_set O"))
			#"yc_ord (ym_action (pair T (pair L (pair O (pair X E)))) D Q C) = O"
			'(yc_left_next (yc_right_next (yc_right_next (yc_label_of ym_pair_set) ht ym_pair_set) hl ym_pair_set) ho ym_pair_set))
		(theorem F yc_tail_of ((T L O X E D Q C class) (ht #"is_set T") (hl #"is_set L") (ho #"is_set O"))
			#"yc_right (yc_right (yc_right (yc_label (ym_action (pair T (pair L (pair O (pair X E)))) D Q C)))) = pair X E"
			'(yc_right_next (yc_right_next (yc_right_next (yc_label_of ym_pair_set) ht ym_pair_set) hl ym_pair_set) ho ym_pair_set))
		(theorem F yc_val_of ((T L O X E D Q C class) (ht #"is_set T") (hl #"is_set L") (ho #"is_set O") (hx #"is_set X") (he #"is_set E"))
			#"yc_val (ym_action (pair T (pair L (pair O (pair X E)))) D Q C) = X" '(yc_left_next (yc_tail_of ht hl ho) hx he))
		(theorem F yc_excl_of ((T L O X E D Q C class) (ht #"is_set T") (hl #"is_set L") (ho #"is_set O") (hx #"is_set X") (he #"is_set E"))
			#"yc_excl (ym_action (pair T (pair L (pair O (pair X E)))) D Q C) = E" '(yc_right_next (yc_tail_of ht hl ho) hx he))
		(theorem F yc_deps_of ((R D Q C class) (hr #"is_set R")) #"yc_right (ym_action R D Q C) = pair D (pair Q C)"
			'(yc_right_of hr ym_pair_set))
		(theorem F yc_data_of ((R D Q C class) (hr #"is_set R") (hd #"is_set D")) #"yc_data (ym_action R D Q C) = D"
			'(yc_left_next (yc_deps_of hr) hd ym_pair_set))
		(theorem F yc_addr_of ((R D Q C class) (hr #"is_set R") (hd #"is_set D") (hq #"is_set Q") (hc #"is_set C")) #"yc_addr (ym_action R D Q C) = Q"
			'(yc_left_next (yc_right_next (yc_deps_of hr) hd ym_pair_set) hq hc))
		(theorem F yc_ctrl_of ((R D Q C class) (hr #"is_set R") (hd #"is_set D") (hq #"is_set Q") (hc #"is_set C")) #"yc_ctrl (ym_action R D Q C) = C"
			'(yc_right_next (yc_right_next (yc_deps_of hr) hd ym_pair_set) hq hc))
		(theorem F yc_value_at ((W N V class) (i a set)) #"seq_of W N V → bytes_at W i a → value W i = a"
			(proof
				(b #"seq_of W N V → bytes_at W i a → word_below N i ∧ a ∈_class V" seq_bound)
				(d #"seq_of W N V → word_below N i → value_defined W i" yq_seq_defined)
				(p #"bytes_at W i a ↔ pair i a ∈ W" yq_pair_at)
				(v #"value_defined W i → (pair i a ∈ W ↔ value W i = a)" value_at)
				(by taut b d p v)))
		(theorem F yc_value_set ((W N V class) (i set)) #"seq_of W N V → word_below N i → is_set (value W i)"
			'(syl6 value_is_set yq_seq_defined))
	))
