(define-library (model yair raw shape)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(prefix (only (model yair raw initial) F) model/yair/raw/initial:)
		(prefix (only (model yair raw inspect) F) model/yair/raw/inspect:)
		(prefix (only (model yair raw parts) F) model/yair/raw/parts:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/shape"))
		(import-unit F model/yair/raw/initial:F)
		(import-unit F model/yair/raw/inspect:F)
		(import-unit F model/yair/raw/parts:F)
		# The label conditions complement the kind and dependencies from ym_action_ok
		(def F local yc_access_kind ((T class)) wff #"T = kind_read ∨ T = kind_write")
		(def F local yc_valid_label ((T L O X E class)) wff
			#"is_order O ∧ (yc_access_kind T → ¬ O = ord_sc ∧ yc_typed L X) ∧ ((E = excl_no ∨ (E = excl_yes ∧ yc_access_kind T)) ∧ (T = kind_fence → ym_fence_order O))")
		(def F local yc_valid ((A class)) wff #"yc_valid_label (yc_kind A) (yc_loc A) (yc_ord A) (yc_val A) (yc_excl A)")
		(def F local yc_rex ((A class)) wff #"yc_kind A = kind_read ∧ yc_excl A = excl_yes")
		(def F local yc_wex ((A class)) wff #"yc_kind A = kind_write ∧ yc_excl A = excl_yes")
		(define F (congr-lemmas F '((yc_valid_label 5 #true) (yc_valid 1 #true) (yc_rex 1 #true) (yc_wex 1 #true))))
		(theorem F yc_valid_of ((T L O X E D Q C class) (ht #"is_set T") (hl #"is_set L") (ho #"is_set O") (hx #"is_set X") (he #"is_set E"))
			#"yc_valid_label T L O X E → yc_valid (ym_action (pair T (pair L (pair O (pair X E)))) D Q C)"
			'(bi2i (ax_mp (iani (yc_kind_of ht) (iani (yc_loc_of ht hl) (iani (yc_ord_of ht hl ho)
				(iani (yc_val_of ht hl ho hx he) (yc_excl_of ht hl ho hx he))))) congr_yc_valid_label)))
		(theorem F yc_valid_order ((A class)) #"yc_valid A → is_order (yc_ord A)" 'anll)
		(theorem F yc_valid_access ((A class))
			#"yc_valid A → yc_kind A = kind_read ∨ yc_kind A = kind_write → ¬ yc_ord A = ord_sc ∧ yc_typed (yc_loc A) (yc_val A)" 'anlr)
		(theorem F yc_valid_excl ((A class))
			#"yc_valid A → yc_excl A = excl_no ∨ (yc_excl A = excl_yes ∧ (yc_kind A = kind_read ∨ yc_kind A = kind_write))" 'anrl)
		(theorem F yc_valid_fence ((A class)) #"yc_valid A → yc_kind A = kind_fence → ym_fence_order (yc_ord A)" 'anrr)
		(theorem F yc_rex_not_wex ((A class)) #"yc_rex A → ¬ yc_wex A"
			(proof
				(d #"¬ kind_read = kind_write" (ax_mp kinds_differ anll))
				(c #"yc_kind A = kind_read → yc_kind A = kind_write → kind_read = kind_write" Teqtr3)
				(by taut (yc_rex A) (yc_wex A) d c)))
		# The predecessor of an exclusive write belongs to the same list
		(def F local yc_adj ((W I A class) (dummy j set)) wff
			#"yc_wex A → ∃ j (pNat j ∧ ms j = I ∧ (yc_rex (value W j) ∧ yc_loc (value W j) = yc_loc A))")
		(def F local yc_shape ((W N class) (dummy i set)) wff
			#"seq_of W N seq_univ ∧ ∀ i (word_below N i → yc_valid (value W i) ∧ yc_adj W i (value W i))")
		(define F (congr-lemmas F '((yc_adj 3 #true) (yc_shape 2 #true))))
		(theorem F yc_adj_plain ((W I A class)) #"¬ yc_wex A → yc_adj W I A"
			(proof
				(h #"¬ yc_wex A → yc_wex A → ∃ j (pNat j ∧ ms j = I ∧ (yc_rex (value W j) ∧ yc_loc (value W j) = yc_loc A))" (by taut))
				h))
		(theorem F yc_adj_use ((W I A class) (bound j set))
			#"yc_adj W I A → yc_wex A → ∃ j (pNat j ∧ ms j = I ∧ (yc_rex (value W j) ∧ yc_loc (value W j) = yc_loc A))" 'Lid)
		(theorem F yc_adj_of ((W I A J class))
			#"pNat J → ms J = I → yc_rex (value W J) ∧ yc_loc (value W J) = yc_loc A → yc_adj W I A"
			(proof
				(c #"j = J → (ms j = I ∧ (yc_rex (value W j) ∧ yc_loc (value W j) = yc_loc A) ↔ ms J = I ∧ (yc_rex (value W J) ∧ yc_loc (value W J) = yc_loc A))" (by congr))
				(n #"finiteNat j → pNat j" indNatCv)
				(h #"ms J = I ∧ (yc_rex (value W J) ∧ yc_loc (value W J) = yc_loc A) → finiteNat j ∧ j = J → pNat j ∧ ms j = I ∧ (yc_rex (value W j) ∧ yc_loc (value W j) = yc_loc A)" (by taut n c))
				(e #"ms J = I ∧ (yc_rex (value W J) ∧ yc_loc (value W J) = yc_loc A) → pNat J → ∃ j (pNat j ∧ ms j = I ∧ (yc_rex (value W j) ∧ yc_loc (value W j) = yc_loc A))" (!! eximd j h))
				(f #"pNat J → ms J = I → yc_rex (value W J) ∧ yc_loc (value W J) = yc_loc A → yc_wex A → ∃ j (pNat j ∧ ms j = I ∧ (yc_rex (value W j) ∧ yc_loc (value W j) = yc_loc A))" (by taut e))
				f))
		(theorem F yc_shape_seq ((W N class)) #"yc_shape W N → seq_of W N seq_univ" (with-dummies (i) 'anl))
		(theorem F yc_shape_value ((W N class) (i set))
			#"yc_shape W N → word_below N i → yc_valid (value W i) ∧ yc_adj W i (value W i)"
			(proof
				(h #"yc_shape W N → ∀ j (word_below N j → yc_valid (value W j) ∧ yc_adj W j (value W j))" anr)
				(by inst h i)))
		(theorem F yc_shape_valid ((W N class) (i set)) #"yc_shape W N → word_below N i → yc_valid (value W i)" '(syl6 anl yc_shape_value))
		(theorem F yc_shape_adj ((W N class) (i set)) #"yc_shape W N → word_below N i → yc_adj W i (value W i)" '(syl6 anr yc_shape_value))
		(theorem F yc_shape_at ((W N class) (i a set)) #"yc_shape W N → bytes_at W i a → yc_valid a ∧ yc_adj W i a"
			(proof
				(s #"yc_shape W N → seq_of W N seq_univ" yc_shape_seq)
				(b #"seq_of W N seq_univ → bytes_at W i a → word_below N i" (syl6 anl seq_bound))
				(v #"seq_of W N seq_univ → bytes_at W i a → value W i = a" yc_value_at)
				(c #"value W i = a → (yc_valid (value W i) ∧ yc_adj W i (value W i) ↔ yc_valid a ∧ yc_adj W i a)" (by congr))
				(h #"yc_shape W N → word_below N i → yc_valid (value W i) ∧ yc_adj W i (value W i)" yc_shape_value)
				(by taut s b v c h)))
		(theorem F yc_shape_of ((bound i a set) (H wff) (W N class) (s #"H → seq_of W N seq_univ")
				(h #"H → bytes_at W i a → yc_valid a ∧ yc_adj W i a")) #"H → yc_shape W N"
			(proof
				(t #"H → word_below N i → ∃ a bytes_at W i a" (Lsyl (!! seq_total a) s))
				(v #"H → bytes_at W i a → value W i = a" (Lsyl yc_value_at s))
				(c #"value W i = a → (yc_valid (value W i) ∧ yc_adj W i (value W i) ↔ yc_valid a ∧ yc_adj W i a)" (by congr))
				(f #"H → bytes_at W i a → yc_valid (value W i) ∧ yc_adj W i (value W i)" (by taut h v c))
				(g #"H → ∃ a bytes_at W i a → yc_valid (value W i) ∧ yc_adj W i (value W i)" (!! opsElim a f))
				(b #"H → word_below N i → yc_valid (value W i) ∧ yc_adj W i (value W i)" (by taut t g))
				(iand s (!! iald i b))))
		(theorem F yc_shape_empty () #"yc_shape empty_class mz"
			(proof
				(m #"x ∈ mz ↔ x ∈_class mz" set_mem)
				(n #"¬ x ∈_class mz" mNoBits)
				(e #"¬ x ∈ empty_class" in_empty)
				(c #"T. → (x ∈ mz ↔ x ∈ empty_class)" (by taut m n e))
				(z #"mz = empty_class" (ax_mp tru (!! eq_of_mem x c)))
				(s #"T. → seq_of empty_class mz seq_univ" (La1i (mpbi (ax_mp (iani z (iani mEqId mEqId)) congr_seq_of) seq_emptySeq)))
				(p #"bytes_at empty_class i a ↔ pair i a ∈ empty_class" yq_pair_at)
				(q #"¬ pair i a ∈ empty_class" not_in_empty)
				(h #"T. → bytes_at empty_class i a → yc_valid a ∧ yc_adj empty_class i a" (by taut p q))
				(ax_mp tru (!! yc_shape_of i a s h))))
	))
