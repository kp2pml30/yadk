(define-library (model yair raw inspect)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw select) F) model/yair/raw/select:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/inspect"))
		(import-unit F model/yair/raw/select:F)
		(theorem F yc_fields ((A T L O X E D Q C class)
				(ht #"is_set T") (hl #"is_set L") (ho #"is_set O") (hx #"is_set X") (he #"is_set E") (hd #"is_set D") (hq #"is_set Q") (hc #"is_set C"))
			#"A = ym_action (pair T (pair L (pair O (pair X E)))) D Q C → (yc_kind A = T ∧ yc_loc A = L ∧ yc_ord A = O ∧ yc_val A = X ∧ yc_excl A = E) ∧ (yc_data A = D ∧ yc_addr A = Q ∧ yc_ctrl A = C)"
			'(iand
				(iand (iand (iand (iand (mEqTrd congr_yc_kind (La1i (yc_kind_of ht))) (mEqTrd congr_yc_loc (La1i (yc_loc_of ht hl))))
					(mEqTrd congr_yc_ord (La1i (yc_ord_of ht hl ho)))) (mEqTrd congr_yc_val (La1i (yc_val_of ht hl ho hx he))))
					(mEqTrd congr_yc_excl (La1i (yc_excl_of ht hl ho hx he))))
				(iand (iand (mEqTrd congr_yc_data (La1i (yc_data_of ym_pair_set hd))) (mEqTrd congr_yc_addr (La1i (yc_addr_of ym_pair_set hd hq hc))))
					(mEqTrd congr_yc_ctrl (La1i (yc_ctrl_of ym_pair_set hd hq hc))))))
		# Move all the witnesses to the projections before eliminating the existentials
		(theorem F yc_inspect ((A B C class))
			#"ym_action_ok A B C → A = ym_action (pair (yc_kind A) (pair (yc_loc A) (pair (yc_ord A) (pair (yc_val A) (yc_excl A))))) (yc_data A) (yc_addr A) (yc_ctrl A) ∧ ym_shape (yc_kind A) (yc_excl A) (yc_data A) (yc_addr A) ∧ ((yc_data A ⊆ B ∧ yc_addr A ⊆ B) ∧ (yc_ctrl A ⊆ B ∧ yc_ctrl A ⊆ C))"
			(proof
				(h #"ym_action_ok A B C → ∃ k ∃ l ∃ o ∃ v ∃ e ∃ x ∃ q ∃ y (A = ym_action (pair k (pair l (pair o (pair v e)))) x q y ∧ ym_shape k e x q ∧ ((x ⊆ B ∧ q ⊆ B) ∧ (y ⊆ B ∧ y ⊆ C)))" Lid)
				(p #"A = ym_action (pair k (pair l (pair o (pair v e)))) x q y → (yc_kind A = k ∧ yc_loc A = l ∧ yc_ord A = o ∧ yc_val A = v ∧ yc_excl A = e) ∧ (yc_data A = x ∧ yc_addr A = q ∧ yc_ctrl A = y)" (yc_fields set_is_set set_is_set set_is_set set_is_set set_is_set set_is_set set_is_set set_is_set))
				(c #"(yc_kind A = k ∧ yc_loc A = l ∧ yc_ord A = o ∧ yc_val A = v ∧ yc_excl A = e) ∧ (yc_data A = x ∧ yc_addr A = q ∧ yc_ctrl A = y) → (A = ym_action (pair k (pair l (pair o (pair v e)))) x q y ∧ ym_shape k e x q ∧ ((x ⊆ B ∧ q ⊆ B) ∧ (y ⊆ B ∧ y ⊆ C)) ↔ A = ym_action (pair (yc_kind A) (pair (yc_loc A) (pair (yc_ord A) (pair (yc_val A) (yc_excl A))))) (yc_data A) (yc_addr A) (yc_ctrl A) ∧ ym_shape (yc_kind A) (yc_excl A) (yc_data A) (yc_addr A) ∧ ((yc_data A ⊆ B ∧ yc_addr A ⊆ B) ∧ (yc_ctrl A ⊆ B ∧ yc_ctrl A ⊆ C)))" (by congr))
				(f #"A = ym_action (pair k (pair l (pair o (pair v e)))) x q y ∧ ym_shape k e x q ∧ ((x ⊆ B ∧ q ⊆ B) ∧ (y ⊆ B ∧ y ⊆ C)) → A = ym_action (pair (yc_kind A) (pair (yc_loc A) (pair (yc_ord A) (pair (yc_val A) (yc_excl A))))) (yc_data A) (yc_addr A) (yc_ctrl A) ∧ ym_shape (yc_kind A) (yc_excl A) (yc_data A) (yc_addr A) ∧ ((yc_data A ⊆ B ∧ yc_addr A ⊆ B) ∧ (yc_ctrl A ⊆ B ∧ yc_ctrl A ⊆ C))" (mpbid (Lsyl c (Lsyl p anll)) Lid))
				(Lsyl (!! eex k (!! eex l (!! eex o (!! eex v (!! eex e (!! eex x (!! eex q (!! eex y f)))))))) h)))
		(theorem F yc_rebuild ((A B C class))
			#"ym_action_ok A B C → A = ym_action (pair (yc_kind A) (pair (yc_loc A) (pair (yc_ord A) (pair (yc_val A) (yc_excl A))))) (yc_data A) (yc_addr A) (yc_ctrl A)"
			'(anld (anld yc_inspect)))
		(theorem F yc_ok_shape ((A B C class)) #"ym_action_ok A B C → ym_shape (yc_kind A) (yc_excl A) (yc_data A) (yc_addr A)"
			'(anrd (anld yc_inspect)))
		(theorem F yc_ok_deps ((A B C class)) #"ym_action_ok A B C → (yc_data A ⊆ B ∧ yc_addr A ⊆ B) ∧ (yc_ctrl A ⊆ B ∧ yc_ctrl A ⊆ C)"
			'(anrd yc_inspect))
		(theorem F yc_ok_set ((A B C class)) #"ym_action_ok A B C → is_set A"
			'(!! opsUse z (La1i ym_action_set) (Lsyl (!! iex z) (mEqTrd anr (opsSym (anwl yc_rebuild))))))
		(theorem F yc_label_is ((A B C class)) #"ym_action_ok A B C → yc_label A = pair (yc_kind A) (pair (yc_loc A) (pair (yc_ord A) (pair (yc_val A) (yc_excl A))))"
			'(mEqTrd (Lsyl congr_yc_label yc_rebuild) (La1i (yc_label_of ym_pair_set))))
		(theorem F yc_action_is ((A B C class)) #"ym_action_ok A B C → A = ym_action (yc_label A) (yc_data A) (yc_addr A) (yc_ctrl A)"
			(proof
				(r #"ym_action_ok A B C → A = ym_action (pair (yc_kind A) (pair (yc_loc A) (pair (yc_ord A) (pair (yc_val A) (yc_excl A))))) (yc_data A) (yc_addr A) (yc_ctrl A)" yc_rebuild)
				(l #"ym_action_ok A B C → yc_label A = pair (yc_kind A) (pair (yc_loc A) (pair (yc_ord A) (pair (yc_val A) (yc_excl A))))" yc_label_is)
				(mEqTrd r (opsSym (Lsyl pair_eq1 l)))))
		(theorem F yc_ok_ctrl ((A B C class)) #"ym_action_ok A B C → ym_ctrl A = yc_ctrl A"
			(proof
				(a #"z = ym_action (pair k (pair l (pair o (pair v e)))) x q y → ym_ctrl z = y" (Lmpd (La1i ym_pair_set) ym_ctrl_label))
				(b #"z = ym_action (pair k (pair l (pair o (pair v e)))) x q y → yc_ctrl z = y" (mEqTrd congr_yc_ctrl (La1i (yc_ctrl_of ym_pair_set set_is_set set_is_set set_is_set))))
				(f #"z = ym_action (pair k (pair l (pair o (pair v e)))) x q y ∧ ym_shape k e x q ∧ ((x ⊆ B ∧ q ⊆ B) ∧ (y ⊆ B ∧ y ⊆ C)) → ym_ctrl z = yc_ctrl z" (Lsyl (mEqTrd a (opsSym b)) anll))
				(g #"ym_action_ok z B C → ym_ctrl z = yc_ctrl z" (!! ym_action_ok_use k l o v e x q y f))
				(c #"z = A → ((ym_action_ok z B C → ym_ctrl z = yc_ctrl z) ↔ (ym_action_ok A B C → ym_ctrl A = yc_ctrl A))" (by congr))
				(h #"z = A → ym_action_ok A B C → ym_ctrl A = yc_ctrl A" (by taut c g))
				(Lmpd yc_ok_set (Lcom12 (!! eex z h)))))
		# A candidate kind need not be given as a set
		(theorem F yc_kind_unique ((K M D Q C R X P Y class) (t set))
			#"ym_action (pair K M) D Q C = ym_action (pair t R) X P Y → t = K"
			(proof
				(e #"ym_action (pair K M) D Q C = ym_action (pair t R) X P Y → pair K M = pair t R"
					(mEqTrd (opsSym (La1i (yc_label_of ym_pair_set))) (mEqTrd congr_yc_label (La1i (yc_label_of ym_pair_set)))))
				(opsSym (Lsyl ym_pair_left e))))
		(theorem F yc_kind_at ((A K R X P Y class) (t set)) #"A = ym_action (pair t R) X P Y → ym_of_kind A K → t = K"
			(proof
				(e #"A = ym_action (pair K m) d q c → A = ym_action (pair t R) X P Y → t = K" (syl6 yc_kind_unique Teqtr3))
				(Lcom12 (!! eex m (!! eex d (!! eex q (!! eex c e)))))))
		(theorem F yc_ok_kind ((A B C K class)) #"ym_action_ok A B C → (ym_of_kind A K ↔ yc_kind A = K)"
			(proof
				(u #"z = ym_action (pair t (pair l (pair o (pair v e)))) x q y → ym_of_kind z K → t = K" yc_kind_at)
				(g #"z = ym_action (pair t (pair l (pair o (pair v e)))) x q y → ym_of_kind z t" (ym_kind_of ym_pair_set set_is_set set_is_set set_is_set))
				(c #"t = K → (ym_of_kind z t ↔ ym_of_kind z K)" (by congr))
				(k #"z = ym_action (pair t (pair l (pair o (pair v e)))) x q y → yc_kind z = t" (mEqTrd congr_yc_kind (La1i (yc_kind_of set_is_set))))
				(d #"yc_kind z = t → (yc_kind z = K ↔ t = K)" Teqeq1)
				(f #"z = ym_action (pair t (pair l (pair o (pair v e)))) x q y ∧ ym_shape t e x q ∧ ((x ⊆ B ∧ q ⊆ B) ∧ (y ⊆ B ∧ y ⊆ C)) → (ym_of_kind z K ↔ yc_kind z = K)" (by taut u g c k d))
				(i #"ym_action_ok z B C → (ym_of_kind z K ↔ yc_kind z = K)" (!! ym_action_ok_use t l o v e x q y f))
				(j #"z = A → ((ym_action_ok z B C → (ym_of_kind z K ↔ yc_kind z = K)) ↔ (ym_action_ok A B C → (ym_of_kind A K ↔ yc_kind A = K)))" (by congr))
				(h #"z = A → ym_action_ok A B C → (ym_of_kind A K ↔ yc_kind A = K)" (by taut i j))
				(Lmpd yc_ok_set (Lcom12 (!! eex z h)))))
		(theorem F yc_value_ok ((D C W N class) (i set)) #"ym_deps_ok D C W N → word_below N i → ym_action_ok (value W i) (ym_before W i) C"
			(proof
				(s #"ym_deps_ok D C W N → seq_of W N seq_univ" (anld ym_ok_seq))
				(t #"seq_of W N seq_univ → word_below N i → ∃ a bytes_at W i a" (!! seq_total a))
				(v #"seq_of W N seq_univ → bytes_at W i a → value W i = a" yc_value_at)
				(p #"ym_deps_ok D C W N → bytes_at W i a → ym_action_ok a (ym_before W i) C" ym_ok_action)
				(c #"value W i = a → (ym_action_ok (value W i) (ym_before W i) C ↔ ym_action_ok a (ym_before W i) C)" (by congr))
				(f #"ym_deps_ok D C W N → bytes_at W i a → ym_action_ok (value W i) (ym_before W i) C" (by taut s v p c))
				(g #"ym_deps_ok D C W N → ∃ a bytes_at W i a → ym_action_ok (value W i) (ym_before W i) C" (!! opsElim a f))
				(by taut s t g)))
	))
