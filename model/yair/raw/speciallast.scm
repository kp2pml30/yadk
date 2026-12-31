(define-library (model yair raw speciallast)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw specialact) F) model/yair/raw/specialact:)
		(prefix (only (model yair raw detcross) F) model/yair/raw/detcross:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/speciallast"))
		(import-unit F model/yair/raw/specialact:F)
		(import-unit F model/yair/raw/detcross:F)
		# The memory and the trace give the last values of the two special locations
		(def F local yc_special ((M W I U H class)) wff
			#"yq_functional U ∧ yc_last M W I ym_space (ym_domain U) ∧ yc_last M W I ym_io H")
		(theorem F yc_special_functional ((M W I U H class)) #"yc_special M W I U H → yq_functional U" 'anll)
		(theorem F yc_special_space ((M W I U H class)) #"yc_special M W I U H → yc_last M W I ym_space (ym_domain U)" 'anlr)
		(theorem F yc_special_io ((M W I U H class)) #"yc_special M W I U H → yc_last M W I ym_io H" 'anr)
		(theorem F yc_special_zero ((P T M W class)) #"ym_wf P T M → yc_special M W mz M mz"
			(proof
				(f #"ym_wf P T M → yq_functional M" yq_wf_functional)
				(s #"yc_last M W mz ym_space (ym_domain M)" (mpbir yc_last_zero yc_initial_space))
				(i #"yc_last M W mz ym_io mz" (mpbir yc_last_zero yc_initial_io))
				(iand (iand f (La1i s)) (La1i i))))
		(theorem F yc_last_after ((M W I A Y Z class))
			#"pNat I → yc_last M W I A Y → yc_after (yc_kind (value W I)) (yc_loc (value W I)) A (yc_val (value W I)) Y Z → yc_last M W (ms I) A Z"
			(proof
				(w #"pNat I → yc_write W I A → yc_last M W (ms I) A (yc_val (value W I))" yc_last_write)
				(s #"pNat I → ¬ yc_write W I A → (yc_last M W I A Y ↔ yc_last M W (ms I) A Y)" yc_last_skip)
				(c #"Z = yc_val (value W I) → (yc_last M W (ms I) A Z ↔ yc_last M W (ms I) A (yc_val (value W I)))" (by congr))
				(d #"Z = Y → (yc_last M W (ms I) A Z ↔ yc_last M W (ms I) A Y)" (by congr))
				(by taut w s c d (yc_write W I A) (yc_after (yc_kind (value W I)) (yc_loc (value W I)) A (yc_val (value W I)) Y Z))))
		(theorem F yc_special_change ((M W I U H V J class))
			#"pNat I → yc_special M W I U H → yc_change (yc_kind (value W I)) (yc_loc (value W I)) (yc_val (value W I)) U H V J → yc_special M W (ms I) V J"
			(proof
				(s #"pNat I → yc_last M W I ym_space (ym_domain U) → yc_after (yc_kind (value W I)) (yc_loc (value W I)) ym_space (yc_val (value W I)) (ym_domain U) (ym_domain V) → yc_last M W (ms I) ym_space (ym_domain V)" yc_last_after)
				(i #"pNat I → yc_last M W I ym_io H → yc_after (yc_kind (value W I)) (yc_loc (value W I)) ym_io (yc_val (value W I)) H J → yc_last M W (ms I) ym_io J" yc_last_after)
				(by taut s i (yc_special M W I U H) (yc_change (yc_kind (value W I)) (yc_loc (value W I)) (yc_val (value W I)) U H V J) (yc_special M W (ms I) V J))))
		(theorem F yc_special_act ((M W N U H V J class) (i a set))
			#"yc_shape W N → yc_special M W i U H → bytes_at W i a → yq_act a U H V J → yc_special M W (ms i) V J"
			(proof
				(q #"yc_shape W N → seq_of W N seq_univ" yc_shape_seq)
				(n #"seq_of W N seq_univ → bytes_at W i a → word_below N i" (syl6 anl seq_bound))
				(b #"word_below N i → pNat i" (word_belowNat Lid))
				(v #"seq_of W N seq_univ → bytes_at W i a → value W i = a" yc_value_at)
				(t #"yc_shape W N → bytes_at W i a → yc_valid a ∧ yc_adj W i a" yc_shape_at)
				(f #"yc_special M W i U H → yq_functional U" yc_special_functional)
				(h #"yq_act a U H V J → yc_valid a → yq_functional U → yc_change (yc_kind a) (yc_loc a) (yc_val a) U H V J" yc_act_change)
				(c #"value W i = a → (yc_change (yc_kind (value W i)) (yc_loc (value W i)) (yc_val (value W i)) U H V J ↔ yc_change (yc_kind a) (yc_loc a) (yc_val a) U H V J)" (by congr))
				(r #"pNat i → yc_special M W i U H → yc_change (yc_kind (value W i)) (yc_loc (value W i)) (yc_val (value W i)) U H V J → yc_special M W (ms i) V J" yc_special_change)
				(by taut q n b v t f h c r)))
		# Project the state of the path so induction needs no extra witnesses
		(def F local yc_special_cut ((M W X class)) wff
			#"yc_special M W (yc_left X) (yc_left (yc_right X)) (yc_right (yc_right X))")
		(theorem F yc_special_pair ((M W X I U H class) (hu #"is_set U") (hh #"is_set H"))
			#"is_set I → X = pair I (pair U H) → (yc_special_cut M W X ↔ yc_special M W I U H)"
			(proof
				(p #"yc_left (pair i (pair U H)) = i" (yc_left_of set_is_set ym_pair_set))
				(q #"yc_right (pair i (pair U H)) = pair U H" (yc_right_of set_is_set ym_pair_set))
				(u #"yc_left (yc_right (pair i (pair U H))) = U" (yc_left_next q hu hh))
				(h #"yc_right (yc_right (pair i (pair U H))) = H" (yc_right_next q hu hh))
				(e #"yc_left (pair i (pair U H)) = i ∧ yc_left (yc_right (pair i (pair U H))) = U ∧ yc_right (yc_right (pair i (pair U H))) = H → (yc_special M W (yc_left (pair i (pair U H))) (yc_left (yc_right (pair i (pair U H)))) (yc_right (yc_right (pair i (pair U H)))) ↔ yc_special M W i U H)" (by congr))
				(b #"yc_special_cut M W (pair i (pair U H)) ↔ yc_special M W i U H" (ax_mp (iani (iani p u) h) e))
				(c #"i = I → ((yc_special_cut M W (pair i (pair U H)) ↔ yc_special M W i U H) ↔ (yc_special_cut M W (pair I (pair U H)) ↔ yc_special M W I U H))" (by congr))
				(d #"X = pair I (pair U H) → (yc_special_cut M W X ↔ yc_special_cut M W (pair I (pair U H)))" (by congr))
				(!! eex i (by taut b c d))))
		(theorem F yc_special_edge ((M W N class) (x y set))
			#"yc_shape W N → yc_special_cut M W x ∧ related (yq_acts W) x y → yc_special_cut M W y"
			(proof
				(n #"yc_shape W N → bytes_at W i a → word_below N i" (Lsyl (syl6 anl seq_bound) yc_shape_seq))
				(s #"word_below N i → is_set (ms i)" (Lsyl (!! eximi u anr) (Lsyl pSuccNat (word_belowNat Lid))))
				(p #"x = pair i (pair m h) → (yc_special_cut M W x ↔ yc_special M W i m h)" (ax_mp set_is_set (yc_special_pair set_is_set set_is_set)))
				(q #"is_set (ms i) → y = pair (ms i) (pair v j) → (yc_special_cut M W y ↔ yc_special M W (ms i) v j)" (yc_special_pair set_is_set set_is_set))
				(r #"yc_shape W N → yc_special M W i m h → bytes_at W i a → yq_act a m h v j → yc_special M W (ms i) v j" yc_special_act)
				(t #"(x = pair i (pair m h) ∧ y = pair (ms i) (pair v j)) ∧ (bytes_at W i a ∧ yq_act a m h v j) → yc_shape W N → yc_special_cut M W x → yc_special_cut M W y" (by taut n s p q r))
				(e #"related (yq_acts W) x y → yc_shape W N → yc_special_cut M W x → yc_special_cut M W y" (!! yd_edge_elim i a m h v j t))
				(by taut e)))
		(theorem F yc_special_reaches ((M W N class) (q z set))
			#"yc_shape W N → yc_special_cut M W q → reaches (yq_acts W) q z → yc_special_cut M W z"
			(proof
				(mq #"q ∈ {v | yc_special_cut M W v} ↔ yc_special_cut M W q" (!! in_abs v (by subst)))
				(mx #"x ∈ {v | yc_special_cut M W v} ↔ yc_special_cut M W x" (!! in_abs v (by subst)))
				(my #"y ∈ {v | yc_special_cut M W v} ↔ yc_special_cut M W y" (!! in_abs v (by subst)))
				(mz1 #"z ∈ {v | yc_special_cut M W v} ↔ yc_special_cut M W z" (!! in_abs v (by subst)))
				(s #"yc_shape W N → yc_special_cut M W x ∧ related (yq_acts W) x y → yc_special_cut M W y" yc_special_edge)
				(f #"yc_shape W N → x ∈ {v | yc_special_cut M W v} ∧ related (yq_acts W) x y → y ∈ {v | yc_special_cut M W v}" (by taut mx my s))
				(g #"yc_shape W N → ∀ x ∀ y (x ∈ {v | yc_special_cut M W v} ∧ related (yq_acts W) x y → y ∈ {v | yc_special_cut M W v})" (!! iald x (!! iald y f)))
				(i #"q ∈ {v | yc_special_cut M W v} → ∀ x ∀ y (x ∈ {v | yc_special_cut M W v} ∧ related (yq_acts W) x y → y ∈ {v | yc_special_cut M W v}) → reaches (yq_acts W) q z → z ∈ {v | yc_special_cut M W v}" (!! reaches_induction x y))
				(by taut mq mz1 g i)))
		(theorem F yc_special_path ((M W N I U H class) (q z j v r set) (hu #"is_set U") (hh #"is_set H"))
			#"yc_shape W N → pNat I → yc_special M W I U H → q = pair I (pair U H) → z = pair j (pair v r) → reaches (yq_acts W) q z → yc_special M W j v r"
			(proof
				(n #"pNat I → is_set I" (!! eximi i anr))
				(a #"is_set I → q = pair I (pair U H) → (yc_special_cut M W q ↔ yc_special M W I U H)" (yc_special_pair hu hh))
				(b #"z = pair j (pair v r) → (yc_special_cut M W z ↔ yc_special M W j v r)" (ax_mp set_is_set (yc_special_pair set_is_set set_is_set)))
				(h #"yc_shape W N → yc_special_cut M W q → reaches (yq_acts W) q z → yc_special_cut M W z" yc_special_reaches)
				(by taut n a b h)))
		(theorem F yc_special_at ((P L T B M class) (s w n m h set) (hm #"is_set M"))
			#"ym_wf P T M → yq_target s w n → yc_shape w n → yq_at P L B M s m h → yc_special M w n m h"
			(proof
				(a #"yq_target s w n → q = pair mz (pair M mz) → z = pair n (pair m h) → yq_at P L B M s m h → reaches (yq_acts w) q z" (yd_target_reaches hm))
				(b #"ym_wf P T M → yc_special M w mz M mz" yc_special_zero)
				(c #"yc_shape w n → pNat mz → yc_special M w mz M mz → q = pair mz (pair M mz) → z = pair n (pair m h) → reaches (yq_acts w) q z → yc_special M w n m h" (yc_special_path hm ym_no_set))
				(n0 #"pNat mz" pZeroNat)
				(d #"q = pair mz (pair M mz) → z = pair n (pair m h) → ym_wf P T M → yq_target s w n → yc_shape w n → yq_at P L B M s m h → yc_special M w n m h" (by taut a b c n0))
				(ax_mp ym_pair_set (!! eex z (ax_mp ym_pair_set (!! eex q d))))))
	))
