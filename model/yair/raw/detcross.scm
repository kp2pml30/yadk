(define-library (model yair raw detcross)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw detpath) F) model/yair/raw/detpath:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/detcross"))
		(import-unit F model/yair/raw/detpath:F)
		# The prefix to a cut is unique even when the path starts in the middle
		(theorem F yd_start_index ((I M H class) (q set))
			#"pNat I → q = pair I (pair M H) → pNat (yd_index q) ∧ yd_index q = I"
			(proof
				(a #"is_set I → q = pair I (pair M H) → yd_index q = I" yd_index_of)
				(b #"yd_index q = I → (pNat (yd_index q) ↔ pNat I)" (by congr))
				(c #"pNat I → is_set I" (!! eximi x anr))
				(by taut a b c)))
		(theorem F yd_between_unique ((W N I M H class) (q r z i m h v j set))
			#"seq_of W N seq_univ → pNat I → q = pair I (pair M H) → r = pair i (pair m h) → z = pair i (pair v j) → reaches (yq_acts W) q r → reaches (yq_acts W) q z → m = v ∧ h = j"
			(proof
				(a #"pNat I → q = pair I (pair M H) → pNat (yd_index q) ∧ yd_index q = I" yd_start_index)
				(e #"r = pair i (pair m h) → yd_index r = i" (ax_mp set_is_set yd_index_of))
				(f #"z = pair i (pair v j) → yd_index z = i" (ax_mp set_is_set yd_index_of))
				(t #"yd_index r = i → yd_index z = i → yd_index r = yd_index z" Teqtr4)
				(u #"seq_of W N seq_univ ∧ pNat (yd_index q) → reaches (yq_acts W) q r → reaches (yq_acts W) q z → yd_index r = yd_index z → r = z" yd_path_unique)
				(p #"r = z → z = pair i (pair v j) → r = pair i (pair v j)" Teqtr)
				(s #"r = pair i (pair m h) → r = pair i (pair v j) → i = i ∧ m = v ∧ h = j" yd_same_source)
				(by taut a e f t u p s)))
		# A path that passes k executes its action from a reachable cut
		(def F local yd_used ((W class) (q k set) (dummy v u a n h x set)) wff
			#"∃ v ∃ u ∃ a ∃ n ∃ h ∃ x ((x = pair k (pair v u) ∧ reaches (yq_acts W) q x) ∧ (bytes_at W k a ∧ yq_act a v u n h))")
		(theorem F yd_use_edge ((W class) (q k x y set))
			#"related (yq_acts W) x y → reaches (yq_acts W) q x → k = yd_index x → yd_used W q k"
			(proof
				(i0 #"x = pair i (pair m h) → yd_index x = i" (ax_mp set_is_set yd_index_of))
				(t #"k = yd_index x → yd_index x = i → k = i" Teqtr)
				(c #"k = i → (x = pair k (pair m h) ↔ x = pair i (pair m h))" (by congr))
				(b #"k = i → (bytes_at W k a ↔ bytes_at W i a)" (by subst))
				(p #"(x = pair k (pair m h) ∧ reaches (yq_acts W) q x) ∧ (bytes_at W k a ∧ yq_act a m h n j) → (x = pair k (pair m h) ∧ reaches (yq_acts W) q x) ∧ (bytes_at W k a ∧ yq_act a m h n j)" Lid)
				(r #"(x = pair k (pair m h) ∧ reaches (yq_acts W) q x) ∧ (bytes_at W k a ∧ yq_act a m h n j) → ∃ v ∃ u ∃ d ∃ l ∃ f ∃ w ((w = pair k (pair v u) ∧ reaches (yq_acts W) q w) ∧ (bytes_at W k d ∧ yq_act d v u l f))" (by exi p m h a n j x))
				(s #"(x = pair k (pair m h) ∧ reaches (yq_acts W) q x) ∧ (bytes_at W k a ∧ yq_act a m h n j) → yd_used W q k" r)
				(g #"(x = pair i (pair m h) ∧ y = pair (ms i) (pair n j)) ∧ (bytes_at W i a ∧ yq_act a m h n j) → reaches (yq_acts W) q x → k = yd_index x → yd_used W q k" (by taut i0 t c b s))
				(!! yd_edge_elim i a m h n j g)))
		(def F local yd_pass ((W class) (q k x set)) wff
			#"reaches (yq_acts W) q x ∧ (paLT k (yd_index x) → yd_used W q k)")
		(theorem F yd_pass_step ((W N class) (q k x y set))
			#"seq_of W N seq_univ ∧ pNat k → yd_pass W q k x ∧ related (yq_acts W) x y → yd_pass W q k y"
			(proof
				(e #"seq_of W N seq_univ → related (yq_acts W) x y → pNat (yd_index x) ∧ yd_index y = ms (yd_index x)" yd_index_step)
				(c #"yd_index y = ms (yd_index x) → (paLT k (yd_index y) ↔ paLT k (ms (yd_index x)))" ordLtCongR)
				(d #"pNat k ∧ pNat (yd_index x) → paLT k (ms (yd_index x)) → k = yd_index x ∨ paLT k (yd_index x)" (by lia :cert ((0 1))))
				(p #"related (yq_acts W) x y → reaches (yq_acts W) q x → k = yd_index x → yd_used W q k" yd_use_edge)
				(s #"reaches (yq_acts W) q x ∧ related (yq_acts W) x y → reaches (yq_acts W) q y" reaches_step)
				(by taut e c d p s (yd_pass W q k x) (yd_pass W q k y))))
		(theorem F yd_pass_path ((W N class) (q k z set))
			#"seq_of W N seq_univ ∧ pNat k → ¬ paLT k (yd_index q) → reaches (yq_acts W) q z → paLT k (yd_index z) → yd_used W q k"
			(proof
				(r #"reaches (yq_acts W) q q" reaches_refl)
				(a #"¬ paLT k (yd_index q) → yd_pass W q k q" (by taut r (yd_pass W q k q)))
				(mq #"q ∈ {v | yd_pass W q k v} ↔ yd_pass W q k q" (!! in_abs v (by subst)))
				(mx #"x ∈ {v | yd_pass W q k v} ↔ yd_pass W q k x" (!! in_abs v (by subst)))
				(my #"y ∈ {v | yd_pass W q k v} ↔ yd_pass W q k y" (!! in_abs v (by subst)))
				(m #"z ∈ {v | yd_pass W q k v} ↔ yd_pass W q k z" (!! in_abs v (by subst)))
				(s #"seq_of W N seq_univ ∧ pNat k → yd_pass W q k x ∧ related (yq_acts W) x y → yd_pass W q k y" yd_pass_step)
				(f #"seq_of W N seq_univ ∧ pNat k → x ∈ {v | yd_pass W q k v} ∧ related (yq_acts W) x y → y ∈ {v | yd_pass W q k v}" (by taut mx my s))
				(g #"seq_of W N seq_univ ∧ pNat k → ∀ x ∀ y (x ∈ {v | yd_pass W q k v} ∧ related (yq_acts W) x y → y ∈ {v | yd_pass W q k v})" (!! iald x (!! iald y f)))
				(i #"q ∈ {v | yd_pass W q k v} → ∀ x ∀ y (x ∈ {v | yd_pass W q k v} ∧ related (yq_acts W) x y → y ∈ {v | yd_pass W q k v}) → reaches (yq_acts W) q z → z ∈ {v | yd_pass W q k v}" (!! reaches_induction x y))
				(by taut a mq m g i (yd_pass W q k z))))
		(theorem F yd_cross ((W N I M H B R class) (q z j k set) (bound v u a n h x set))
			#"seq_of W N seq_univ → pNat I → q = pair I (pair M H) → z = pair j (pair B R) → reaches (yq_acts W) q z → pNat k ∧ (¬ paLT k I ∧ paLT k j) → ∃ v ∃ u ∃ a ∃ n ∃ h ∃ x ((x = pair k (pair v u) ∧ reaches (yq_acts W) q x) ∧ (bytes_at W k a ∧ yq_act a v u n h))"
			(proof
				(b #"pNat I → q = pair I (pair M H) → pNat (yd_index q) ∧ yd_index q = I" yd_start_index)
				(e #"z = pair j (pair B R) → yd_index z = j" (ax_mp set_is_set yd_index_of))
				(c #"yd_index q = I → (paLT k (yd_index q) ↔ paLT k I)" ordLtCongR)
				(d #"yd_index z = j → (paLT k (yd_index z) ↔ paLT k j)" ordLtCongR)
				(p #"seq_of W N seq_univ ∧ pNat k → ¬ paLT k (yd_index q) → reaches (yq_acts W) q z → paLT k (yd_index z) → yd_used W q k" yd_pass_path)
				(g #"yd_used W q k → ∃ v ∃ u ∃ a ∃ n ∃ h ∃ x ((x = pair k (pair v u) ∧ reaches (yq_acts W) q x) ∧ (bytes_at W k a ∧ yq_act a v u n h))" Lid)
				(by taut b e c d p g)))
	))
