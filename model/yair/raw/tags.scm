(define-library (model yair raw tags)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw finite) F) model/yair/raw/finite:)
		(prefix (only (model yair raw latest) F) model/yair/raw/latest:)
		(prefix (only (model yair raw shape) F) model/yair/raw/shape:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/tags"))
		(import-unit F model/yair/raw/finite:F)
		(import-unit F model/yair/raw/latest:F)
		(import-unit F model/yair/raw/shape:F)
		# The thread has one event per action, init one per location read
		(def F local yg_own_tags ((t set) (dummy i a set)) class #"relation i a (a = pair t i)")
		(def F local yg_init_tags ((W class) (dummy i a set)) class
			#"relation i a (yc_kind (value W i) = kind_read ∧ a = pair tid_init (yc_loc (value W i)))")
		(def F local yg_events ((t set) (W N class)) class
			#"union_class (yg_image (yg_indices N) (yg_own_tags t)) (yg_image (yg_indices N) (yg_init_tags W))")
		(theorem F yg_own_at ((t i a set)) #"related (yg_own_tags t) i a ↔ a = pair t i"
			(proof (c #"j = i ∧ b = a → (b = pair t j ↔ a = pair t i)" (by subst)) (!! related_relation j b c)))
		(theorem F yg_init_at ((W class) (i a set))
			#"related (yg_init_tags W) i a ↔ yc_kind (value W i) = kind_read ∧ a = pair tid_init (yc_loc (value W i))"
			(proof
				(c #"j = i ∧ b = a → (yc_kind (value W j) = kind_read ∧ b = pair tid_init (yc_loc (value W j)) ↔ yc_kind (value W i) = kind_read ∧ a = pair tid_init (yc_loc (value W i)))" (by subst))
				(!! related_relation j b c)))
		(theorem F yg_own_partial ((t set) (D class)) #"yg_partial D (yg_own_tags t)"
			(proof
				(a1 #"related (yg_own_tags t) i a ↔ a = pair t i" yg_own_at)
				(b1 #"related (yg_own_tags t) i b ↔ b = pair t i" yg_own_at)
				(e #"a = pair t i → b = pair t i → a = b" Teqtr4)
				(h #"T. → i ∈ D ∧ related (yg_own_tags t) i a ∧ related (yg_own_tags t) i b → a = b" (by taut a1 b1 e))
				(ax_mp tru (!! yg_partial_of i a b h))))
		(theorem F yg_init_partial ((W D class)) #"yg_partial D (yg_init_tags W)"
			(proof
				(a1 #"related (yg_init_tags W) i a ↔ yc_kind (value W i) = kind_read ∧ a = pair tid_init (yc_loc (value W i))" yg_init_at)
				(b1 #"related (yg_init_tags W) i b ↔ yc_kind (value W i) = kind_read ∧ b = pair tid_init (yc_loc (value W i))" yg_init_at)
				(e #"a = pair tid_init (yc_loc (value W i)) → b = pair tid_init (yc_loc (value W i)) → a = b" Teqtr4)
				(h #"T. → i ∈ D ∧ related (yg_init_tags W) i a ∧ related (yg_init_tags W) i b → a = b" (by taut a1 b1 e))
				(ax_mp tru (!! yg_partial_of i a b h))))
		(theorem F yg_events_finite ((t set) (W N class)) #"pNat N → finite (yg_events t W N)"
			(proof
				(n #"pNat N → finite (yg_indices N)" yg_finite_indices)
				(o #"pNat N → finite (yg_image (yg_indices N) (yg_own_tags t))" (Lmpd (La1i yg_own_partial) (Lsyl yg_finite_image n)))
				(i #"pNat N → finite (yg_image (yg_indices N) (yg_init_tags W))" (Lmpd (La1i yg_init_partial) (Lsyl yg_finite_image n)))
				(Lsyl finite_union (iand o i))))
		(theorem F yg_events_at ((t a set) (W N class))
			#"a ∈ yg_events t W N ↔ a ∈ yg_image (yg_indices N) (yg_own_tags t) ∨ a ∈ yg_image (yg_indices N) (yg_init_tags W)" 'in_union)
		(theorem F yg_event_own ((t a i set) (W N class)) #"word_below N i ∧ a = pair t i → a ∈ yg_events t W N"
			(proof
				(n #"i ∈ yg_indices N ↔ word_below N i" yg_indices_at)
				(o #"related (yg_own_tags t) i a ↔ a = pair t i" yg_own_at)
				(h #"i ∈ yg_indices N ∧ related (yg_own_tags t) i a → a ∈ yg_image (yg_indices N) (yg_own_tags t)" yg_image_of)
				(e #"a ∈ yg_events t W N ↔ a ∈ yg_image (yg_indices N) (yg_own_tags t) ∨ a ∈ yg_image (yg_indices N) (yg_init_tags W)" yg_events_at)
				(by taut n o h e)))
		(theorem F yg_event_init ((t a i set) (W N L class)) #"word_below N i ∧ yc_read W i L ∧ a = pair tid_init L → a ∈ yg_events t W N"
			(proof
				(n #"i ∈ yg_indices N ↔ word_below N i" yg_indices_at)
				(r #"yc_read W i L → yc_kind (value W i) = kind_read ∧ yc_loc (value W i) = L" yc_read_at)
				(c #"yc_loc (value W i) = L → (a = pair tid_init (yc_loc (value W i)) ↔ a = pair tid_init L)" (by congr))
				(o #"related (yg_init_tags W) i a ↔ yc_kind (value W i) = kind_read ∧ a = pair tid_init (yc_loc (value W i))" yg_init_at)
				(h #"i ∈ yg_indices N ∧ related (yg_init_tags W) i a → a ∈ yg_image (yg_indices N) (yg_init_tags W)" yg_image_of)
				(e #"a ∈ yg_events t W N ↔ a ∈ yg_image (yg_indices N) (yg_own_tags t) ∨ a ∈ yg_image (yg_indices N) (yg_init_tags W)" yg_events_at)
				(by taut n r c o h e)))
		# The two projections identify the tag and recover the original pair
		(theorem F yg_tag_parts ((A T B class) (ht #"is_set T") (hb #"is_set B"))
			#"A = pair T B → A = pair (yc_left A) (yc_right A) ∧ yc_left A = T ∧ yc_right A = B"
			(proof
				(l #"A = pair T B → yc_left A = T" (mEqTrd congr_yc_left (La1i (yc_left_of ht hb))))
				(r #"A = pair T B → yc_right A = B" (mEqTrd congr_yc_right (La1i (yc_right_of ht hb))))
				(c #"yc_left A = T ∧ yc_right A = B → (A = pair (yc_left A) (yc_right A) ↔ A = pair T B)" (by congr))
				(by taut l r c)))
		(theorem F yg_own_parts ((t a set) (N class) (bound i set))
			#"a ∈ yg_image (yg_indices N) (yg_own_tags t) → (a = pair (yc_left a) (yc_right a) ∧ yc_left a = t) ∧ ∃ i (word_below N i ∧ yc_right a = i ∧ a = pair t i)"
			(proof
				(m #"a ∈ yg_image (yg_indices N) (yg_own_tags t) ↔ ∃ j (j ∈ yg_indices N ∧ related (yg_own_tags t) j a)" (!! yg_image_at j))
				(n #"j ∈ yg_indices N ↔ word_below N j" yg_indices_at)
				(o #"related (yg_own_tags t) j a ↔ a = pair t j" yg_own_at)
				(p #"a = pair t j → a = pair (yc_left a) (yc_right a) ∧ yc_left a = t ∧ yc_right a = j" (yg_tag_parts set_is_set set_is_set))
				(h #"j ∈ yg_indices N ∧ related (yg_own_tags t) j a → word_below N j ∧ yc_right a = j ∧ a = pair t j" (by taut n o p))
				(e #"j ∈ yg_indices N ∧ related (yg_own_tags t) j a → ∃ i (word_below N i ∧ yc_right a = i ∧ a = pair t i)" (by exi h j))
				(k #"j ∈ yg_indices N ∧ related (yg_own_tags t) j a → (a = pair (yc_left a) (yc_right a) ∧ yc_left a = t) ∧ ∃ i (word_below N i ∧ yc_right a = i ∧ a = pair t i)" (by taut o p e))
				(Lsyl (!! eex j k) (bi1i m))))
		(theorem F yg_init_parts ((a set) (W N class) (bound i set))
			#"a ∈ yg_image (yg_indices N) (yg_init_tags W) → (a = pair (yc_left a) (yc_right a) ∧ yc_left a = tid_init) ∧ ∃ i (word_below N i ∧ yc_read W i (yc_right a))"
			(proof
				(m #"a ∈ yg_image (yg_indices N) (yg_init_tags W) ↔ ∃ j (j ∈ yg_indices N ∧ related (yg_init_tags W) j a)" (!! yg_image_at j))
				(n #"j ∈ yg_indices N ↔ word_below N j" yg_indices_at)
				(o #"related (yg_init_tags W) j a ↔ yc_kind (value W j) = kind_read ∧ a = pair tid_init (yc_loc (value W j))" yg_init_at)
				(p #"a = pair tid_init (yc_loc (value W j)) → a = pair (yc_left a) (yc_right a) ∧ yc_left a = tid_init ∧ yc_right a = yc_loc (value W j)" (yg_tag_parts ym_no_set yc_loc_set))
				(s #"yc_right a = yc_loc (value W j) → yc_loc (value W j) = yc_right a" Teqcom)
				(r #"yc_kind (value W j) = kind_read → yc_loc (value W j) = yc_right a → yc_read W j (yc_right a)" yc_read_of)
				(h #"j ∈ yg_indices N ∧ related (yg_init_tags W) j a → word_below N j ∧ yc_read W j (yc_right a)" (by taut n o p s r))
				(e #"j ∈ yg_indices N ∧ related (yg_init_tags W) j a → ∃ i (word_below N i ∧ yc_read W i (yc_right a))" (by exi h j))
				(k #"j ∈ yg_indices N ∧ related (yg_init_tags W) j a → (a = pair (yc_left a) (yc_right a) ∧ yc_left a = tid_init) ∧ ∃ i (word_below N i ∧ yc_read W i (yc_right a))" (by taut o p e))
				(Lsyl (!! eex j k) (bi1i m))))
		(theorem F yg_event_cases ((t a set) (W N class) (bound i set))
			#"a ∈ yg_events t W N → a = pair (yc_left a) (yc_right a) ∧ ((yc_left a = t ∧ ∃ i (word_below N i ∧ yc_right a = i ∧ a = pair t i)) ∨ (yc_left a = tid_init ∧ ∃ i (word_below N i ∧ yc_read W i (yc_right a))))"
			(proof
				(e #"a ∈ yg_events t W N ↔ a ∈ yg_image (yg_indices N) (yg_own_tags t) ∨ a ∈ yg_image (yg_indices N) (yg_init_tags W)" yg_events_at)
				(o #"a ∈ yg_image (yg_indices N) (yg_own_tags t) → (a = pair (yc_left a) (yc_right a) ∧ yc_left a = t) ∧ ∃ i (word_below N i ∧ yc_right a = i ∧ a = pair t i)" (!! yg_own_parts i))
				(r #"a ∈ yg_image (yg_indices N) (yg_init_tags W) → (a = pair (yc_left a) (yc_right a) ∧ yc_left a = tid_init) ∧ ∃ i (word_below N i ∧ yc_read W i (yc_right a))" (!! yg_init_parts i))
				(by taut e o r)))
		(theorem F yg_event_parts ((t a set) (W N class)) #"a ∈ yg_events t W N → a = pair (yc_left a) (yc_right a) ∧ (yc_left a = t ∨ yc_left a = tid_init)"
			(proof
				(c #"a ∈ yg_events t W N → a = pair (yc_left a) (yc_right a) ∧ ((yc_left a = t ∧ ∃ i (word_below N i ∧ yc_right a = i ∧ a = pair t i)) ∨ (yc_left a = tid_init ∧ ∃ i (word_below N i ∧ yc_read W i (yc_right a))))" (!! yg_event_cases i))
				(by taut c)))
		(theorem F yg_own_index ((t a set) (W N class) (bound i set))
			#"¬ t = tid_init → a ∈ yg_events t W N → yc_left a = t → ∃ i (word_below N i ∧ yc_right a = i ∧ a = pair t i)"
			(proof
				(c #"a ∈ yg_events t W N → a = pair (yc_left a) (yc_right a) ∧ ((yc_left a = t ∧ ∃ i (word_below N i ∧ yc_right a = i ∧ a = pair t i)) ∨ (yc_left a = tid_init ∧ ∃ i (word_below N i ∧ yc_read W i (yc_right a))))" (!! yg_event_cases i))
				(n #"yc_left a = t → yc_left a = tid_init → t = tid_init" Teqtr3)
				(by taut c n)))
		(theorem F yg_init_read ((t a set) (W N class) (bound i set))
			#"¬ t = tid_init → a ∈ yg_events t W N → yc_left a = tid_init → ∃ i (word_below N i ∧ yc_read W i (yc_right a))"
			(proof
				(c #"a ∈ yg_events t W N → a = pair (yc_left a) (yc_right a) ∧ ((yc_left a = t ∧ ∃ i (word_below N i ∧ yc_right a = i ∧ a = pair t i)) ∨ (yc_left a = tid_init ∧ ∃ i (word_below N i ∧ yc_read W i (yc_right a))))" (!! yg_event_cases i))
				(n #"yc_left a = t → yc_left a = tid_init → t = tid_init" Teqtr3)
				(by taut c n)))
	))
