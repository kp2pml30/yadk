(define-library (model yair raw batchinfoevents)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw batch) F) model/yair/raw/batch:)
		(prefix (only (model yair raw canonical) F) model/yair/raw/canonical:)
		(prefix (only (model yair raw numbering) F) model/yair/raw/numbering:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/batchinfoevents"))
		(import-unit F model/yair/raw/batch:F)
		(import-unit F model/yair/raw/canonical:F)
		(import-unit F model/yair/raw/numbering:F)
		# Only the initial labels need the well formedness of the program
		(def F local yg_base ((G class) (t set) (M W N class) (dummy a set)) wff
			#"yg_batch G t M W N ∧ ¬ t = tid_init ∧ yc_shape W N ∧ yc_canonical M W N ∧ ∀ a (a ∈ ex_E G ∧ yc_left a = tid_init → yg_is_init M (yc_right a) (yg_action M W a))")
		(theorem F yg_batch_event ((G M W N class) (t a set))
			#"yg_batch G t M W N → (a ∈ ex_E G ↔ a ∈ yg_events t W N)"
			(proof
				(c #"ex_E G = yg_events t W N → (a ∈ ex_E G ↔ a ∈ yg_events t W N)" (by congr))
				(Lsyl c yg_batch_E)))
		(theorem F yg_base_of ((G M W N P T class) (t set))
			#"yg_batch G t M W N → ¬ t = tid_init → yc_shape W N → yc_canonical M W N → ym_wf P T M → yg_base G t M W N"
			(proof
				(e #"yg_batch G t M W N → (a ∈ ex_E G ↔ a ∈ yg_events t W N)" yg_batch_event)
				(i #"ym_wf P T M ∧ yc_shape W N → ¬ t = tid_init → a ∈ yg_events t W N → yc_left a = tid_init → yg_is_init M (yc_right a) (yg_action M W a)" yg_init_label)
				(h #"yg_batch G t M W N ∧ ¬ t = tid_init ∧ yc_shape W N ∧ ym_wf P T M → a ∈ ex_E G ∧ yc_left a = tid_init → yg_is_init M (yc_right a) (yg_action M W a)" (by taut e i))
				(k #"yg_batch G t M W N ∧ ¬ t = tid_init ∧ yc_shape W N ∧ ym_wf P T M → ∀ a (a ∈ ex_E G ∧ yc_left a = tid_init → yg_is_init M (yc_right a) (yg_action M W a))" (!! iald a h))
				(b #"yg_batch G t M W N ∧ ¬ t = tid_init ∧ yc_shape W N ∧ yc_canonical M W N ∧ ∀ a (a ∈ ex_E G ∧ yc_left a = tid_init → yg_is_init M (yc_right a) (yg_action M W a)) → yg_base G t M W N" Lid)
				(by taut k b)))
		(theorem F yg_base_batch ((G M W N class) (t set)) #"yg_base G t M W N → yg_batch G t M W N" (with-dummies (a) 'an4l))
		(theorem F yg_base_not_init ((G M W N class) (t set)) #"yg_base G t M W N → ¬ t = tid_init" (with-dummies (a) 'an3lr))
		(theorem F yg_base_shape ((G M W N class) (t set)) #"yg_base G t M W N → yc_shape W N" (with-dummies (a) 'anllr))
		(theorem F yg_base_canonical ((G M W N class) (t set)) #"yg_base G t M W N → yc_canonical M W N" (with-dummies (a) 'anlr))
		(theorem F yg_base_seq ((G M W N class) (t set)) #"yg_base G t M W N → seq_of W N seq_univ" '(Lsyl yc_shape_seq yg_base_shape))
		(theorem F yg_base_nat ((G M W N class) (t set)) #"yg_base G t M W N → pNat N" '(Lsyl seq_nat yg_base_seq))
		(theorem F yg_base_event ((G M W N class) (t a set))
			#"yg_base G t M W N → (a ∈ ex_E G ↔ a ∈ yg_events t W N)" '(Lsyl yg_batch_event yg_base_batch))
		(theorem F yg_base_parts ((G M W N class) (t a set))
			#"yg_base G t M W N → a ∈ ex_E G → a = pair (yc_left a) (yc_right a) ∧ (yc_left a = t ∨ yc_left a = tid_init)"
			(proof
				(e #"yg_base G t M W N → (a ∈ ex_E G ↔ a ∈ yg_events t W N)" yg_base_event)
				(p #"a ∈ yg_events t W N → a = pair (yc_left a) (yc_right a) ∧ (yc_left a = t ∨ yc_left a = tid_init)" yg_event_parts)
				(by taut e p)))
		(theorem F yg_base_tid ((G M W N class) (t a set))
			#"yg_base G t M W N → a ∈ ex_E G → ex_tid G a = yc_left a" '(Lsyl yg_batch_tid yg_base_batch))
		(theorem F yg_base_in_thread ((G M W N U class) (t a set))
			#"yg_base G t M W N → (a ∈ ex_thread G U ↔ a ∈ ex_E G ∧ yc_left a = U)"
			(proof
				(m #"a ∈ ex_thread G U ↔ a ∈ ex_E G ∧ ex_tid G a = U" in_ex_thread)
				(e #"yg_base G t M W N → a ∈ ex_E G → ex_tid G a = yc_left a" yg_base_tid)
				(c #"ex_tid G a = yc_left a → (ex_tid G a = U ↔ yc_left a = U)" (by congr))
				(by taut m e c)))
		(theorem F yg_base_in_init ((G M W N class) (t a set))
			#"yg_base G t M W N → (a ∈ ex_init G ↔ a ∈ ex_E G ∧ yc_left a = tid_init)" 'yg_base_in_thread)
		(theorem F yg_base_in_own ((G M W N class) (t a set))
			#"yg_base G t M W N → (a ∈ ex_thread G t ↔ a ∈ ex_E G ∧ ¬ yc_left a = tid_init)"
			(proof
				(m #"yg_base G t M W N → (a ∈ ex_thread G t ↔ a ∈ ex_E G ∧ yc_left a = t)" yg_base_in_thread)
				(p #"yg_base G t M W N → a ∈ ex_E G → yc_left a = t ∨ yc_left a = tid_init" (syl6 anr yg_base_parts))
				(n #"yg_base G t M W N → ¬ t = tid_init" yg_base_not_init)
				(e #"yc_left a = t → yc_left a = tid_init → t = tid_init" Teqtr3)
				(by taut m p n e)))
		(theorem F yg_base_single ((G M W N class) (t set)) #"yg_base G t M W N → single_thread G"
			(proof
				(p #"yg_base G t M W N → a ∈ ex_E G → yc_left a = t ∨ yc_left a = tid_init" (syl6 anr yg_base_parts))
				(e #"yg_base G t M W N → a ∈ ex_E G → ex_tid G a = yc_left a" yg_base_tid)
				(c #"ex_tid G a = yc_left a → (ex_tid G a = tid_init ∨ ex_tid G a = t ↔ yc_left a = tid_init ∨ yc_left a = t)" (by congr))
				(h #"yg_base G t M W N → a ∈ ex_E G → ex_tid G a = tid_init ∨ ex_tid G a = t" (by taut p e c))
				(k #"yg_base G t M W N → ∀ a (a ∈ ex_E G → ex_tid G a = tid_init ∨ ex_tid G a = t)" (!! iald a h))
				(by exi k t)))
		# Own events and their action numbers determine each other
		(theorem F yg_base_own_at ((G M W N class) (t i a set))
			#"yg_base G t M W N → word_below N i ∧ a = pair t i → a ∈ ex_thread G t"
			(proof
				(m #"yg_base G t M W N → (a ∈ ex_thread G t ↔ a ∈ ex_E G ∧ yc_left a = t)" yg_base_in_thread)
				(e #"yg_base G t M W N → (a ∈ ex_E G ↔ a ∈ yg_events t W N)" yg_base_event)
				(o #"word_below N i ∧ a = pair t i → a ∈ yg_events t W N" yg_event_own)
				(l #"a = pair t i → yc_left a = t" (mEqTrd congr_yc_left (La1i (anli yc_pair_parts))))
				(by taut m e o l)))
		(theorem F yg_base_own_exists ((G M W N class) (t i set) (bound a set))
			#"yg_base G t M W N → word_below N i → ∃ a (a ∈ ex_thread G t ∧ a = pair t i)"
			(proof
				(o #"yg_base G t M W N → word_below N i ∧ b = pair t i → b ∈ ex_thread G t" yg_base_own_at)
				(h #"yg_base G t M W N ∧ word_below N i ∧ b = pair t i → b ∈ ex_thread G t ∧ b = pair t i" (by taut o))
				(k #"yg_base G t M W N ∧ word_below N i ∧ b = pair t i → ∃ a (a ∈ ex_thread G t ∧ a = pair t i)" (by exi h b))
				(exp (!! opsUse b (La1i ym_pair_set) k))))
		(theorem F yg_base_own_index ((G M W N class) (t a set) (bound i set))
			#"yg_base G t M W N → a ∈ ex_thread G t → ∃ i (word_below N i ∧ yc_right a = i ∧ a = pair t i)"
			(proof
				(m #"yg_base G t M W N → (a ∈ ex_thread G t ↔ a ∈ ex_E G ∧ yc_left a = t)" yg_base_in_thread)
				(e #"yg_base G t M W N → (a ∈ ex_E G ↔ a ∈ yg_events t W N)" yg_base_event)
				(n #"yg_base G t M W N → ¬ t = tid_init" yg_base_not_init)
				(o #"¬ t = tid_init → a ∈ yg_events t W N → yc_left a = t → ∃ i (word_below N i ∧ yc_right a = i ∧ a = pair t i)" (!! yg_own_index i))
				(by taut m e n o)))
		(theorem F yg_base_own_action ((G M W N class) (t a set))
			#"yg_base G t M W N → a ∈ ex_thread G t → yg_action M W a = value W (yc_right a)"
			(proof
				(m #"yg_base G t M W N → (a ∈ ex_thread G t ↔ a ∈ ex_E G ∧ ¬ yc_left a = tid_init)" yg_base_in_own)
				(o #"¬ yc_left a = tid_init → yg_action M W a = value W (yc_right a)" yg_choose_no)
				(by taut m o)))
		# Init events are indexed by the locations of reads
		(theorem F yg_base_init_at ((G M W N L class) (t i a set))
			#"yg_base G t M W N → word_below N i ∧ yc_read W i L ∧ a = pair tid_init L → a ∈ ex_init G"
			(proof
				(m #"yg_base G t M W N → (a ∈ ex_init G ↔ a ∈ ex_E G ∧ yc_left a = tid_init)" yg_base_in_init)
				(e #"yg_base G t M W N → (a ∈ ex_E G ↔ a ∈ yg_events t W N)" yg_base_event)
				(o #"word_below N i ∧ yc_read W i L ∧ a = pair tid_init L → a ∈ yg_events t W N" yg_event_init)
				(r #"yc_read W i L → yc_loc (value W i) = L" (anrd yc_read_at))
				(c #"yc_loc (value W i) = L → (a = pair tid_init (yc_loc (value W i)) ↔ a = pair tid_init L)" (by congr))
				(l #"a = pair tid_init (yc_loc (value W i)) → yc_left a = tid_init" (mEqTrd congr_yc_left (La1i (yc_left_of ym_no_set yc_loc_set))))
				(by taut m e o r c l)))
		(theorem F yg_base_init_exists ((G M W N L class) (t i set) (bound a set))
			#"yg_base G t M W N → word_below N i ∧ yc_read W i L → ∃ a (a ∈ ex_init G ∧ a = pair tid_init L)"
			(proof
				(o #"yg_base G t M W N → word_below N i ∧ yc_read W i L ∧ b = pair tid_init L → b ∈ ex_init G" yg_base_init_at)
				(h #"yg_base G t M W N ∧ (word_below N i ∧ yc_read W i L) ∧ b = pair tid_init L → b ∈ ex_init G ∧ b = pair tid_init L" (by taut o))
				(k #"yg_base G t M W N ∧ (word_below N i ∧ yc_read W i L) ∧ b = pair tid_init L → ∃ a (a ∈ ex_init G ∧ a = pair tid_init L)" (by exi h b))
				(exp (!! opsUse b (La1i ym_pair_set) k))))
		(theorem F yg_base_init_action ((G M W N class) (t a set))
			#"yg_base G t M W N → a ∈ ex_init G → yg_is_init M (yc_right a) (yg_action M W a)"
			(proof
				(m #"yg_base G t M W N → (a ∈ ex_init G ↔ a ∈ ex_E G ∧ yc_left a = tid_init)" yg_base_in_init)
				(h #"yg_base G t M W N → ∀ x (x ∈ ex_E G ∧ yc_left x = tid_init → yg_is_init M (yc_right x) (yg_action M W x))" anr)
				(i #"yg_base G t M W N → a ∈ ex_E G ∧ yc_left a = tid_init → yg_is_init M (yc_right a) (yg_action M W a)" (by inst h a))
				(by taut m i)))
		(theorem F yg_base_valid ((G M W N class) (t a set))
			#"yg_base G t M W N → a ∈ ex_E G → yc_valid (yg_action M W a)"
			(proof
				(m #"yg_base G t M W N → (a ∈ ex_init G ↔ a ∈ ex_E G ∧ yc_left a = tid_init)" yg_base_in_init)
				(p #"yg_base G t M W N → a ∈ ex_E G → yc_left a = t ∨ yc_left a = tid_init" (syl6 anr yg_base_parts))
				(i #"yg_base G t M W N → a ∈ ex_init G → yc_valid (yg_action M W a)" (syl6 anr yg_base_init_action))
				(s #"yg_base G t M W N → yc_shape W N" yg_base_shape)
				(n #"yg_base G t M W N → ¬ t = tid_init" yg_base_not_init)
				(e #"yg_base G t M W N → (a ∈ ex_E G ↔ a ∈ yg_events t W N)" yg_base_event)
				(o #"yc_shape W N → ¬ t = tid_init → a ∈ yg_events t W N → yc_left a = t → yc_valid (yg_action M W a)" yg_own_valid)
				(by taut m p i s n e o)))
	))
