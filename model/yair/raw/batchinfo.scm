(define-library (model yair raw batchinfo)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw batchinfoevents) F) model/yair/raw/batchinfoevents:)
		(prefix (only (model yair raw replay) F) model/yair/raw/replay:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/batchinfo"))
		(import-unit F model/yair/raw/batchinfoevents:F)
		(import-unit F model/yair/raw/replay:F)
		(theorem F yg_base_kind ((G M W N class) (t a set))
			#"yg_base G t M W N → a ∈ ex_E G → ex_kind G a = yc_kind (yg_action M W a)" '(Lsyl yg_batch_kind yg_base_batch))
		(theorem F yg_base_loc ((G M W N class) (t a set))
			#"yg_base G t M W N → a ∈ ex_E G → ex_loc G a = yc_loc (yg_action M W a)" '(Lsyl yg_batch_loc yg_base_batch))
		(theorem F yg_base_val ((G M W N class) (t a set))
			#"yg_base G t M W N → a ∈ ex_E G → ex_val G a = yc_val (yg_action M W a)" '(Lsyl yg_batch_val yg_base_batch))
		(theorem F yg_base_R ((G M W N class) (t a set))
			#"yg_base G t M W N → (a ∈ ex_R G ↔ a ∈ ex_E G ∧ yc_kind (yg_action M W a) = kind_read)"
			(proof
				(m #"a ∈ ex_R G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_read" in_ex_R)
				(c #"yg_base G t M W N → a ∈ ex_E G → (ex_kind G a = kind_read ↔ yc_kind (yg_action M W a) = kind_read)" (syl6 Teqeq1 yg_base_kind))
				(by taut m c)))
		(theorem F yg_base_W ((G M W N class) (t a set))
			#"yg_base G t M W N → (a ∈ ex_W G ↔ a ∈ ex_E G ∧ yc_kind (yg_action M W a) = kind_write)"
			(proof
				(m #"a ∈ ex_W G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_write" in_ex_W)
				(c #"yg_base G t M W N → a ∈ ex_E G → (ex_kind G a = kind_write ↔ yc_kind (yg_action M W a) = kind_write)" (syl6 Teqeq1 yg_base_kind))
				(by taut m c)))
		(theorem F yg_base_access ((G M W N class) (t a set))
			#"yg_base G t M W N → a ∈ ex_E G → (a ∈ ex_access G ↔ yc_kind (yg_action M W a) = kind_read ∨ yc_kind (yg_action M W a) = kind_write)"
			(proof
				(r #"yg_base G t M W N → (a ∈ ex_R G ↔ a ∈ ex_E G ∧ yc_kind (yg_action M W a) = kind_read)" yg_base_R)
				(w #"yg_base G t M W N → (a ∈ ex_W G ↔ a ∈ ex_E G ∧ yc_kind (yg_action M W a) = kind_write)" yg_base_W)
				(m #"a ∈ ex_access G ↔ a ∈ ex_R G ∨ a ∈ ex_W G" in_ex_access)
				(by taut r w m)))
		(theorem F yg_base_excl_at ((G M W N class) (t a set))
			#"yg_base G t M W N → a ∈ ex_E G → ex_excl G a = excl_no ∨ (ex_excl G a = excl_yes ∧ a ∈ ex_access G)"
			(proof
				(e #"yg_base G t M W N → a ∈ ex_E G → ex_excl G a = yc_excl (yg_action M W a)" (Lsyl yg_batch_excl yg_base_batch))
				(c #"ex_excl G a = yc_excl (yg_action M W a) → (ex_excl G a = excl_no ∨ (ex_excl G a = excl_yes ∧ a ∈ ex_access G) ↔ yc_excl (yg_action M W a) = excl_no ∨ (yc_excl (yg_action M W a) = excl_yes ∧ a ∈ ex_access G))" (by congr))
				(m #"yg_base G t M W N → a ∈ ex_E G → (a ∈ ex_access G ↔ yc_kind (yg_action M W a) = kind_read ∨ yc_kind (yg_action M W a) = kind_write)" yg_base_access)
				(v #"yg_base G t M W N → a ∈ ex_E G → yc_excl (yg_action M W a) = excl_no ∨ (yc_excl (yg_action M W a) = excl_yes ∧ (yc_kind (yg_action M W a) = kind_read ∨ yc_kind (yg_action M W a) = kind_write))" (syl6 yc_valid_excl yg_base_valid))
				(by taut e c m v)))
		(theorem F yg_base_orders ((G M W N class) (t set)) #"yg_base G t M W N → wf_orders G"
			(proof
				(e #"yg_base G t M W N → a ∈ ex_E G → ex_ord G a = yc_ord (yg_action M W a)" (Lsyl yg_batch_ord yg_base_batch))
				(c #"ex_ord G a = yc_ord (yg_action M W a) → (is_order (ex_ord G a) ∧ (a ∈ ex_access G → ¬ ex_ord G a = ord_sc) ↔ is_order (yc_ord (yg_action M W a)) ∧ (a ∈ ex_access G → ¬ yc_ord (yg_action M W a) = ord_sc))" (by congr))
				(m #"yg_base G t M W N → a ∈ ex_E G → (a ∈ ex_access G ↔ yc_kind (yg_action M W a) = kind_read ∨ yc_kind (yg_action M W a) = kind_write)" yg_base_access)
				(o #"yg_base G t M W N → a ∈ ex_E G → is_order (yc_ord (yg_action M W a))" (syl6 yc_valid_order yg_base_valid))
				(v #"yg_base G t M W N → a ∈ ex_E G → yc_kind (yg_action M W a) = kind_read ∨ yc_kind (yg_action M W a) = kind_write → ¬ yc_ord (yg_action M W a) = ord_sc" (syl6 (syl6 anl yc_valid_access) yg_base_valid))
				(h #"yg_base G t M W N → a ∈ ex_E G → is_order (ex_ord G a) ∧ (a ∈ ex_access G → ¬ ex_ord G a = ord_sc)" (by taut e c m o v))
				(!! iald a h)))
		# Each init write is the tag of its own location
		(theorem F yg_base_init_write ((G M W N class) (t a set)) #"yg_base G t M W N → a ∈ ex_init G → a ∈ ex_W G"
			(proof
				(m #"a ∈ ex_init G ↔ a ∈ ex_E G ∧ ex_tid G a = tid_init" in_ex_init)
				(w #"yg_base G t M W N → (a ∈ ex_W G ↔ a ∈ ex_E G ∧ yc_kind (yg_action M W a) = kind_write)" yg_base_W)
				(k #"yg_base G t M W N → a ∈ ex_init G → yc_kind (yg_action M W a) = kind_write" (syl6 (Lsyl anll anll) yg_base_init_action))
				(by taut m w k)))
		(theorem F yg_base_init_loc ((G M W N class) (t a set)) #"yg_base G t M W N → a ∈ ex_init G → ex_loc G a = yc_right a"
			(proof
				(l #"yg_base G t M W N → a ∈ ex_init G → ex_loc G a = yc_loc (yg_action M W a)" (syl5 (Lsyl anl (bi1i in_ex_init)) yg_base_loc))
				(r #"yg_base G t M W N → a ∈ ex_init G → yc_loc (yg_action M W a) = yc_right a" (syl6 (Lsyl anlr anll) yg_base_init_action))
				(exp (mEqTrd (imp l) (imp r)))))
		(theorem F yg_base_init_tag ((G M W N class) (t a set)) #"yg_base G t M W N → a ∈ ex_init G → a = pair tid_init (ex_loc G a)"
			(proof
				(m #"yg_base G t M W N → (a ∈ ex_init G ↔ a ∈ ex_E G ∧ yc_left a = tid_init)" yg_base_in_init)
				(p #"yg_base G t M W N → a ∈ ex_E G → a = pair (yc_left a) (yc_right a)" (syl6 anl yg_base_parts))
				(r #"yg_base G t M W N → a ∈ ex_init G → yc_right a = ex_loc G a" (syl6 Teqcom yg_base_init_loc))
				(c #"yc_left a = tid_init ∧ yc_right a = ex_loc G a → (a = pair (yc_left a) (yc_right a) ↔ a = pair tid_init (ex_loc G a))" (by congr))
				(by taut m p r c)))
		(theorem F yg_base_wf_init ((G M W N class) (t set)) #"yg_base G t M W N → wf_init G"
			(proof
				(x #"yg_base G t M W N → a ∈ ex_init G → a = pair tid_init (ex_loc G a)" yg_base_init_tag)
				(y #"yg_base G t M W N → b ∈ ex_init G → b = pair tid_init (ex_loc G b)" yg_base_init_tag)
				(c #"ex_loc G a = ex_loc G b → (a = pair tid_init (ex_loc G a) ↔ a = pair tid_init (ex_loc G b))" (by congr))
				(e #"a = pair tid_init (ex_loc G b) → b = pair tid_init (ex_loc G b) → a = b" Teqtr4)
				(h #"yg_base G t M W N → a ∈ ex_init G ∧ b ∈ ex_init G ∧ ex_loc G a = ex_loc G b → a = b" (by taut x y c e))
				(iand (!! iald a yg_base_init_write) (!! iald a (!! iald b h)))))
		(theorem F yg_base_init_value ((G M W N class) (t a set))
			#"yg_base G t M W N → a ∈ ex_init G → yc_initial M (ex_loc G a) (ex_val G a)"
			(proof
				(l #"yg_base G t M W N → a ∈ ex_init G → ex_loc G a = yc_right a" yg_base_init_loc)
				(v #"yg_base G t M W N → a ∈ ex_init G → ex_val G a = yc_val (yg_action M W a)" (syl5 (Lsyl anl (bi1i in_ex_init)) yg_base_val))
				(i #"yg_base G t M W N → a ∈ ex_init G → yc_initial M (yc_right a) (yc_val (yg_action M W a))" (syl6 (Lsyl anr anlr) yg_base_init_action))
				(c #"ex_loc G a = yc_right a ∧ ex_val G a = yc_val (yg_action M W a) → (yc_initial M (ex_loc G a) (ex_val G a) ↔ yc_initial M (yc_right a) (yc_val (yg_action M W a)))" (by congr))
				(by taut l v i c)))
		(theorem F yc_first_state ((P T M L X class) (bound v set)) #"ym_wf P T M → yc_initial M L X → ∃ v (X = v ∧ yq_first M L v)"
			(proof
				(s #"ym_wf P T M ∧ yc_initial M L X → is_set X" (imp yc_initial_set))
				(c #"x = X → (yc_initial M L x ↔ yc_initial M L X)" (by congr))
				(f #"ym_wf P T M → yc_initial M L x → yq_first M L x" yc_initial_first)
				(e #"x = X → X = x" Teqcom)
				(h #"ym_wf P T M ∧ yc_initial M L X ∧ x = X → X = x ∧ yq_first M L x" (by taut c f e))
				(k #"ym_wf P T M ∧ yc_initial M L X ∧ x = X → ∃ v (X = v ∧ yq_first M L v)" (by exi h x))
				(exp (!! opsUse x s k))))
		(theorem F yg_base_init ((G M W N P T class) (t set)) #"yg_base G t M W N → ym_wf P T M → ym_init G M"
			(proof
				(i #"yg_base G t M W N → a ∈ ex_init G → yc_initial M (ex_loc G a) (ex_val G a)" yg_base_init_value)
				(f #"ym_wf P T M → yc_initial M (ex_loc G a) (ex_val G a) → ∃ v (ex_val G a = v ∧ yq_first M (ex_loc G a) v)" (!! yc_first_state v))
				(h #"yg_base G t M W N ∧ ym_wf P T M → a ∈ ex_init G → ∃ v (ex_val G a = v ∧ yq_first M (ex_loc G a) v)" (by taut i f))
				(r #"∀ a (a ∈ ex_init G → ∃ v (ex_val G a = v ∧ yq_first M (ex_loc G a) v)) → ym_init G M" Lid)
				(exp (Lsyl r (!! iald a h)))))
		# Each space store occurs at its own action index
		(theorem F yg_base_own_value ((G M W N class) (t i x set))
			#"yg_base G t M W N → x = pair t i → yg_action M W x = value W i"
			(proof
				(c #"x = pair t i → yg_action M W x = yg_action M W (pair t i)" (by congr))
				(exp (mEqTrd (anwr c) (anwl (Lsyl yg_action_own yg_base_not_init))))))
		(theorem F yg_base_store ((G M W N class) (t i a x set))
			#"yg_base G t M W N → bytes_at W i a → x = pair t i → yc_kind a = kind_write → (x ∈ ex_W G ∧ ex_loc G x = yc_loc a) ∧ ex_val G x = yc_val a"
			(proof
				(n #"yg_base G t M W N → bytes_at W i a → word_below N i" (Lsyl (syl6 anl seq_bound) yg_base_seq))
				(v #"yg_base G t M W N → bytes_at W i a → value W i = a" (Lsyl yc_value_at yg_base_seq))
				(o #"yg_base G t M W N → word_below N i ∧ x = pair t i → x ∈ ex_E G" (syl6 (Lsyl anl (bi1i in_ex_thread)) yg_base_own_at))
				(e #"yg_base G t M W N ∧ bytes_at W i a ∧ x = pair t i → x ∈ ex_E G" (by taut n o))
				(z #"yg_base G t M W N ∧ bytes_at W i a ∧ x = pair t i → yg_action M W x = a" (mEqTrd (sylc yg_base_own_value anll anr) (anwl (imp v))))
				(k #"yg_base G t M W N ∧ bytes_at W i a ∧ x = pair t i → ex_kind G x = yc_kind a" (mEqTrd (sylc yg_base_kind anll e) (Lsyl congr_yc_kind z)))
				(l #"yg_base G t M W N ∧ bytes_at W i a ∧ x = pair t i → ex_loc G x = yc_loc a" (mEqTrd (sylc yg_base_loc anll e) (Lsyl congr_yc_loc z)))
				(y #"yg_base G t M W N ∧ bytes_at W i a ∧ x = pair t i → ex_val G x = yc_val a" (mEqTrd (sylc yg_base_val anll e) (Lsyl congr_yc_val z)))
				(w #"x ∈ ex_W G ↔ x ∈ ex_E G ∧ ex_kind G x = kind_write" in_ex_W)
				(c #"ex_kind G x = yc_kind a → (ex_kind G x = kind_write ↔ yc_kind a = kind_write)" Teqeq1)
				(by taut e k l y w c)))
		(theorem F yg_base_covers ((G M W N class) (t set)) #"yg_base G t M W N → yc_covers G W"
			(proof
				(s #"yg_base G t M W N → bytes_at W i a → x = pair t i → yc_kind a = kind_write → (x ∈ ex_W G ∧ ex_loc G x = yc_loc a) ∧ ex_val G x = yc_val a" yg_base_store)
				(c #"yc_loc a = ym_space → (ex_loc G x = yc_loc a ↔ ex_loc G x = ym_space)" Teqeq2)
				(h #"yg_base G t M W N ∧ (bytes_at W i a ∧ (yc_kind a = kind_write ∧ yc_loc a = ym_space)) ∧ x = pair t i → (x ∈ ex_W G ∧ ex_loc G x = ym_space) ∧ ex_val G x = yc_val a" (by taut s c))
				(k #"yg_base G t M W N ∧ (bytes_at W i a ∧ (yc_kind a = kind_write ∧ yc_loc a = ym_space)) ∧ x = pair t i → ∃ b ((b ∈ ex_W G ∧ ex_loc G b = ym_space) ∧ ex_val G b = yc_val a)" (by exi h x))
				(!! yc_covers_of i a b (exp (!! opsUse x (La1i ym_pair_set) k)))))
	))
