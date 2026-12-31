(define-library (model yair raw batchrf)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw batchmo) F) model/yair/raw/batchmo:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/batchrf"))
		(import-unit F model/yair/raw/batchmo:F)
		# The source is the init event if the prefix has no write to this location
		(theorem F yg_base_rf_edge ((G M W N class) (t a b set))
			#"yg_base G t M W N → (related (ex_rf G) a b ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ((¬ yc_left b = tid_init ∧ yc_kind (yg_action M W b) = kind_read) ∧ ((yc_left a = tid_init ∧ yc_loc (yg_action M W a) = yc_loc (yg_action M W b) ∧ yc_clear W (yc_right b) (yc_loc (yg_action M W b))) ∨ (¬ yc_left a = tid_init ∧ yc_latest W (yc_right b) (yc_loc (yg_action M W b)) (yc_right a)))))"
			(proof
				(c #"ex_rf G = yg_edge_rf (ex_E G) M W → (related (ex_rf G) a b ↔ related (yg_edge_rf (ex_E G) M W) a b)" (by congr))
				(bitrd (Lsyl c (Lsyl yg_batch_rf yg_base_batch)) (La1i yg_edge_rf_at))))
		(theorem F yg_base_rf ((G M W N class) (t a b set))
			#"yg_base G t M W N → (related (ex_rf G) a b ↔ (b ∈ ex_thread G t ∧ b ∈ ex_R G) ∧ ((a ∈ ex_init G ∧ ex_loc G a = ex_loc G b ∧ yc_clear W (yc_right b) (ex_loc G b)) ∨ (a ∈ ex_thread G t ∧ yc_latest W (yc_right b) (ex_loc G b) (yc_right a))))"
			(proof
				(e #"yg_base G t M W N → (related (ex_rf G) a b ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ((¬ yc_left b = tid_init ∧ yc_kind (yg_action M W b) = kind_read) ∧ ((yc_left a = tid_init ∧ yc_loc (yg_action M W a) = yc_loc (yg_action M W b) ∧ yc_clear W (yc_right b) (yc_loc (yg_action M W b))) ∨ (¬ yc_left a = tid_init ∧ yc_latest W (yc_right b) (yc_loc (yg_action M W b)) (yc_right a)))))" yg_base_rf_edge)
				(i #"yg_base G t M W N → (a ∈ ex_init G ↔ a ∈ ex_E G ∧ yc_left a = tid_init)" yg_base_in_init)
				(o #"yg_base G t M W N → (a ∈ ex_thread G t ↔ a ∈ ex_E G ∧ ¬ yc_left a = tid_init)" yg_base_in_own)
				(p #"yg_base G t M W N → (b ∈ ex_thread G t ↔ b ∈ ex_E G ∧ ¬ yc_left b = tid_init)" yg_base_in_own)
				(r #"yg_base G t M W N → (b ∈ ex_R G ↔ b ∈ ex_E G ∧ yc_kind (yg_action M W b) = kind_read)" yg_base_R)
				(s #"yg_base G t M W N → a ∈ ex_E G ∧ b ∈ ex_E G → (ex_loc G a = ex_loc G b ↔ yc_loc (yg_action M W a) = yc_loc (yg_action M W b))" yg_base_same_loc)
				(l #"yg_base G t M W N → b ∈ ex_E G → ex_loc G b = yc_loc (yg_action M W b)" yg_base_loc)
				(c #"ex_loc G b = yc_loc (yg_action M W b) → (yc_clear W (yc_right b) (ex_loc G b) ↔ yc_clear W (yc_right b) (yc_loc (yg_action M W b)))" (by congr))
				(d #"ex_loc G b = yc_loc (yg_action M W b) → (yc_latest W (yc_right b) (ex_loc G b) (yc_right a) ↔ yc_latest W (yc_right b) (yc_loc (yg_action M W b)) (yc_right a))" (by congr))
				(by taut e i o p r s l c d)))
		(theorem F yg_base_rf_po ((G M W N class) (t a b set))
			#"yg_base G t M W N → related (ex_rf G) a b → related (ex_po G) a b"
			(proof
				(r #"yg_base G t M W N → related (ex_rf G) a b → (b ∈ ex_thread G t ∧ b ∈ ex_R G) ∧ ((a ∈ ex_init G ∧ ex_loc G a = ex_loc G b ∧ yc_clear W (yc_right b) (ex_loc G b)) ∨ (a ∈ ex_thread G t ∧ yc_latest W (yc_right b) (ex_loc G b) (yc_right a)))" (bi1d yg_base_rf))
				(o #"yg_base G t M W N → (b ∈ ex_thread G t ↔ b ∈ ex_E G ∧ ¬ b ∈ ex_init G)" yg_base_own_event)
				(i #"yg_base G t M W N → a ∈ ex_init G ∧ b ∈ ex_E G ∧ ¬ b ∈ ex_init G → related (ex_po G) a b" yg_base_po_init)
				(p #"yg_base G t M W N → a ∈ ex_thread G t ∧ b ∈ ex_thread G t → (paLT (yc_right a) (yc_right b) ↔ related (ex_po G) a b)" yg_base_po_own)
				(l #"yc_latest W (yc_right b) (ex_loc G b) (yc_right a) → paLT (yc_right a) (yc_right b)" (anrd (anld yc_latest_data)))
				(by taut r o i p l)))
		(theorem F yg_base_own_fields ((G M W N class) (t a set))
			#"yg_base G t M W N → a ∈ ex_thread G t → ex_kind G a = yc_kind (value W (yc_right a)) ∧ ex_loc G a = yc_loc (value W (yc_right a)) ∧ ex_val G a = yc_val (value W (yc_right a))"
			(proof
				(e #"a ∈ ex_thread G t → a ∈ ex_E G" (Lsyl anl (bi1i in_ex_thread)))
				(k #"yg_base G t M W N → a ∈ ex_E G → ex_kind G a = yc_kind (yg_action M W a)" yg_base_kind)
				(l #"yg_base G t M W N → a ∈ ex_E G → ex_loc G a = yc_loc (yg_action M W a)" yg_base_loc)
				(v #"yg_base G t M W N → a ∈ ex_E G → ex_val G a = yc_val (yg_action M W a)" yg_base_val)
				(a1 #"yg_base G t M W N → a ∈ ex_thread G t → yg_action M W a = value W (yc_right a)" yg_base_own_action)
				(c #"yg_action M W a = value W (yc_right a) → (ex_kind G a = yc_kind (yg_action M W a) ∧ ex_loc G a = yc_loc (yg_action M W a) ∧ ex_val G a = yc_val (yg_action M W a) ↔ ex_kind G a = yc_kind (value W (yc_right a)) ∧ ex_loc G a = yc_loc (value W (yc_right a)) ∧ ex_val G a = yc_val (value W (yc_right a)))" (by congr))
				(by taut e k l v a1 c)))
		(theorem F yg_base_own_write ((G M W N L class) (t a set))
			#"yg_base G t M W N → a ∈ ex_thread G t → (yc_write W (yc_right a) L ↔ a ∈ ex_W G ∧ ex_loc G a = L)"
			(proof
				(e #"a ∈ ex_thread G t → a ∈ ex_E G" (Lsyl anl (bi1i in_ex_thread)))
				(w #"a ∈ ex_W G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_write" in_ex_W)
				(f #"yg_base G t M W N → a ∈ ex_thread G t → ex_kind G a = yc_kind (value W (yc_right a)) ∧ ex_loc G a = yc_loc (value W (yc_right a))" (syl6 anl yg_base_own_fields))
				(c #"ex_kind G a = yc_kind (value W (yc_right a)) ∧ ex_loc G a = yc_loc (value W (yc_right a)) → (ex_kind G a = kind_write ∧ ex_loc G a = L ↔ yc_kind (value W (yc_right a)) = kind_write ∧ yc_loc (value W (yc_right a)) = L)" (by congr))
				(by taut e w f c (yc_write W (yc_right a) L))))
		(theorem F yg_base_R_own ((G M W N class) (t b set)) #"yg_base G t M W N → b ∈ ex_R G → b ∈ ex_thread G t"
			(proof
				(e #"b ∈ ex_R G → b ∈ ex_E G" (Lsyl anl (bi1i in_ex_R)))
				(d #"b ∈ ex_R G → ¬ b ∈ ex_W G" ex_R_not_W)
				(i #"yg_base G t M W N → b ∈ ex_init G → b ∈ ex_W G" yg_base_init_write)
				(o #"yg_base G t M W N → (b ∈ ex_thread G t ↔ b ∈ ex_E G ∧ ¬ b ∈ ex_init G)" yg_base_own_event)
				(by taut e d i o)))
		(theorem F yg_base_read ((G M W N class) (t b set))
			#"yg_base G t M W N → b ∈ ex_R G → yc_read W (yc_right b) (ex_loc G b)"
			(proof
				(k #"b ∈ ex_R G → ex_kind G b = kind_read" (Lsyl anr (bi1i in_ex_R)))
				(o #"yg_base G t M W N → b ∈ ex_R G → b ∈ ex_thread G t" yg_base_R_own)
				(f #"yg_base G t M W N → b ∈ ex_thread G t → ex_kind G b = yc_kind (value W (yc_right b)) ∧ ex_loc G b = yc_loc (value W (yc_right b))" (syl6 anl yg_base_own_fields))
				(c #"ex_kind G b = yc_kind (value W (yc_right b)) → (ex_kind G b = kind_read ↔ yc_kind (value W (yc_right b)) = kind_read)" Teqeq1)
				(d #"ex_loc G b = yc_loc (value W (yc_right b)) → yc_loc (value W (yc_right b)) = ex_loc G b" Teqcom)
				(by taut k o f c d (yc_read W (yc_right b) (ex_loc G b)))))
		(theorem F yg_base_read_index ((G M W N class) (t b set) (bound i set))
			#"yg_base G t M W N → b ∈ ex_R G → ∃ i (word_below N i ∧ yc_right b = i ∧ yc_read W i (ex_loc G b))"
			(proof
				(o #"yg_base G t M W N → b ∈ ex_R G → b ∈ ex_thread G t" yg_base_R_own)
				(p #"yg_base G t M W N → b ∈ ex_thread G t → ∃ i (word_below N i ∧ yc_right b = i ∧ b = pair t i)" (!! yg_base_own_index i))
				(r #"yg_base G t M W N → b ∈ ex_R G → yc_read W (yc_right b) (ex_loc G b)" yg_base_read)
				(c #"yc_right b = i → (yc_read W (yc_right b) (ex_loc G b) ↔ yc_read W i (ex_loc G b))" (by congr))
				(h #"yc_read W (yc_right b) (ex_loc G b) → word_below N i ∧ yc_right b = i ∧ b = pair t i → word_below N i ∧ yc_right b = i ∧ yc_read W i (ex_loc G b)" (by taut c))
				(g #"yc_read W (yc_right b) (ex_loc G b) → ∃ i (word_below N i ∧ yc_right b = i ∧ b = pair t i) → ∃ i (word_below N i ∧ yc_right b = i ∧ yc_read W i (ex_loc G b))" (!! eximd i h))
				(by taut o p r g)))
		# The canonical read and its source both give the last value at the cut
		(theorem F yg_base_read_last ((G M W N class) (t b set))
			#"yg_base G t M W N → b ∈ ex_R G → yc_last M W (yc_right b) (ex_loc G b) (ex_val G b)"
			(proof
				(o #"yg_base G t M W N → b ∈ ex_R G → b ∈ ex_thread G t" yg_base_R_own)
				(v #"yg_base G t M W N → b ∈ ex_thread G t → ex_val G b = yc_val (value W (yc_right b))" (syl6 anr yg_base_own_fields))
				(p #"yg_base G t M W N → b ∈ ex_R G → ∃ i (word_below N i ∧ yc_right b = i ∧ yc_read W i (ex_loc G b))" (!! yg_base_read_index i))
				(r #"yc_read W i (ex_loc G b) → yc_kind (value W i) = kind_read ∧ yc_loc (value W i) = ex_loc G b" yc_read_at)
				(q #"yg_base G t M W N → word_below N i ∧ yc_kind (value W i) = kind_read → yc_last M W i (yc_loc (value W i)) (yc_val (value W i))" (Lsyl yc_canonical_at yg_base_canonical))
				(c #"yc_loc (value W i) = ex_loc G b → (yc_last M W i (yc_loc (value W i)) (yc_val (value W i)) ↔ yc_last M W i (ex_loc G b) (yc_val (value W i)))" (by congr))
				(d #"yc_right b = i → (yc_last M W (yc_right b) (ex_loc G b) (yc_val (value W (yc_right b))) ↔ yc_last M W i (ex_loc G b) (yc_val (value W i)))" (by congr))
				(e #"ex_val G b = yc_val (value W (yc_right b)) → (yc_last M W (yc_right b) (ex_loc G b) (ex_val G b) ↔ yc_last M W (yc_right b) (ex_loc G b) (yc_val (value W (yc_right b))))" (by congr))
				(h #"yg_base G t M W N ∧ b ∈ ex_R G → word_below N i ∧ yc_right b = i ∧ yc_read W i (ex_loc G b) → yc_last M W (yc_right b) (ex_loc G b) (ex_val G b)" (by taut o v r q c d e))
				(exp (Lmpd (imp p) (!! opsElim i h)))))
		(theorem F yg_base_source_last ((G M W N class) (t a b set))
			#"yg_base G t M W N → related (ex_rf G) a b → (a ∈ ex_W G ∧ ex_loc G a = ex_loc G b) ∧ yc_last M W (yc_right b) (ex_loc G b) (ex_val G a)"
			(proof
				(r #"yg_base G t M W N → related (ex_rf G) a b → (a ∈ ex_init G ∧ ex_loc G a = ex_loc G b ∧ yc_clear W (yc_right b) (ex_loc G b)) ∨ (a ∈ ex_thread G t ∧ yc_latest W (yc_right b) (ex_loc G b) (yc_right a))" (syl6 anr (bi1d yg_base_rf)))
				(i #"yg_base G t M W N → a ∈ ex_init G → a ∈ ex_W G" yg_base_init_write)
				(v #"yg_base G t M W N → a ∈ ex_init G → yc_initial M (ex_loc G a) (ex_val G a)" yg_base_init_value)
				(c #"ex_loc G a = ex_loc G b → (yc_initial M (ex_loc G a) (ex_val G a) ↔ yc_initial M (ex_loc G b) (ex_val G a))" (by congr))
				(p #"yc_clear W (yc_right b) (ex_loc G b) → yc_initial M (ex_loc G b) (ex_val G a) → yc_last M W (yc_right b) (ex_loc G b) (ex_val G a)" yc_last_of_clear)
				(d #"yc_latest W (yc_right b) (ex_loc G b) (yc_right a) → yc_write W (yc_right a) (ex_loc G b)" (anrd yc_latest_data))
				(w #"yg_base G t M W N → a ∈ ex_thread G t → (yc_write W (yc_right a) (ex_loc G b) ↔ a ∈ ex_W G ∧ ex_loc G a = ex_loc G b)" yg_base_own_write)
				(o #"yg_base G t M W N → a ∈ ex_thread G t → yc_val (value W (yc_right a)) = ex_val G a" (syl6 Teqcom (syl6 anr yg_base_own_fields)))
				(q #"yc_latest W (yc_right b) (ex_loc G b) (yc_right a) → yc_val (value W (yc_right a)) = ex_val G a → yc_last M W (yc_right b) (ex_loc G b) (ex_val G a)" yc_last_of_latest)
				(by taut r i v c p d w o q)))
		(theorem F yg_base_rf_at ((G M W N class) (t a b set))
			#"yg_base G t M W N → related (ex_rf G) a b → (a ∈ ex_W G ∧ b ∈ ex_R G) ∧ (ex_loc G a = ex_loc G b ∧ ex_val G a = ex_val G b)"
			(proof
				(r #"yg_base G t M W N → related (ex_rf G) a b → b ∈ ex_R G" (syl6 anlr (bi1d yg_base_rf)))
				(w #"yg_base G t M W N → related (ex_rf G) a b → (a ∈ ex_W G ∧ ex_loc G a = ex_loc G b) ∧ yc_last M W (yc_right b) (ex_loc G b) (ex_val G a)" yg_base_source_last)
				(l #"yg_base G t M W N → b ∈ ex_R G → yc_last M W (yc_right b) (ex_loc G b) (ex_val G b)" yg_base_read_last)
				(u #"yc_last M W (yc_right b) (ex_loc G b) (ex_val G a) → yc_last M W (yc_right b) (ex_loc G b) (ex_val G b) → ex_val G a = ex_val G b" yc_last_one)
				(by taut r w l u)))
		(theorem F yg_base_rf_unique ((G M W N class) (t a b c set))
			#"yg_base G t M W N → related (ex_rf G) a c ∧ related (ex_rf G) b c → a = b"
			(proof
				(x #"yg_base G t M W N → related (ex_rf G) a c → (a ∈ ex_init G ∧ ex_loc G a = ex_loc G c ∧ yc_clear W (yc_right c) (ex_loc G c)) ∨ (a ∈ ex_thread G t ∧ yc_latest W (yc_right c) (ex_loc G c) (yc_right a))" (syl6 anr (bi1d yg_base_rf)))
				(y #"yg_base G t M W N → related (ex_rf G) b c → (b ∈ ex_init G ∧ ex_loc G b = ex_loc G c ∧ yc_clear W (yc_right c) (ex_loc G c)) ∨ (b ∈ ex_thread G t ∧ yc_latest W (yc_right c) (ex_loc G c) (yc_right b))" (syl6 anr (bi1d yg_base_rf)))
				(d #"yc_clear W (yc_right c) (ex_loc G c) → ¬ yc_latest W (yc_right c) (ex_loc G c) (yc_right a)" yc_clear_not_latest)
				(e #"yc_clear W (yc_right c) (ex_loc G c) → ¬ yc_latest W (yc_right c) (ex_loc G c) (yc_right b)" yc_clear_not_latest)
				(f #"yg_base G t M W N → ∀ u ∀ v (u ∈ ex_init G ∧ v ∈ ex_init G ∧ ex_loc G u = ex_loc G v → u = v)" (anrd yg_base_wf_init))
				(i #"yg_base G t M W N → a ∈ ex_init G ∧ b ∈ ex_init G ∧ ex_loc G a = ex_loc G b → a = b" (by inst f a b))
				(l #"ex_loc G a = ex_loc G c → ex_loc G b = ex_loc G c → ex_loc G a = ex_loc G b" Teqtr4)
				(m #"yc_latest W (yc_right c) (ex_loc G c) (yc_right a) → yc_latest W (yc_right c) (ex_loc G c) (yc_right b) → yc_right a = yc_right b" yc_latest_unique)
				(p #"yg_base G t M W N → a ∈ ex_thread G t → a = pair t (yc_right a)" (syl6 anr yg_base_order_key))
				(q #"yg_base G t M W N → b ∈ ex_thread G t → b = pair t (yc_right b)" (syl6 anr yg_base_order_key))
				(k #"yc_right a = yc_right b → (a = pair t (yc_right a) ↔ a = pair t (yc_right b))" (by congr))
				(j #"a = pair t (yc_right b) → b = pair t (yc_right b) → a = b" Teqtr4)
				(by taut x y d e i l m p q k j)))
		(theorem F yg_base_wf_rf ((G M W N class) (t set)) #"yg_base G t M W N → wf_rf G"
			(proof
				(r #"yg_base G t M W N → relation_on (ex_E G) (ex_rf G)" (Lsyl yg_batch_rf_on yg_base_batch))
				(p #"yg_base G t M W N → related (ex_rf G) a b ∧ ex_tid G a = ex_tid G b → related (ex_po G) a b" (syl5 anl yg_base_rf_po))
				(iand (iand (iand r (!! iald a (!! iald b yg_base_rf_at))) (!! iald a (!! iald b (!! iald c yg_base_rf_unique)))) (!! iald a (!! iald b p)))))
		# Reads supply their init tags even if some earlier store overrides them
		(theorem F yg_base_read_init ((G M W N L class) (t i set) (bound a set))
			#"yg_base G t M W N → word_below N i ∧ yc_read W i L → ∃ a (a ∈ ex_init G ∧ ex_loc G a = L)"
			(proof
				(x #"yg_base G t M W N → word_below N i ∧ yc_read W i L → ∃ a (a ∈ ex_init G ∧ a = pair tid_init L)" (!! yg_base_init_exists a))
				(r #"yc_read W i L → yc_loc (value W i) = L" (anrd yc_read_at))
				(c #"yc_loc (value W i) = L → (a = pair tid_init (yc_loc (value W i)) ↔ a = pair tid_init L)" (by congr))
				(p #"a = pair tid_init (yc_loc (value W i)) → yc_right a = yc_loc (value W i)" (anrd (yg_tag_parts ym_no_set yc_loc_set)))
				(l #"yg_base G t M W N → a ∈ ex_init G → ex_loc G a = yc_right a" yg_base_init_loc)
				(e #"ex_loc G a = yc_right a → yc_right a = yc_loc (value W i) → ex_loc G a = yc_loc (value W i)" Teqtr)
				(d #"ex_loc G a = yc_loc (value W i) → yc_loc (value W i) = L → ex_loc G a = L" Teqtr)
				(h #"yg_base G t M W N ∧ (word_below N i ∧ yc_read W i L) → a ∈ ex_init G ∧ a = pair tid_init L → a ∈ ex_init G ∧ ex_loc G a = L" (by taut r c p l e d))
				(exp (Lmpd (imp x) (!! eximd a h)))))
		(theorem F yg_base_rf_clear ((G M W N class) (t b set) (bound a set))
			#"yg_base G t M W N ∧ b ∈ ex_R G → yc_clear W (yc_right b) (ex_loc G b) → ∃ a related (ex_rf G) a b"
			(proof
				(p #"yg_base G t M W N → b ∈ ex_R G → ∃ i (word_below N i ∧ yc_right b = i ∧ yc_read W i (ex_loc G b))" (!! yg_base_read_index i))
				(x #"yg_base G t M W N → word_below N i ∧ yc_read W i (ex_loc G b) → ∃ a (a ∈ ex_init G ∧ ex_loc G a = ex_loc G b)" (!! yg_base_read_init a))
				(k #"yg_base G t M W N → word_below N i ∧ yc_right b = i ∧ yc_read W i (ex_loc G b) → ∃ a (a ∈ ex_init G ∧ ex_loc G a = ex_loc G b)" (by taut x))
				(g #"yg_base G t M W N → ∃ i (word_below N i ∧ yc_right b = i ∧ yc_read W i (ex_loc G b)) → ∃ a (a ∈ ex_init G ∧ ex_loc G a = ex_loc G b)" (!! opsElim i k))
				(o #"yg_base G t M W N → b ∈ ex_R G → b ∈ ex_thread G t" yg_base_R_own)
				(r #"yg_base G t M W N → (b ∈ ex_thread G t ∧ b ∈ ex_R G) ∧ ((a ∈ ex_init G ∧ ex_loc G a = ex_loc G b ∧ yc_clear W (yc_right b) (ex_loc G b)) ∨ (a ∈ ex_thread G t ∧ yc_latest W (yc_right b) (ex_loc G b) (yc_right a))) → related (ex_rf G) a b" (bi2d yg_base_rf))
				(h #"yg_base G t M W N ∧ b ∈ ex_R G ∧ yc_clear W (yc_right b) (ex_loc G b) → a ∈ ex_init G ∧ ex_loc G a = ex_loc G b → related (ex_rf G) a b" (by taut o r))
				(m #"yg_base G t M W N ∧ b ∈ ex_R G ∧ yc_clear W (yc_right b) (ex_loc G b) → ∃ a (a ∈ ex_init G ∧ ex_loc G a = ex_loc G b) → ∃ a related (ex_rf G) a b" (!! eximd a h))
				(by taut p g m)))
		(theorem F yg_base_read_bound ((G M W N class) (t b set))
			#"yg_base G t M W N → b ∈ ex_R G → paLT (yc_right b) N"
			(proof
				(p #"yg_base G t M W N → b ∈ ex_R G → ∃ i (word_below N i ∧ yc_right b = i ∧ yc_read W i (ex_loc G b))" (!! yg_base_read_index i))
				(c #"yc_right b = i → (paLT (yc_right b) N ↔ paLT i N)" (by congr))
				(h #"word_below N i ∧ yc_right b = i ∧ yc_read W i (ex_loc G b) → paLT (yc_right b) N" (by taut c (word_below N i)))
				(syl6 (!! eex i h) p)))
		(theorem F yg_base_rf_latest ((G M W N class) (t b j set) (bound a set))
			#"yg_base G t M W N ∧ b ∈ ex_R G → yc_latest W (yc_right b) (ex_loc G b) j → ∃ a related (ex_rf G) a b"
			(proof
				(n #"yg_base G t M W N → b ∈ ex_R G → paLT (yc_right b) N" yg_base_read_bound)
				(d #"yc_latest W (yc_right b) (ex_loc G b) j → pNat j ∧ paLT j (yc_right b)" (anld yc_latest_data))
				(l #"pNat j → paLT j (yc_right b) → paLT (yc_right b) N → paLT j N" ordTrans)
				(w #"pNat j ∧ paLT j N → word_below N j" (iand (Lsyl lit_fin anl) anr))
				(x #"yg_base G t M W N → word_below N j → ∃ a (a ∈ ex_thread G t ∧ a = pair t j)" (!! yg_base_own_exists a))
				(o #"yg_base G t M W N → b ∈ ex_R G → b ∈ ex_thread G t" yg_base_R_own)
				(p #"a = pair t j → yc_right a = j" (anrd (yg_tag_parts set_is_set set_is_set)))
				(c #"yc_right a = j → (yc_latest W (yc_right b) (ex_loc G b) (yc_right a) ↔ yc_latest W (yc_right b) (ex_loc G b) j)" (by congr))
				(r #"yg_base G t M W N → (b ∈ ex_thread G t ∧ b ∈ ex_R G) ∧ ((a ∈ ex_init G ∧ ex_loc G a = ex_loc G b ∧ yc_clear W (yc_right b) (ex_loc G b)) ∨ (a ∈ ex_thread G t ∧ yc_latest W (yc_right b) (ex_loc G b) (yc_right a))) → related (ex_rf G) a b" (bi2d yg_base_rf))
				(h #"yg_base G t M W N ∧ b ∈ ex_R G ∧ yc_latest W (yc_right b) (ex_loc G b) j → a ∈ ex_thread G t ∧ a = pair t j → related (ex_rf G) a b" (by taut o p c r))
				(m #"yg_base G t M W N ∧ b ∈ ex_R G ∧ yc_latest W (yc_right b) (ex_loc G b) j → ∃ a (a ∈ ex_thread G t ∧ a = pair t j) → ∃ a related (ex_rf G) a b" (!! eximd a h))
				(by taut n d l w x m)))
		(theorem F yg_base_R_rf ((G M W N class) (t b set) (bound a set))
			#"yg_base G t M W N → b ∈ ex_R G → ∃ a related (ex_rf G) a b"
			(proof
				(h #"yg_base G t M W N ∧ b ∈ ex_R G → yc_last M W (yc_right b) (ex_loc G b) (ex_val G b) → ∃ a related (ex_rf G) a b" (!! yc_last_elim j (syl5 anl (!! yg_base_rf_clear a)) (syl5 anl (!! yg_base_rf_latest a))))
				(exp (Lmpd (imp yg_base_read_last) h))))
		(theorem F yg_base_complete ((G M W N class) (t set)) #"yg_base G t M W N → ex_complete G"
			'(!! iald b (!! yg_base_R_rf a)))
	))
