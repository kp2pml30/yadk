(define-library (model yair raw batchrmw)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw batchmo) F) model/yair/raw/batchmo:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/batchrmw"))
		(import-unit F model/yair/raw/batchmo:F)
		(theorem F yg_base_Rex ((G M W N class) (t a set))
			#"yg_base G t M W N → (a ∈ ex_Rex G ↔ a ∈ ex_E G ∧ yc_rex (yg_action M W a))"
			(proof
				(m #"a ∈ ex_Rex G ↔ a ∈ ex_R G ∧ ex_excl G a = excl_yes" in_ex_Rex)
				(r #"yg_base G t M W N → (a ∈ ex_R G ↔ a ∈ ex_E G ∧ yc_kind (yg_action M W a) = kind_read)" yg_base_R)
				(e #"yg_base G t M W N → a ∈ ex_E G → (ex_excl G a = excl_yes ↔ yc_excl (yg_action M W a) = excl_yes)" (Lsyl (syl6 Teqeq1 yg_batch_excl) yg_base_batch))
				(by taut m r e (yc_rex (yg_action M W a)))))
		(theorem F yg_base_Wex ((G M W N class) (t a set))
			#"yg_base G t M W N → (a ∈ ex_Wex G ↔ a ∈ ex_E G ∧ yc_wex (yg_action M W a))"
			(proof
				(m #"a ∈ ex_Wex G ↔ a ∈ ex_W G ∧ ex_excl G a = excl_yes" in_ex_Wex)
				(w #"yg_base G t M W N → (a ∈ ex_W G ↔ a ∈ ex_E G ∧ yc_kind (yg_action M W a) = kind_write)" yg_base_W)
				(e #"yg_base G t M W N → a ∈ ex_E G → (ex_excl G a = excl_yes ↔ yc_excl (yg_action M W a) = excl_yes)" (Lsyl (syl6 Teqeq1 yg_batch_excl) yg_base_batch))
				(by taut m w e (yc_wex (yg_action M W a)))))
		(theorem F yg_base_Wex_own ((G M W N class) (t a set))
			#"yg_base G t M W N → a ∈ ex_Wex G → a ∈ ex_thread G t"
			(proof
				(o #"yg_base G t M W N → (a ∈ ex_thread G t ↔ a ∈ ex_E G ∧ ¬ a ∈ ex_init G)" yg_base_own_event)
				(w #"yg_base G t M W N → a ∈ ex_Wex G → a ∈ ex_E G ∧ yc_wex (yg_action M W a)" (bi1d yg_base_Wex))
				(i #"yg_base G t M W N → a ∈ ex_init G → yc_excl (yg_action M W a) = excl_no" (syl6 (Lsyl anl anlr) yg_base_init_action))
				(e #"yc_excl (yg_action M W a) = excl_no → yc_excl (yg_action M W a) = excl_yes → excl_no = excl_yes" Teqtr3)
				(d #"¬ excl_no = excl_yes" excl_differ)
				(by taut o w i e d (yc_wex (yg_action M W a)))))
		(theorem F yg_base_rmw_edge ((G M W N class) (t a b set))
			#"yg_base G t M W N → (related (ex_rmw G) a b ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ (related (immediate (ex_po G)) a b ∧ (yc_rex (yg_action M W a) ∧ yc_wex (yg_action M W b)) ∧ yc_loc (yg_action M W a) = yc_loc (yg_action M W b)))"
			(proof
				(r #"yg_base G t M W N → ex_rmw G = yg_edge_rmw (ex_E G) M W" (Lsyl yg_batch_rmw yg_base_batch))
				(p #"yg_base G t M W N → ex_po G = yg_edge_po (ex_E G)" (Lsyl yg_batch_po yg_base_batch))
				(c #"ex_rmw G = yg_edge_rmw (ex_E G) M W → (related (ex_rmw G) a b ↔ related (yg_edge_rmw (ex_E G) M W) a b)" (by congr))
				(d #"ex_po G = yg_edge_po (ex_E G) → (related (immediate (ex_po G)) a b ↔ related (immediate (yg_edge_po (ex_E G))) a b)" (by congr))
				(m #"related (yg_edge_rmw (ex_E G) M W) a b ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ (related (immediate (yg_edge_po (ex_E G))) a b ∧ (yc_rex (yg_action M W a) ∧ yc_wex (yg_action M W b)) ∧ yc_loc (yg_action M W a) = yc_loc (yg_action M W b))" yg_edge_rmw_at)
				(by taut r p c d m)))
		(theorem F yg_base_rmw ((G M W N class) (t a b set))
			#"yg_base G t M W N → (related (ex_rmw G) a b ↔ (a ∈ ex_Rex G ∧ b ∈ ex_Wex G) ∧ (related (immediate (ex_po G)) a b ∧ ex_loc G a = ex_loc G b))"
			(proof
				(r #"yg_base G t M W N → (a ∈ ex_Rex G ↔ a ∈ ex_E G ∧ yc_rex (yg_action M W a))" yg_base_Rex)
				(w #"yg_base G t M W N → (b ∈ ex_Wex G ↔ b ∈ ex_E G ∧ yc_wex (yg_action M W b))" yg_base_Wex)
				(l #"yg_base G t M W N → a ∈ ex_E G ∧ b ∈ ex_E G → (ex_loc G a = ex_loc G b ↔ yc_loc (yg_action M W a) = yc_loc (yg_action M W b))" yg_base_same_loc)
				(m #"yg_base G t M W N → (related (ex_rmw G) a b ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ (related (immediate (ex_po G)) a b ∧ (yc_rex (yg_action M W a) ∧ yc_wex (yg_action M W b)) ∧ yc_loc (yg_action M W a) = yc_loc (yg_action M W b)))" yg_base_rmw_edge)
				(by taut r w l m)))
		# Any event strictly between these two would have an index strictly between i and its successor
		(theorem F yg_base_immediate ((G M W N class) (t i j a b set))
			#"yg_base G t M W N → (word_below N i ∧ a = pair t i) ∧ (word_below N j ∧ b = pair t j) ∧ ms i = j → related (immediate (ex_po G)) a b"
			(proof
				(p #"yg_base G t M W N → (word_below N i ∧ a = pair t i) ∧ (word_below N j ∧ b = pair t j) → (paLT i j ↔ related (ex_po G) a b)" yg_base_po_at)
				(n #"word_below N i → pNat i" (word_belowNat Lid))
				(s #"pNat i → paLT i (ms i)" ordLtSuccSelf)
				(c #"ms i = j → (paLT i (ms i) ↔ paLT i j)" (by congr))
				(f #"yg_base G t M W N → (word_below N i ∧ a = pair t i) ∧ (word_below N j ∧ b = pair t j) ∧ ms i = j → related (ex_po G) a b" (by taut p n s c))
				(x #"yg_base G t M W N → (word_below N i ∧ a = pair t i) ∧ (word_below N k ∧ z = pair t k) → (paLT i k ↔ related (ex_po G) a z)" yg_base_po_at)
				(y #"yg_base G t M W N → (word_below N k ∧ z = pair t k) ∧ (word_below N j ∧ b = pair t j) → (paLT k j ↔ related (ex_po G) z b)" yg_base_po_at)
				(l #"word_below N k → pNat k" (word_belowNat Lid))
				(d #"ms i = j → (paLT k (ms i) ↔ paLT k j)" (by congr))
				(q #"pNat i ∧ pNat k → (¬ paLT k (ms i) ↔ paLT i k)" yq_cut_after)
				(h #"word_below N k ∧ yc_right z = k ∧ z = pair t k → related (ex_po G) a z ∧ related (ex_po G) z b → ¬ (yg_base G t M W N ∧ (word_below N i ∧ a = pair t i) ∧ (word_below N j ∧ b = pair t j) ∧ ms i = j)" (by taut x y n l d q))
				(g #"∃ k (word_below N k ∧ yc_right z = k ∧ z = pair t k) → related (ex_po G) a z ∧ related (ex_po G) z b → ¬ (yg_base G t M W N ∧ (word_below N i ∧ a = pair t i) ∧ (word_below N j ∧ b = pair t j) ∧ ms i = j)" (!! eex k h))
				(o #"yg_base G t M W N → related (ex_po G) a z → z ∈ ex_thread G t" yg_base_po_target)
				(tz #"yg_base G t M W N → z ∈ ex_thread G t → ∃ k (word_below N k ∧ yc_right z = k ∧ z = pair t k)" (!! yg_base_own_index k))
				(v #"related (ex_po G) a z ∧ related (ex_po G) z b → ¬ (yg_base G t M W N ∧ (word_below N i ∧ a = pair t i) ∧ (word_below N j ∧ b = pair t j) ∧ ms i = j)" (by taut g o tz))
				(e #"∃ z (related (ex_po G) a z ∧ related (ex_po G) z b) → ¬ (yg_base G t M W N ∧ (word_below N i ∧ a = pair t i) ∧ (word_below N j ∧ b = pair t j) ∧ ms i = j)" (!! eex z v))
				(m #"related (immediate (ex_po G)) a b ↔ related (ex_po G) a b ∧ ¬ ∃ z (related (ex_po G) a z ∧ related (ex_po G) z b)" (!! related_immediate z))
				(by taut f e m)))
		(theorem F yg_base_rmw_at ((G M W N class) (t i j a b set))
			#"yg_base G t M W N → (word_below N i ∧ a = pair t i) ∧ (word_below N j ∧ b = pair t j) ∧ ms i = j → (yc_rex (value W i) ∧ yc_wex (value W j)) ∧ yc_loc (value W i) = yc_loc (value W j) → related (ex_rmw G) a b"
			(proof
				(xa #"yg_base G t M W N → a = pair t i → yg_action M W a = value W i" yg_base_own_value)
				(xb #"yg_base G t M W N → b = pair t j → yg_action M W b = value W j" yg_base_own_value)
				(c #"yg_action M W a = value W i ∧ yg_action M W b = value W j → ((yc_rex (yg_action M W a) ∧ yc_wex (yg_action M W b)) ∧ yc_loc (yg_action M W a) = yc_loc (yg_action M W b) ↔ (yc_rex (value W i) ∧ yc_wex (value W j)) ∧ yc_loc (value W i) = yc_loc (value W j))" (by congr))
				(v #"yg_base G t M W N → word_below N i ∧ a = pair t i → a ∈ ex_E G" (syl6 (Lsyl anl (bi1i in_ex_thread)) yg_base_own_at))
				(w #"yg_base G t M W N → word_below N j ∧ b = pair t j → b ∈ ex_E G" (syl6 (Lsyl anl (bi1i in_ex_thread)) yg_base_own_at))
				(p #"yg_base G t M W N → (word_below N i ∧ a = pair t i) ∧ (word_below N j ∧ b = pair t j) ∧ ms i = j → related (immediate (ex_po G)) a b" yg_base_immediate)
				(m #"yg_base G t M W N → (related (ex_rmw G) a b ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ (related (immediate (ex_po G)) a b ∧ (yc_rex (yg_action M W a) ∧ yc_wex (yg_action M W b)) ∧ yc_loc (yg_action M W a) = yc_loc (yg_action M W b)))" yg_base_rmw_edge)
				(by taut xa xb c v w p m)))
		# The shape of the action list supplies the read just before each exclusive write
		(theorem F yg_base_wex_at ((G M W N class) (t j b set) (bound a set))
			#"yg_base G t M W N → (word_below N j ∧ b = pair t j) ∧ yc_wex (value W j) → ∃ a related (ex_rmw G) a b"
			(proof
				(p #"yg_base G t M W N → word_below N j → pNat i ∧ ms i = j → word_below N i" (Lsyl yc_pred_bound yg_base_nat))
				(r #"yg_base G t M W N → (word_below N i ∧ x = pair t i) ∧ (word_below N j ∧ b = pair t j) ∧ ms i = j → (yc_rex (value W i) ∧ yc_wex (value W j)) ∧ yc_loc (value W i) = yc_loc (value W j) → related (ex_rmw G) x b" yg_base_rmw_at)
				(h #"yg_base G t M W N ∧ ((word_below N j ∧ b = pair t j) ∧ yc_wex (value W j)) ∧ (pNat i ∧ ms i = j ∧ (yc_rex (value W i) ∧ yc_loc (value W i) = yc_loc (value W j))) ∧ x = pair t i → related (ex_rmw G) x b" (by taut p r))
				(k #"yg_base G t M W N ∧ ((word_below N j ∧ b = pair t j) ∧ yc_wex (value W j)) ∧ (pNat i ∧ ms i = j ∧ (yc_rex (value W i) ∧ yc_loc (value W i) = yc_loc (value W j))) ∧ x = pair t i → ∃ a related (ex_rmw G) a b" (by exi h x))
				(g #"yg_base G t M W N ∧ ((word_below N j ∧ b = pair t j) ∧ yc_wex (value W j)) → ∃ i (pNat i ∧ ms i = j ∧ (yc_rex (value W i) ∧ yc_loc (value W i) = yc_loc (value W j))) → ∃ a related (ex_rmw G) a b" (!! opsElim i (exp (!! opsUse x (La1i ym_pair_set) k))))
				(s #"yg_base G t M W N → word_below N j → yc_adj W j (value W j)" (Lsyl yc_shape_adj yg_base_shape))
				(e #"yc_adj W j (value W j) → yc_wex (value W j) → ∃ i (pNat i ∧ ms i = j ∧ (yc_rex (value W i) ∧ yc_loc (value W i) = yc_loc (value W j)))" (!! yc_adj_use i))
				(by taut g s e)))
		(theorem F yg_base_Wex_rmw ((G M W N class) (t b set) (bound a set))
			#"yg_base G t M W N → b ∈ ex_Wex G → ∃ a related (ex_rmw G) a b"
			(proof
				(o #"yg_base G t M W N → b ∈ ex_Wex G → b ∈ ex_thread G t" yg_base_Wex_own)
				(i #"yg_base G t M W N → b ∈ ex_thread G t → ∃ j (word_below N j ∧ yc_right b = j ∧ b = pair t j)" (!! yg_base_own_index j))
				(w #"yg_base G t M W N → b ∈ ex_Wex G → yc_wex (yg_action M W b)" (syl6 anr (bi1d yg_base_Wex)))
				(c #"yg_base G t M W N → b = pair t j → (yc_wex (yg_action M W b) ↔ yc_wex (value W j))" (syl6 congr_yc_wex yg_base_own_value))
				(p #"yg_base G t M W N → (word_below N j ∧ b = pair t j) ∧ yc_wex (value W j) → ∃ a related (ex_rmw G) a b" (!! yg_base_wex_at a))
				(h #"yg_base G t M W N ∧ b ∈ ex_Wex G → word_below N j ∧ yc_right b = j ∧ b = pair t j → ∃ a related (ex_rmw G) a b" (by taut w c p))
				(g #"yg_base G t M W N ∧ b ∈ ex_Wex G → ∃ j (word_below N j ∧ yc_right b = j ∧ b = pair t j) → ∃ a related (ex_rmw G) a b" (!! opsElim j h))
				(by taut o i g)))
		(theorem F yg_base_wf_rmw ((G M W N class) (t set)) #"yg_base G t M W N → wf_rmw G"
			(proof
				(r #"yg_base G t M W N → relation_on (ex_E G) (ex_rmw G)" (Lsyl yg_batch_rmw_on yg_base_batch))
				(p #"yg_base G t M W N → related (ex_rmw G) a b → (a ∈ ex_Rex G ∧ b ∈ ex_Wex G) ∧ (related (immediate (ex_po G)) a b ∧ ex_loc G a = ex_loc G b)" (bi1d yg_base_rmw))
				(iand (iand (iand r (!! iald a (!! iald b p))) (!! iald b (!! yg_base_Wex_rmw a))) (!! iald a yg_base_excl_at))))
	))
