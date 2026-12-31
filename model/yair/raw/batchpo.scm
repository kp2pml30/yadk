(define-library (model yair raw batchpo)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw batchinfo) F) model/yair/raw/batchinfo:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/batchpo"))
		(import-unit F model/yair/raw/batchinfo:F)
		# The non-init events have distinct natural indices
		(theorem F yg_base_own_event ((G class) (t set) (M W N class) (a set))
			#"yg_base G t M W N → (a ∈ ex_thread G t ↔ a ∈ ex_E G ∧ ¬ a ∈ ex_init G)"
			(proof
				(i #"yg_base G t M W N → (a ∈ ex_init G ↔ a ∈ ex_E G ∧ yc_left a = tid_init)" yg_base_in_init)
				(o #"yg_base G t M W N → (a ∈ ex_thread G t ↔ a ∈ ex_E G ∧ ¬ yc_left a = tid_init)" yg_base_in_own)
				(by taut i o)))
		(theorem F yg_base_order_key ((G class) (t set) (M W N class) (a set))
			#"yg_base G t M W N → a ∈ ex_thread G t → pNat (yc_right a) ∧ a = pair t (yc_right a)"
			(proof
				(o #"yg_base G t M W N → a ∈ ex_thread G t → ∃ i (word_below N i ∧ yc_right a = i ∧ a = pair t i)" (!! yg_base_own_index i))
				(n #"word_below N i → pNat i" (word_belowNat Lid))
				(c #"yc_right a = i → (pNat (yc_right a) ∧ a = pair t (yc_right a) ↔ pNat i ∧ a = pair t i)" (by congr))
				(k #"word_below N i ∧ yc_right a = i ∧ a = pair t i → pNat (yc_right a) ∧ a = pair t (yc_right a)" (by taut n c))
				(exp (Lsyl (!! eex i k) (imp o)))))
		(theorem F yg_base_po_edge ((G class) (t set) (M W N class) (a b set))
			#"yg_base G t M W N → (related (ex_po G) a b ↔ related (yg_edge_po (ex_E G)) a b)"
			(proof
				(c #"ex_po G = yg_edge_po (ex_E G) → (related (ex_po G) a b ↔ related (yg_edge_po (ex_E G)) a b)" (by congr))
				(Lsyl c (Lsyl yg_batch_po yg_base_batch))))
		(theorem F yg_base_po ((G class) (t set) (M W N class) (a b set))
			#"yg_base G t M W N → (related (ex_po G) a b ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ¬ b ∈ ex_init G ∧ (a ∈ ex_init G ∨ paLT (yc_right a) (yc_right b)))"
			(proof
				(p #"yg_base G t M W N → (related (ex_po G) a b ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ (¬ yc_left b = tid_init ∧ (yc_left a = tid_init ∨ paLT (yc_right a) (yc_right b))))" (bitrd yg_base_po_edge (La1i yg_edge_po_at)))
				(i #"yg_base G t M W N → (a ∈ ex_init G ↔ a ∈ ex_E G ∧ yc_left a = tid_init)" yg_base_in_init)
				(j #"yg_base G t M W N → (b ∈ ex_init G ↔ b ∈ ex_E G ∧ yc_left b = tid_init)" yg_base_in_init)
				(by taut p i j)))
		(theorem F yg_base_po_not_init ((G class) (t set) (M W N class) (a b set))
			#"yg_base G t M W N → related (ex_po G) a b → ¬ b ∈ ex_init G"
			'(exp (anrd (anld (imp (bi1d yg_base_po))))))
		(theorem F yg_base_po_target ((G class) (t set) (M W N class) (a b set))
			#"yg_base G t M W N → related (ex_po G) a b → b ∈ ex_thread G t"
			(proof
				(p #"yg_base G t M W N → (related (ex_po G) a b ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ¬ b ∈ ex_init G ∧ (a ∈ ex_init G ∨ paLT (yc_right a) (yc_right b)))" yg_base_po)
				(o #"yg_base G t M W N → (b ∈ ex_thread G t ↔ b ∈ ex_E G ∧ ¬ b ∈ ex_init G)" yg_base_own_event)
				(by taut p o)))
		(theorem F yg_base_po_init ((G class) (t set) (M W N class) (a b set))
			#"yg_base G t M W N → a ∈ ex_init G ∧ b ∈ ex_E G ∧ ¬ b ∈ ex_init G → related (ex_po G) a b"
			(proof
				(p #"yg_base G t M W N → (related (ex_po G) a b ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ¬ b ∈ ex_init G ∧ (a ∈ ex_init G ∨ paLT (yc_right a) (yc_right b)))" yg_base_po)
				(i #"a ∈ ex_init G ↔ a ∈ ex_E G ∧ ex_tid G a = tid_init" in_ex_init)
				(by taut p i)))
		(theorem F yg_base_po_own ((G class) (t set) (M W N class) (a b set))
			#"yg_base G t M W N → a ∈ ex_thread G t ∧ b ∈ ex_thread G t → (paLT (yc_right a) (yc_right b) ↔ related (ex_po G) a b)"
			(proof
				(p #"yg_base G t M W N → (related (ex_po G) a b ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ¬ b ∈ ex_init G ∧ (a ∈ ex_init G ∨ paLT (yc_right a) (yc_right b)))" yg_base_po)
				(o #"yg_base G t M W N → (a ∈ ex_thread G t ↔ a ∈ ex_E G ∧ ¬ a ∈ ex_init G)" yg_base_own_event)
				(r #"yg_base G t M W N → (b ∈ ex_thread G t ↔ b ∈ ex_E G ∧ ¬ b ∈ ex_init G)" yg_base_own_event)
				(by taut p o r)))
		(theorem F yg_base_po_at ((G class) (t set) (M W N class) (a b i j set))
			#"yg_base G t M W N → (word_below N i ∧ a = pair t i) ∧ (word_below N j ∧ b = pair t j) → (paLT i j ↔ related (ex_po G) a b)"
			(proof
				(p #"yg_base G t M W N → a ∈ ex_thread G t ∧ b ∈ ex_thread G t → (paLT (yc_right a) (yc_right b) ↔ related (ex_po G) a b)" yg_base_po_own)
				(o #"yg_base G t M W N → word_below N i ∧ a = pair t i → a ∈ ex_thread G t" yg_base_own_at)
				(r #"yg_base G t M W N → word_below N j ∧ b = pair t j → b ∈ ex_thread G t" yg_base_own_at)
				(e #"a = pair t i → yc_right a = i" (mEqTrd congr_yc_right (La1i (anri yc_pair_parts))))
				(f #"b = pair t j → yc_right b = j" (mEqTrd congr_yc_right (La1i (anri yc_pair_parts))))
				(c #"yc_right a = i ∧ yc_right b = j → (paLT (yc_right a) (yc_right b) ↔ paLT i j)" (by congr))
				(by taut p o r e f c)))
		(theorem F yg_base_po_number ((G class) (t set) (M W N class) (a b i j set))
			#"yg_base G t M W N → bytes_at (yg_number t N) i a ∧ bytes_at (yg_number t N) j b → (paLT i j ↔ related (ex_po G) a b)"
			(proof
				(p #"yg_base G t M W N → (word_below N i ∧ a = pair t i) ∧ (word_below N j ∧ b = pair t j) → (paLT i j ↔ related (ex_po G) a b)" yg_base_po_at)
				(o #"bytes_at (yg_number t N) i a ↔ word_below N i ∧ a = pair t i" yg_number_at)
				(r #"bytes_at (yg_number t N) j b ↔ word_below N j ∧ b = pair t j" yg_number_at)
				(by taut p o r)))
		# Only comparisons between own events need arithmetic
		(theorem F yg_base_po_irreflexive ((G class) (t set) (M W N class)) #"yg_base G t M W N → irreflexive (ex_po G)"
			(proof
				(o #"yg_base G t M W N → related (ex_po G) a a → a ∈ ex_thread G t" yg_base_po_target)
				(p #"yg_base G t M W N → a ∈ ex_thread G t ∧ a ∈ ex_thread G t → (paLT (yc_right a) (yc_right a) ↔ related (ex_po G) a a)" yg_base_po_own)
				(n #"yg_base G t M W N → a ∈ ex_thread G t → pNat (yc_right a) ∧ a = pair t (yc_right a)" yg_base_order_key)
				(l #"pNat (yc_right a) → ¬ paLT (yc_right a) (yc_right a)" ordIrrefl)
				(h #"yg_base G t M W N → ¬ related (ex_po G) a a" (by taut o p n l))
				(!! iald a h)))
		(theorem F yg_base_po_transitive ((G class) (t set) (M W N class)) #"yg_base G t M W N → transitive (ex_po G)"
			(proof
				(p #"yg_base G t M W N → (related (ex_po G) a b ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ¬ b ∈ ex_init G ∧ (a ∈ ex_init G ∨ paLT (yc_right a) (yc_right b)))" yg_base_po)
				(q #"yg_base G t M W N → (related (ex_po G) b c ↔ (b ∈ ex_E G ∧ c ∈ ex_E G) ∧ ¬ c ∈ ex_init G ∧ (b ∈ ex_init G ∨ paLT (yc_right b) (yc_right c)))" yg_base_po)
				(r #"yg_base G t M W N → (related (ex_po G) a c ↔ (a ∈ ex_E G ∧ c ∈ ex_E G) ∧ ¬ c ∈ ex_init G ∧ (a ∈ ex_init G ∨ paLT (yc_right a) (yc_right c)))" yg_base_po)
				(o #"yg_base G t M W N → (a ∈ ex_thread G t ↔ a ∈ ex_E G ∧ ¬ a ∈ ex_init G)" yg_base_own_event)
				(n #"yg_base G t M W N → a ∈ ex_thread G t → pNat (yc_right a) ∧ a = pair t (yc_right a)" yg_base_order_key)
				(l #"pNat (yc_right a) → paLT (yc_right a) (yc_right b) → paLT (yc_right b) (yc_right c) → paLT (yc_right a) (yc_right c)" ordTrans)
				(h #"yg_base G t M W N → related (ex_po G) a b ∧ related (ex_po G) b c → related (ex_po G) a c" (by taut p q r o n l))
				(!! iald a (!! iald b (!! iald c h)))))
		(theorem F yg_base_po_ordered ((G class) (t set) (M W N class) (a b set))
			#"yg_base G t M W N → a ∈ ex_thread G t ∧ b ∈ ex_thread G t ∧ ¬ a = b → related (ex_po G) a b ∨ related (ex_po G) b a"
			(proof
				(n #"yg_base G t M W N → a ∈ ex_thread G t → pNat (yc_right a) ∧ a = pair t (yc_right a)" yg_base_order_key)
				(m #"yg_base G t M W N → b ∈ ex_thread G t → pNat (yc_right b) ∧ b = pair t (yc_right b)" yg_base_order_key)
				(l #"pNat (yc_right a) ∧ pNat (yc_right b) → ¬ paLT (yc_right b) (yc_right a) → yc_right a = yc_right b ∨ paLT (yc_right a) (yc_right b)" yq_cut_split)
				(e #"yc_right a = yc_right b → (a = pair t (yc_right a) ↔ a = pair t (yc_right b))" (by congr))
				(f #"a = pair t (yc_right b) → b = pair t (yc_right b) → a = b" Teqtr4)
				(p #"yg_base G t M W N → a ∈ ex_thread G t ∧ b ∈ ex_thread G t → (paLT (yc_right a) (yc_right b) ↔ related (ex_po G) a b)" yg_base_po_own)
				(q #"yg_base G t M W N → b ∈ ex_thread G t ∧ a ∈ ex_thread G t → (paLT (yc_right b) (yc_right a) ↔ related (ex_po G) b a)" yg_base_po_own)
				(by taut n m l e f p q)))
		(theorem F yg_base_thread_own ((G class) (t set) (M W N class) (u a set))
			#"yg_base G t M W N → ¬ u = tid_init → a ∈ ex_thread G u → a ∈ ex_thread G t"
			(proof
				(a1 #"a ∈ ex_thread G u ↔ a ∈ ex_E G ∧ ex_tid G a = u" in_ex_thread)
				(a2 #"a ∈ ex_init G ↔ a ∈ ex_E G ∧ ex_tid G a = tid_init" in_ex_init)
				(a3 #"ex_tid G a = u → ex_tid G a = tid_init → u = tid_init" Teqtr3)
				(a4 #"yg_base G t M W N → (a ∈ ex_thread G t ↔ a ∈ ex_E G ∧ ¬ a ∈ ex_init G)" yg_base_own_event)
				(by taut a1 a2 a3 a4)))
		(theorem F yg_base_po_total ((G class) (t set) (M W N class) (u set))
			#"yg_base G t M W N → ¬ u = tid_init → total_on (ex_thread G u) (ex_po G)"
			(proof
				(k #"yg_base G t M W N ∧ ¬ u = tid_init → a ∈ ex_thread G u → a ∈ ex_thread G t" (imp yg_base_thread_own))
				(j #"yg_base G t M W N ∧ ¬ u = tid_init → b ∈ ex_thread G u → b ∈ ex_thread G t" (imp yg_base_thread_own))
				(o #"yg_base G t M W N → a ∈ ex_thread G t ∧ b ∈ ex_thread G t ∧ ¬ a = b → related (ex_po G) a b ∨ related (ex_po G) b a" yg_base_po_ordered)
				(h #"yg_base G t M W N ∧ ¬ u = tid_init → a ∈ ex_thread G u ∧ b ∈ ex_thread G u ∧ ¬ a = b → related (ex_po G) a b ∨ related (ex_po G) b a" (by taut k j o))
				(exp (!! iald a (!! iald b h)))))
		(theorem F yg_base_po_tid ((G class) (t set) (M W N class) (a b set))
			#"yg_base G t M W N → related (ex_po G) a b → (a ∈ ex_init G ∧ ¬ b ∈ ex_init G) ∨ ex_tid G a = ex_tid G b"
			(proof
				(p #"yg_base G t M W N → (related (ex_po G) a b ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ¬ b ∈ ex_init G ∧ (a ∈ ex_init G ∨ paLT (yc_right a) (yc_right b)))" yg_base_po)
				(o #"yg_base G t M W N → (a ∈ ex_thread G t ↔ a ∈ ex_E G ∧ ¬ a ∈ ex_init G)" yg_base_own_event)
				(r #"yg_base G t M W N → related (ex_po G) a b → b ∈ ex_thread G t" yg_base_po_target)
				(i #"a ∈ ex_thread G t ↔ a ∈ ex_E G ∧ ex_tid G a = t" in_ex_thread)
				(j #"b ∈ ex_thread G t ↔ b ∈ ex_E G ∧ ex_tid G b = t" in_ex_thread)
				(e #"ex_tid G a = t → ex_tid G b = t → ex_tid G a = ex_tid G b" Teqtr4)
				(by taut p o r i j e)))
		(theorem F yg_base_wf_po ((G class) (t set) (M W N class)) #"yg_base G t M W N → wf_po G"
			(proof
				(o #"yg_base G t M W N → strict_order (ex_E G) (ex_po G)" (iand (iand (Lsyl yg_batch_po_on yg_base_batch) yg_base_po_irreflexive) yg_base_po_transitive))
				(u #"yg_base G t M W N → ∀ s (¬ s = tid_init → total_on (ex_thread G s) (ex_po G))" (!! iald s yg_base_po_total))
				(i #"yg_base G t M W N → ∀ x ∀ y (x ∈ ex_init G ∧ y ∈ ex_E G ∧ ¬ y ∈ ex_init G → related (ex_po G) x y)" (!! iald x (!! iald y yg_base_po_init)))
				(d #"yg_base G t M W N → ∀ x ∀ y (related (ex_po G) x y → (x ∈ ex_init G ∧ ¬ y ∈ ex_init G) ∨ ex_tid G x = ex_tid G y)" (!! iald x (!! iald y yg_base_po_tid)))
				(iand (iand (iand o u) i) d)))))
