(define-library (model yair raw batchmo)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw batchpo) F) model/yair/raw/batchpo:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/batchmo"))
		(import-unit F model/yair/raw/batchpo:F)
		(theorem F yg_base_same_loc ((G class) (t set) (M W N class) (a b set))
			#"yg_base G t M W N → a ∈ ex_E G ∧ b ∈ ex_E G → (ex_loc G a = ex_loc G b ↔ yc_loc (yg_action M W a) = yc_loc (yg_action M W b))"
			(proof
				(l #"yg_base G t M W N → a ∈ ex_E G → ex_loc G a = yc_loc (yg_action M W a)" yg_base_loc)
				(r #"yg_base G t M W N → b ∈ ex_E G → ex_loc G b = yc_loc (yg_action M W b)" yg_base_loc)
				(c #"ex_loc G a = yc_loc (yg_action M W a) ∧ ex_loc G b = yc_loc (yg_action M W b) → (ex_loc G a = ex_loc G b ↔ yc_loc (yg_action M W a) = yc_loc (yg_action M W b))" (by congr))
				(by taut l r c)))
		# Modification order keeps just the writes to one location
		(theorem F yg_base_mo ((G class) (t set) (M W N class) (a b set))
			#"yg_base G t M W N → (related (ex_mo G) a b ↔ related (ex_po G) a b ∧ (a ∈ ex_W G ∧ b ∈ ex_W G) ∧ ex_loc G a = ex_loc G b)"
			(proof
				(c #"ex_mo G = yg_edge_mo (ex_E G) M W → (related (ex_mo G) a b ↔ related (yg_edge_mo (ex_E G) M W) a b)" (by congr))
				(m #"yg_base G t M W N → (related (ex_mo G) a b ↔ related (yg_edge_mo (ex_E G) M W) a b)" (Lsyl c (Lsyl yg_batch_mo yg_base_batch)))
				(e #"related (yg_edge_mo (ex_E G) M W) a b ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ (related (yg_edge_po (ex_E G)) a b ∧ (yc_kind (yg_action M W a) = kind_write ∧ yc_kind (yg_action M W b) = kind_write) ∧ yc_loc (yg_action M W a) = yc_loc (yg_action M W b))" yg_edge_mo_at)
				(p #"yg_base G t M W N → (related (ex_po G) a b ↔ related (yg_edge_po (ex_E G)) a b)" yg_base_po_edge)
				(w #"yg_base G t M W N → (a ∈ ex_W G ↔ a ∈ ex_E G ∧ yc_kind (yg_action M W a) = kind_write)" yg_base_W)
				(v #"yg_base G t M W N → (b ∈ ex_W G ↔ b ∈ ex_E G ∧ yc_kind (yg_action M W b) = kind_write)" yg_base_W)
				(l #"yg_base G t M W N → a ∈ ex_E G ∧ b ∈ ex_E G → (ex_loc G a = ex_loc G b ↔ yc_loc (yg_action M W a) = yc_loc (yg_action M W b))" yg_base_same_loc)
				(by taut m e p w v l)))
		(theorem F yg_base_mo_on ((G class) (t set) (M W N class)) #"yg_base G t M W N → relation_on (ex_W G) (ex_mo G)"
			(proof
				(o #"yg_base G t M W N → relation_on (ex_E G) (ex_mo G)" (Lsyl yg_batch_mo_on yg_base_batch))
				(m #"yg_base G t M W N → (related (ex_mo G) a b ↔ related (ex_po G) a b ∧ (a ∈ ex_W G ∧ b ∈ ex_W G) ∧ ex_loc G a = ex_loc G b)" yg_base_mo)
				(r #"related (restrict (ex_mo G) (ex_W G)) a b ↔ related (ex_mo G) a b ∧ a ∈ ex_W G ∧ b ∈ ex_W G" related_restrict)
				(h #"yg_base G t M W N → related (ex_mo G) a b → related (restrict (ex_mo G) (ex_W G)) a b" (by taut m r))
				(s #"yg_base G t M W N → ex_mo G ⊆ restrict (ex_mo G) (ex_W G)" (sylc (!! sub_of_related a b) o (!! iald a (!! iald b h))))
				(Lsyl (ax_mp relation_on_restrict relation_on_sub) s)))
		(theorem F yg_base_mo_order ((G class) (t set) (M W N class)) #"yg_base G t M W N → strict_order (ex_W G) (ex_mo G)"
			(proof
				(i #"yg_base G t M W N → ¬ related (ex_po G) a a" (Lsyl irreflexive_at yg_base_po_irreflexive))
				(m #"yg_base G t M W N → (related (ex_mo G) a a ↔ related (ex_po G) a a ∧ (a ∈ ex_W G ∧ a ∈ ex_W G) ∧ ex_loc G a = ex_loc G a)" yg_base_mo)
				(k #"yg_base G t M W N → ¬ related (ex_mo G) a a" (by taut i m))
				(p #"yg_base G t M W N → (related (ex_mo G) a b ↔ related (ex_po G) a b ∧ (a ∈ ex_W G ∧ b ∈ ex_W G) ∧ ex_loc G a = ex_loc G b)" yg_base_mo)
				(q #"yg_base G t M W N → (related (ex_mo G) b c ↔ related (ex_po G) b c ∧ (b ∈ ex_W G ∧ c ∈ ex_W G) ∧ ex_loc G b = ex_loc G c)" yg_base_mo)
				(r #"yg_base G t M W N → (related (ex_mo G) a c ↔ related (ex_po G) a c ∧ (a ∈ ex_W G ∧ c ∈ ex_W G) ∧ ex_loc G a = ex_loc G c)" yg_base_mo)
				(d #"yg_base G t M W N → related (ex_po G) a b ∧ related (ex_po G) b c → related (ex_po G) a c" (Lsyl transitive_at yg_base_po_transitive))
				(e #"ex_loc G a = ex_loc G b → ex_loc G b = ex_loc G c → ex_loc G a = ex_loc G c" Teqtr)
				(h #"yg_base G t M W N → related (ex_mo G) a b ∧ related (ex_mo G) b c → related (ex_mo G) a c" (by taut p q r d e))
				(iand (iand yg_base_mo_on (!! iald a k)) (!! iald a (!! iald b (!! iald c h))))))
		# Two distinct events of the same location cannot both be init
		(theorem F yg_base_ordered ((G class) (t set) (M W N class) (a b set))
			#"yg_base G t M W N → a ∈ ex_E G ∧ b ∈ ex_E G ∧ ex_loc G a = ex_loc G b ∧ ¬ a = b → related (ex_po G) a b ∨ related (ex_po G) b a"
			(proof
				(f #"yg_base G t M W N → ∀ x ∀ y (x ∈ ex_init G ∧ y ∈ ex_init G ∧ ex_loc G x = ex_loc G y → x = y)" (anrd yg_base_wf_init))
				(u #"yg_base G t M W N → a ∈ ex_init G ∧ b ∈ ex_init G ∧ ex_loc G a = ex_loc G b → a = b" (by inst f a b))
				(i #"yg_base G t M W N → a ∈ ex_init G ∧ b ∈ ex_E G ∧ ¬ b ∈ ex_init G → related (ex_po G) a b" yg_base_po_init)
				(j #"yg_base G t M W N → b ∈ ex_init G ∧ a ∈ ex_E G ∧ ¬ a ∈ ex_init G → related (ex_po G) b a" yg_base_po_init)
				(p #"yg_base G t M W N → (a ∈ ex_thread G t ↔ a ∈ ex_E G ∧ ¬ a ∈ ex_init G)" yg_base_own_event)
				(q #"yg_base G t M W N → (b ∈ ex_thread G t ↔ b ∈ ex_E G ∧ ¬ b ∈ ex_init G)" yg_base_own_event)
				(o #"yg_base G t M W N → a ∈ ex_thread G t ∧ b ∈ ex_thread G t ∧ ¬ a = b → related (ex_po G) a b ∨ related (ex_po G) b a" yg_base_po_ordered)
				(by taut u i j p q o)))
		(theorem F yg_base_mo_total ((G class) (t set) (M W N class) (a b set))
			#"yg_base G t M W N → a ∈ ex_W G ∧ b ∈ ex_W G ∧ ex_loc G a = ex_loc G b ∧ ¬ a = b → related (ex_mo G) a b ∨ related (ex_mo G) b a"
			(proof
				(w #"a ∈ ex_W G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_write" in_ex_W)
				(v #"b ∈ ex_W G ↔ b ∈ ex_E G ∧ ex_kind G b = kind_write" in_ex_W)
				(o #"yg_base G t M W N → a ∈ ex_E G ∧ b ∈ ex_E G ∧ ex_loc G a = ex_loc G b ∧ ¬ a = b → related (ex_po G) a b ∨ related (ex_po G) b a" yg_base_ordered)
				(e #"ex_loc G a = ex_loc G b → ex_loc G b = ex_loc G a" Teqcom)
				(p #"yg_base G t M W N → (related (ex_mo G) a b ↔ related (ex_po G) a b ∧ (a ∈ ex_W G ∧ b ∈ ex_W G) ∧ ex_loc G a = ex_loc G b)" yg_base_mo)
				(q #"yg_base G t M W N → (related (ex_mo G) b a ↔ related (ex_po G) b a ∧ (b ∈ ex_W G ∧ a ∈ ex_W G) ∧ ex_loc G b = ex_loc G a)" yg_base_mo)
				(by taut w v o e p q)))
		(theorem F yg_base_wf_mo ((G class) (t set) (M W N class)) #"yg_base G t M W N → wf_mo G"
			(proof
				(m #"yg_base G t M W N → (related (ex_mo G) a b ↔ related (ex_po G) a b ∧ (a ∈ ex_W G ∧ b ∈ ex_W G) ∧ ex_loc G a = ex_loc G b)" yg_base_mo)
				(l #"yg_base G t M W N → related (ex_mo G) a b → ex_loc G a = ex_loc G b" (by taut m))
				(iand (iand yg_base_mo_order (!! iald a (!! iald b l))) (!! iald a (!! iald b yg_base_mo_total)))))))
