(define-library (model memory tests memory)
	(import (owl toplevel)
		(core file)
		(prefix (only (model memory exec derived) F) model/memory/exec/derived:)
		(prefix (only (model memory exec trace) F) model/memory/exec/trace:))
	(export F)
	(begin
		(define F (unit "model/memory/tests/memory"))
		(import-unit F model/memory/exec/derived:F)
		(import-unit F model/memory/exec/trace:F)
		(theorem F pub rfe_is_rf ((G class) (a b set)) #"related (ex_rfe G) a b → related (ex_rf G) a b"
			(proof
				(s #"ex_rfe G ⊆ ex_rf G" ex_rfe_sub)
				(r #"ex_rfe G ⊆ ex_rf G → related (ex_rfe G) a b → related (ex_rf G) a b" related_sub)
				(by taut s r)))
		(theorem F pub po_no_cycle ((G class) (a set)) #"ex_wf G → ¬ related (closure (ex_po G)) a a"
			(proof
				(o #"ex_wf G → strict_order (ex_E G) (ex_po G)" ex_po_order)
				(f #"strict_order (ex_E G) (ex_po G) → acyclic (ex_po G) ∧ closure (ex_po G) = ex_po G" strict_order_acyclic)
				(g #"acyclic (ex_po G) → ¬ related (closure (ex_po G)) a a" acyclic_at)
				(by taut o f g)))
		(theorem F pub fr_irreflexive ((G class) (a set)) #"ex_wf G → ¬ related (ex_fr G) a a"
			(proof
				(f #"ex_wf G → related (ex_fr G) a a → (a ∈ ex_R G ∧ a ∈ ex_W G) ∧ ex_loc G a = ex_loc G a" ex_fr_at)
				(n #"a ∈ ex_R G → ¬ a ∈ ex_W G" ex_R_not_W)
				(by taut f n)))
		(theorem F pub race_not_self ((G H class) (a set)) #"¬ ex_race G H a a"
			(proof
				(u #"ex_race G H a a ↔ (a ∈ ex_access G ∧ a ∈ ex_access G) ∧ ¬ a = a ∧ ex_loc G a = ex_loc G a ∧ (a ∈ ex_W G ∨ a ∈ ex_W G) ∧ (ex_ord G a = ord_na ∨ ex_ord G a = ord_na) ∧ ¬ related H a a ∧ ¬ related H a a" Lbiid)
				(e #"a = a" mEqId)
				(by taut u e)))
		(theorem F pub empty_run ((P H class)) #"(ex_wf empty_class ∧ ex_complete empty_class) ∧ (runs P empty_class ∧ ¬ racy empty_class H)"
			(proof
				(w #"ex_wf empty_class" ex_wf_empty)
				(c #"ex_complete empty_class" ex_complete_empty)
				(r #"runs P empty_class" runs_empty)
				(u #"ex_race empty_class H x y ↔ (x ∈ ex_access empty_class ∧ y ∈ ex_access empty_class) ∧ ¬ x = y ∧ ex_loc empty_class x = ex_loc empty_class y ∧ (x ∈ ex_W empty_class ∨ y ∈ ex_W empty_class) ∧ (ex_ord empty_class x = ord_na ∨ ex_ord empty_class y = ord_na) ∧ ¬ related H x y ∧ ¬ related H y x" Lbiid)
				(s #"ex_access empty_class ⊆ ex_E empty_class" ex_access_sub)
				(sm #"ex_access empty_class ⊆ ex_E empty_class → x ∈ ex_access empty_class → x ∈ ex_E empty_class" sub_mem)
				(n #"¬ x ∈ ex_E empty_class" event_none)
				(k1 #"ex_race empty_class H x y → ¬ racy empty_class H" (by taut u s sm n))
				(k2 #"∃ x ∃ y ex_race empty_class H x y → ¬ racy empty_class H" (!! eex x (!! eex y k1)))
				(d #"racy empty_class H ↔ ∃ x ∃ y ex_race empty_class H x y" Lbiid)
				(by taut w c r k2 d)))
		(theorem F pub init_value ((P M G class) (a set)) #"runs_from P M G → a ∈ ex_init G → ex_val G a = value M (ex_loc G a)"
			(proof
				(s #"starts_with G M → a ∈ ex_init G → value_defined M (ex_loc G a) ∧ ex_val G a = value M (ex_loc G a)" starts_with_at)
				(by taut (runs_from P M G) s)))
		(theorem F pub stops_anywhere ((P class) (t r s set)) #"prefix_closed P → pair t s ∈ P ∧ seq_prefix r s → pair t r ∈ P"
			(proof (by inst (prefix_closed P) t r s)))
		(theorem F pub listed_order ((G class) (a set)) #"ex_wf G → a ∈ ex_W G → ex_ord G a = ord_na ∨ ex_ord G a = ord_rlx ∨ ex_ord G a = ord_acq ∨ ex_ord G a = ord_rel ∨ ex_ord G a = ord_acqrel"
			(proof
				(l #"ex_wf G → a ∈ ex_E G → is_order (ex_ord G a)" ex_ord_listed)
				(u #"is_order (ex_ord G a) ↔ ex_ord G a = ord_na ∨ ex_ord G a = ord_rlx ∨ ex_ord G a = ord_acq ∨ ex_ord G a = ord_rel ∨ ex_ord G a = ord_acqrel ∨ ex_ord G a = ord_sc" Lbiid)
				(w #"a ∈ ex_W G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_write" in_ex_W)
				(c #"a ∈ ex_access G ↔ a ∈ ex_R G ∨ a ∈ ex_W G" in_ex_access)
				(n #"ex_wf G → a ∈ ex_access G → ¬ ex_ord G a = ord_sc" access_not_sc)
				(by taut l u w c n)))))
