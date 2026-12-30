(define-library (model memory single tso)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model memory single single) F) model/memory/single/single:)
		(prefix (only (model memory tso tso) F) model/memory/tso/tso:))
	(export F)
	(begin
		(define F (unit "model/memory/single/tso"))
		(import-unit F model/memory/single/single:F)
		(import-unit F model/memory/tso/tso:F)
		(theorem F single_tso_per_loc ((G class)) #"single_consistent G → tso_sc_per_loc G"
			(proof
				(e #"single_consistent G → related (ex_eco G) z x → related (ex_po G) z x" single_eco_po)
				(w #"single_consistent G → ex_wf G ∧ ex_complete G" single_wf)
				(o #"ex_wf G → strict_order (ex_E G) (ex_po G)" ex_po_order)
				(a #"strict_order (ex_E G) (ex_po G) → related (ex_po G) x z → ¬ related (ex_po G) z x" strict_order_asym)
				(i #"strict_order (ex_E G) (ex_po G) → ¬ related (ex_po G) x x" strict_order_irrefl)
				(k #"single_consistent G → (related (ex_po G) x z ∧ related (ex_eco G) z x → related (ex_po G) x x)" (by taut e w o a))
				(g #"single_consistent G → (∃ z (related (ex_po G) x z ∧ related (ex_eco G) z x) → related (ex_po G) x x)" (!! opsElim z k))
				(c #"related (compose (ex_po G) (ex_eco G)) x x ↔ ∃ z (related (ex_po G) x z ∧ related (ex_eco G) z x)" (!! related_compose z))
				(n #"single_consistent G → ¬ related (compose (ex_po G) (ex_eco G)) x x" (by taut g c w o i))
				(!! iald x n)))
		(theorem F single_tso_atomic ((G class)) #"single_consistent G → tso_atomic G"
			(proof
				(m #"single_consistent G → related (ex_mo G) z y → related (ex_po G) z y" single_mo_po)
				(e #"related (tso_moe G) z y ↔ related (ex_mo G) z y ∧ ¬ related (ex_po G) z y" related_tso_external)
				(k #"single_consistent G → (related (tso_fre G) x z ∧ related (tso_moe G) z y → related empty_class x y)" (by taut m e))
				(h #"single_consistent G ∧ ∃ z (related (tso_fre G) x z ∧ related (tso_moe G) z y) → related empty_class x y" (imp (!! opsElim z k)))
				(s #"single_consistent G → compose (tso_fre G) (tso_moe G) ⊆ empty_class" (!! relation_sub x y h))
				(r #"inter_class (ex_rmw G) (compose (tso_fre G) (tso_moe G)) ⊆ compose (tso_fre G) (tso_moe G)" inter_sub_right)
				(t #"inter_class (ex_rmw G) (compose (tso_fre G) (tso_moe G)) ⊆ compose (tso_fre G) (tso_moe G) ∧ compose (tso_fre G) (tso_moe G) ⊆ empty_class → tso_atomic G"
					sub_trans)
				(by taut s r t)))
		(theorem F single_tso_acyclic ((G class)) #"single_consistent G → acyclic (tso_hb G)"
			(proof
				(w #"single_consistent G → ex_wf G ∧ ex_complete G" single_wf)
				(h #"ex_wf G → related (tso_hb G) x y → related (ex_po G) x y ∨ related (ex_rf G) x y ∨ related (ex_mo G) x y ∨ related (ex_fr G) x y"
					tso_hb_in)
				(so #"related (single_order G) x y ↔ related (ex_po G) x y ∨ related (ex_rf G) x y ∨ related (ex_mo G) x y ∨ related (ex_fr G) x y"
					related_single_order)
				(p #"single_consistent G → related (single_order G) x y → related (ex_po G) x y" single_order_po)
				(k #"single_consistent G → (related (tso_hb G) x y → related (ex_po G) x y)" (by taut w h so p))
				(g #"single_consistent G → ∀ x ∀ y (related (tso_hb G) x y → related (ex_po G) x y)" (!! iald x (!! iald y k)))
				(cl #"∀ x ∀ y (related (tso_hb G) x y → related (ex_po G) x y) → transitive (ex_po G) → related (closure (tso_hb G)) z z → related (ex_po G) z z"
					(!! closure_least_at x y))
				(o #"ex_wf G → strict_order (ex_E G) (ex_po G)" ex_po_order)
				(s #"strict_order (ex_E G) (ex_po G) ↔ relation_on (ex_E G) (ex_po G) ∧ irreflexive (ex_po G) ∧ transitive (ex_po G)" Lbiid)
				(i #"strict_order (ex_E G) (ex_po G) → ¬ related (ex_po G) z z" strict_order_irrefl)
				(n #"single_consistent G → ¬ related (closure (tso_hb G)) z z" (by taut w g cl o s i))
				(!! iald z n)))
		(theorem F pub single_tso ((G class)) #"single_consistent G → tso_consistent G"
			(proof
				(w #"single_consistent G → ex_wf G ∧ ex_complete G" single_wf)
				(l #"single_consistent G → tso_sc_per_loc G" single_tso_per_loc)
				(a #"single_consistent G → tso_atomic G" single_tso_atomic)
				(c #"single_consistent G → acyclic (tso_hb G)" single_tso_acyclic)
				(u #"tso_consistent G ↔ (ex_wf G ∧ ex_complete G) ∧ tso_sc_per_loc G ∧ tso_atomic G ∧ acyclic (tso_hb G)" Lbiid)
				(by taut w l a c u)))))
