(define-library (model memory tests litmus)
	(import (owl toplevel)
		(core file)
		(prefix (only (model memory litmus raw) F) model/memory/litmus/raw:)
		(prefix (only (model memory litmus object) F) model/memory/litmus/object:))
	(export F)
	(begin
		(define F (unit "model/memory/tests/litmus"))
		(import-unit F model/memory/litmus/raw:F)
		(import-unit F model/memory/litmus/object:F)
		(theorem F pub no_own_value ((G class) (a b set)) #"raw_consistent G → related (imm_data G) a b → ¬ related (ex_rf G) b a"
			(proof
				(l #"raw_consistent G → ¬ (related (imm_data G) a b ∧ related (ex_rf G) b a ∧ related (imm_data G) a b ∧ related (ex_rf G) b a)" lb_data_forbidden)
				(by taut l)))
		(theorem F pub obj_update_not_own ((G class) (a b set)) #"object_consistent G → related (ex_rmw G) a b → ¬ related (ex_rf G) b a"
			(proof
				(w #"object_consistent G → ex_wf G" consistent_wf)
				(m #"ex_wf G → related (ex_rmw G) a b → (a ∈ ex_Rex G ∧ b ∈ ex_Wex G) ∧ (related (immediate (ex_po G)) a b ∧ ex_loc G a = ex_loc G b)" ex_rmw_at)
				(is #"immediate (ex_po G) ⊆ ex_po G" immediate_sub)
				(ir #"immediate (ex_po G) ⊆ ex_po G → related (immediate (ex_po G)) a b → related (ex_po G) a b" related_sub)
				(q #"b = b" mEqId)
				(c #"object_consistent G → ¬ (related (ex_po G) a b ∧ related (ex_rf G) b a ∧ (b = b ∨ related (ex_mo G) b b))" obj_co_rw_forbidden)
				(by taut w m is ir q c)))))
