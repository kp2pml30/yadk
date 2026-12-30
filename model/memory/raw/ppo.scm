(define-library (model memory raw ppo)
	(import (owl toplevel)
		(core file)
		(prefix (only (model memory exec within) F) model/memory/exec/within:)
		(prefix (only (model memory raw imm) F) model/memory/raw/imm:))
	(export F)
	(begin
		(define F (unit "model/memory/raw/ppo"))
		(import-unit F model/memory/exec/within:F)
		(import-unit F model/memory/raw/imm:F)
		(theorem F ppo_trans ((G class)) #"imm_wf G → transitive (ex_po G)"
			(proof
				(w #"imm_wf G → ex_wf G" imm_wf_ex)
				(o #"ex_wf G → strict_order (ex_E G) (ex_po G)" ex_po_order)
				(by taut w o (strict_order (ex_E G) (ex_po G)))))
		(theorem F ppo_po ((G class) (a b set)) #"imm_wf G → related (ex_po G) a b → related (ex_po G) a b" (proof (by taut)))
		(theorem F ppo_rfi ((G class) (a b set)) #"imm_wf G → related (imm_rfi G) a b → related (ex_po G) a b"
			(proof (e #"related (imm_rfi G) a b ↔ related (ex_rf G) a b ∧ related (ex_po G) a b" related_imm_internal) (by taut e)))
		(theorem F ppo_addr ((G class) (a b set)) #"imm_wf G → related (imm_addr G) a b → related (ex_po G) a b"
			(proof (h #"imm_wf G → related (imm_addr G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_access G)" imm_addr_at) (by taut h)))
		(theorem F pub imm_deps_po ((G class) (a b set)) #"imm_wf G → related (imm_deps G) a b → related (ex_po G) a b"
			(proof
				(d #"imm_wf G → related (imm_data G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_W G)" imm_data_at)
				(c #"imm_wf G → related (imm_ctrl G) a b → a ∈ ex_R G ∧ related (ex_po G) a b" imm_ctrl_at)
				(s #"imm_wf G → related (imm_casdep G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_Rex G)" imm_casdep_at)
				(within_union (within_union (within_union (within_union (by taut d) (by taut c))
					(!! within_left z ppo_trans ppo_addr (within_optional ppo_po))) (by taut s)) (!! within_right y ppo_trans within_identity ppo_po))))
		(theorem F pub imm_ppo_po ((G class) (a b set)) #"imm_wf G → related (imm_ppo G) a b → related (ex_po G) a b"
			(proof
				(!! within_right z ppo_trans within_identity
					(!! within_left y ppo_trans (!! within_closure x w ppo_trans (within_union imm_deps_po ppo_rfi)) within_identity))))))
