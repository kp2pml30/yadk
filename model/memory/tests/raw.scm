(define-library (model memory tests raw)
	(import (owl toplevel)
		(core file)
		(prefix (only (model memory raw raw) F) model/memory/raw/raw:)
		(prefix (only (model memory exec trace) F) model/memory/exec/trace:))
	(export F)
	(begin
		(define F (unit "model/memory/tests/raw"))
		(import-unit F model/memory/raw/raw:F)
		(import-unit F model/memory/exec/trace:F)
		(theorem F pub sw_is_hb ((G class) (a b set)) #"related (imm_sw G) a b → related (imm_hb G) a b"
			(proof
				(s #"imm_sw G ⊆ imm_hb G" imm_sw_sub_hb)
				(r #"imm_sw G ⊆ imm_hb G → related (imm_sw G) a b → related (imm_hb G) a b" related_sub)
				(by taut s r)))
		(theorem F pub ppo_is_ar ((G class) (a b set)) #"related (imm_ppo G) a b → related (imm_ar G) a b"
			(proof
				(s #"imm_ppo G ⊆ imm_ar G" imm_ppo_sub_ar)
				(r #"imm_ppo G ⊆ imm_ar G → related (imm_ppo G) a b → related (imm_ar G) a b" related_sub)
				(by taut s r)))
		(theorem F pub rf_of_init_internal ((G class) (a b set)) #"ex_wf G → a ∈ ex_init G ∧ related (ex_rf G) a b → related (imm_rfi G) a b"
			(proof
				(ra #"ex_wf G → related (ex_rf G) a b → (a ∈ ex_W G ∧ b ∈ ex_R G) ∧ (ex_loc G a = ex_loc G b ∧ ex_val G a = ex_val G b)" ex_rf_at)
				(iw #"ex_wf G → ex_init G ⊆ ex_W G" ex_init_write)
				(sm #"ex_init G ⊆ ex_W G → b ∈ ex_init G → b ∈ ex_W G" sub_mem)
				(nw #"b ∈ ex_R G → ¬ b ∈ ex_W G" ex_R_not_W)
				(rs #"ex_R G ⊆ ex_E G" ex_R_sub)
				(se #"ex_R G ⊆ ex_E G → b ∈ ex_R G → b ∈ ex_E G" sub_mem)
				(pi #"ex_wf G → a ∈ ex_init G ∧ b ∈ ex_E G ∧ ¬ b ∈ ex_init G → related (ex_po G) a b" ex_po_init)
				(ri #"related (imm_rfi G) a b ↔ related (ex_rf G) a b ∧ related (ex_po G) a b" related_imm_internal)
				(by taut ra iw sm nw rs se pi ri)))
		(theorem F pub na_write_no_release ((G class) (a set)) #"a ∈ imm_Wrel G → ¬ ex_ord G a = ord_na"
			(proof
				(w #"a ∈ imm_Wrel G ↔ a ∈ ex_W G ∧ at_least_rel (ex_ord G a)" in_imm_Wrel)
				(c #"ex_ord G a = ord_na → (at_least_rel (ex_ord G a) ↔ at_least_rel ord_na)" (by congr))
				(n #"¬ at_least_acq ord_na ∧ ¬ at_least_rel ord_na" imm_na_plain)
				(by taut w c n)))
		(theorem F pub hb_not_back ((G class) (a b set)) #"raw_consistent G → related (imm_hb G) a b → ¬ related (imm_eco G) b a"
			(proof
				(i #"raw_consistent G → imm_consistent G" raw_consistent_imm)
				(c #"imm_consistent G → related (imm_hb G) a b → ¬ b = a ∧ ¬ related (imm_eco G) b a" imm_coherent_at)
				(by taut i c)))
		(theorem F pub empty_raw_run ((P class)) #"(raw_consistent empty_class ∧ runs P empty_class) ∧ ¬ raw_ub empty_class"
			(proof
				(c #"raw_consistent empty_class" raw_consistent_empty)
				(r #"runs P empty_class" runs_empty)
				(n #"¬ raw_ub empty_class" raw_no_ub_empty)
				(by taut c r n)))))
