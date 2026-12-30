(define-library (model memory tests lower)
	(import (owl toplevel)
		(core file)
		(prefix (only (model memory lower lower) F) model/memory/lower/lower:))
	(export F)
	(begin
		(define F (unit "model/memory/tests/lower"))
		(import-unit F model/memory/lower/lower:F)
		(theorem F lower_imm ((H G class)) #"lowers H G ∧ raw_consistent H → imm_consistent G"
			(proof
				(i #"raw_consistent H → imm_consistent H" raw_consistent_imm)
				(c #"lowers H G ∧ imm_consistent H → imm_consistent G" lowers_consistent)
				(by taut i c)))
		(theorem F pub lower_wf ((H G class)) #"lowers H G ∧ raw_consistent H → ex_wf G"
			(proof
				(c #"lowers H G ∧ raw_consistent H → imm_consistent G" lower_imm)
				(w #"imm_consistent G → imm_wf G" imm_consistent_wf)
				(we #"imm_wf G → ex_wf G" imm_wf_ex)
				(by taut c w we)))
		(theorem F pub lower_not_back ((H G class) (a b set))
			#"lowers H G ∧ raw_consistent H → related (imm_hb G) a b → ¬ related (imm_eco G) b a"
			(proof
				(c #"lowers H G ∧ raw_consistent H → imm_consistent G" lower_imm)
				(h #"imm_consistent G → related (imm_hb G) a b → ¬ b = a ∧ ¬ related (imm_eco G) b a" imm_coherent_at)
				(by taut c h)))
		(theorem F pub lower_read ((H G class) (b set) (bound a set))
			#"lowers H G ∧ raw_consistent H → b ∈ ex_R G → ∃ a (related (ex_rf G) a b ∧ a ∈ ex_W G)"
			(proof
				(c #"lowers H G ∧ raw_consistent H → imm_consistent G" lower_imm)
				(w #"imm_consistent G → imm_wf G" imm_consistent_wf)
				(we #"imm_wf G → ex_wf G" imm_wf_ex)
				(m #"imm_consistent G → ex_complete G" imm_consistent_complete)
				(ca #"ex_complete G → b ∈ ex_R G → ∃ a related (ex_rf G) a b" ex_complete_at)
				(ra #"ex_wf G → related (ex_rf G) a b → (a ∈ ex_W G ∧ b ∈ ex_R G) ∧ (ex_loc G a = ex_loc G b ∧ ex_val G a = ex_val G b)" ex_rf_at)
				(k #"lowers H G ∧ raw_consistent H → (related (ex_rf G) a b → related (ex_rf G) a b ∧ a ∈ ex_W G)" (by taut c w we ra))
				(e #"lowers H G ∧ raw_consistent H → (∃ a related (ex_rf G) a b → ∃ a (related (ex_rf G) a b ∧ a ∈ ex_W G))" (!! eximd a k))
				(by taut c m ca e)))))
