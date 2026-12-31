(define-library (model yair raw traceunique)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw fits) F) model/yair/raw/fits:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/traceunique"))
		(import-unit F model/yair/raw/fits:F)
		# Two last writes of `ym_io` are the same write by totality of `mo`
		(theorem F yc_trace_last ((G H J class) (a b set) (bound z set))
			#"ex_wf G ∧ ((a ∈ ex_W G ∧ ex_loc G a = ym_io) ∧ ex_val G a = H ∧ ¬ ∃ z related (ex_mo G) a z) → (b ∈ ex_W G ∧ ex_loc G b = ym_io) ∧ ex_val G b = J ∧ ¬ ∃ z related (ex_mo G) b z → H = J"
			(proof
				(m #"ex_wf G → a ∈ ex_W G ∧ b ∈ ex_W G ∧ ex_loc G a = ex_loc G b ∧ ¬ a = b → related (ex_mo G) a b ∨ related (ex_mo G) b a" ex_mo_total)
				(l #"ex_loc G a = ym_io → ex_loc G b = ym_io → ex_loc G a = ex_loc G b" Teqtr4)
				(i #"related (ex_mo G) a b → related (ex_mo G) a b" Lid)
				(j #"related (ex_mo G) b a → related (ex_mo G) b a" Lid)
				(p #"related (ex_mo G) a b → ∃ z related (ex_mo G) a z" (by exi i b))
				(q #"related (ex_mo G) b a → ∃ z related (ex_mo G) b z" (by exi j a))
				(c #"a = b → (ex_val G a = H ↔ ex_val G b = H)" (by congr))
				(v #"ex_val G b = H → ex_val G b = J → H = J" Teqtr3)
				(by taut m l p q c v)))
		(theorem F yc_trace_written ((G H J class) (a set) (bound z set))
			#"ex_wf G ∧ ym_trace G J → (a ∈ ex_W G ∧ ex_loc G a = ym_io) ∧ ex_val G a = H ∧ ¬ ∃ z related (ex_mo G) a z → H = J"
			(proof
				(t #"ym_trace G J → (J = mz ∧ ¬ ∃ b (b ∈ ex_W G ∧ ex_loc G b = ym_io)) ∨ ∃ b ((b ∈ ex_W G ∧ ex_loc G b = ym_io) ∧ ex_val G b = J ∧ ¬ ∃ z related (ex_mo G) b z)" Lid)
				(i #"a ∈ ex_W G ∧ ex_loc G a = ym_io → a ∈ ex_W G ∧ ex_loc G a = ym_io" Lid)
				(e #"a ∈ ex_W G ∧ ex_loc G a = ym_io → ∃ b (b ∈ ex_W G ∧ ex_loc G b = ym_io)" (by exi i a))
				(k #"ex_wf G ∧ ((a ∈ ex_W G ∧ ex_loc G a = ym_io) ∧ ex_val G a = H ∧ ¬ ∃ z related (ex_mo G) a z) → ∃ b ((b ∈ ex_W G ∧ ex_loc G b = ym_io) ∧ ex_val G b = J ∧ ¬ ∃ z related (ex_mo G) b z) → H = J" (!! opsElim b (!! yc_trace_last z)))
				(by taut t e k)))
		(theorem F yc_trace_unique ((P L T M G H J class))
			#"ym_runs P L T M G → ym_trace G H → ym_trace G J → H = J"
			(proof
				(r #"ym_runs P L T M G → imm_wf G ∧ raw_consistent G" ym_runs_wf)
				(w #"imm_wf G → ex_wf G" imm_wf_ex)
				(h #"ym_trace G H → (H = mz ∧ ¬ ∃ a (a ∈ ex_W G ∧ ex_loc G a = ym_io)) ∨ ∃ a ((a ∈ ex_W G ∧ ex_loc G a = ym_io) ∧ ex_val G a = H ∧ ¬ ∃ z related (ex_mo G) a z)" Lid)
				(j #"ym_trace G J → (J = mz ∧ ¬ ∃ a (a ∈ ex_W G ∧ ex_loc G a = ym_io)) ∨ ∃ a ((a ∈ ex_W G ∧ ex_loc G a = ym_io) ∧ ex_val G a = J ∧ ¬ ∃ z related (ex_mo G) a z)" Lid)
				(e #"∃ a ((a ∈ ex_W G ∧ ex_loc G a = ym_io) ∧ ex_val G a = J ∧ ¬ ∃ z related (ex_mo G) a z) → ∃ a (a ∈ ex_W G ∧ ex_loc G a = ym_io)" (!! eximi a anll))
				(zero #"H = mz → J = mz → H = J" Teqtr4)
				(last #"ex_wf G ∧ ym_trace G J → ∃ a ((a ∈ ex_W G ∧ ex_loc G a = ym_io) ∧ ex_val G a = H ∧ ¬ ∃ z related (ex_mo G) a z) → H = J" (!! opsElim a (!! yc_trace_written z)))
				(by taut r w h j e zero last)))
	))
