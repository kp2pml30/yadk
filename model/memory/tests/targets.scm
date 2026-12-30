(define-library (model memory tests targets)
	(import (owl toplevel)
		(core file)
		(prefix (only (model memory tso raw) F) model/memory/tso/raw:)
		(prefix (only (model memory single tso) F) model/memory/single/tso:)
		(prefix (only (model memory single raw) F) model/memory/single/raw:))
	(export F)
	(begin
		(define F (unit "model/memory/tests/targets"))
		(import-unit F model/memory/tso/raw:F)
		(import-unit F model/memory/single/tso:F)
		(import-unit F model/memory/single/raw:F)
		(theorem F pub tso_publishes ((G class) (a b c set)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → a ∈ ex_W G ∧ (related (ex_po G) a b ∧ b ∈ raw_barrier G) → reaches (union_class (imm_ar G) (imm_addr G)) b c → ¬ related (ex_mo G) c a"
			(proof
				(r #"tso_consistent G ∧ imm_wf G ∧ tso_events G → raw_consistent G" tso_raw)
				(p #"raw_consistent G → raw_publication G" raw_consistent_publication)
				(q #"raw_publication G → a ∈ ex_W G ∧ (related (ex_po G) a b ∧ b ∈ raw_barrier G) → reaches (union_class (imm_ar G) (imm_addr G)) b c → ¬ related (ex_eco G) c a" raw_publication_at)
				(e #"related (ex_mo G) c a → related (ex_eco G) c a" ex_eco_mo)
				(by taut r p q e)))
		(theorem F pub tso_before_not_back ((G class) (a b set)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (imm_hb G) a b → ¬ related (imm_eco G) b a"
			(proof
				(r #"tso_consistent G ∧ imm_wf G ∧ tso_events G → raw_consistent G" tso_raw)
				(i #"raw_consistent G → imm_consistent G" raw_consistent_imm)
				(c #"imm_consistent G → related (imm_hb G) a b → ¬ b = a ∧ ¬ related (imm_eco G) b a" imm_coherent_at)
				(by taut r i c)))
		(theorem F pub single_tso_raw ((G class)) #"single_consistent G ∧ imm_wf G ∧ tso_events G → raw_consistent G"
			(proof
				(t #"single_consistent G → tso_consistent G" single_tso)
				(r #"tso_consistent G ∧ imm_wf G ∧ tso_events G → raw_consistent G" tso_raw)
				(by taut t r)))
		(theorem F pub single_raw_defined ((G class)) #"single_consistent G ∧ imm_wf G → raw_consistent G ∧ ¬ raw_ub G"
			(proof
				(r #"single_consistent G ∧ imm_wf G → raw_consistent G" single_raw)
				(u #"single_consistent G → ¬ raw_ub G" single_no_ub)
				(by taut r u)))
		(theorem F pub targets_empty () #"(tso_consistent empty_class ∧ tso_events empty_class) ∧ (single_consistent empty_class ∧ imm_wf empty_class)"
			(proof
				(t #"tso_consistent empty_class" tso_consistent_empty)
				(s #"single_consistent empty_class" single_consistent_empty)
				(i #"imm_consistent empty_class" imm_consistent_empty)
				(w #"imm_consistent empty_class → imm_wf empty_class" imm_consistent_wf)
				(n #"¬ x ∈ ex_E empty_class" event_none)
				(k #"x ∈ ex_E empty_class → x ∈ ex_access empty_class ∨ x ∈ ex_F empty_class" (by taut n))
				(e #"tso_events empty_class" (!! ax_gen x k))
				(by taut t s i w e)))))
