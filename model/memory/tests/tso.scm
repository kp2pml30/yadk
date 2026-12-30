(define-library (model memory tests tso)
	(import (owl toplevel)
		(core file)
		(prefix (only (model memory single tso) F) model/memory/single/tso:))
	(export F)
	(begin
		(define F (unit "model/memory/tests/tso"))
		(import-unit F model/memory/single/tso:F)
		(theorem F pub tso_rfe_is_rf ((G class) (a b set)) #"related (tso_rfe G) a b → related (ex_rf G) a b"
			(proof
				(s #"tso_rfe G ⊆ ex_rf G" tso_external_sub)
				(r #"tso_rfe G ⊆ ex_rf G → related (tso_rfe G) a b → related (ex_rf G) a b" related_sub)
				(by taut s r)))
		(theorem F pub tso_rf_not_back ((G class) (a b set)) #"tso_consistent G → related (ex_rf G) a b → ¬ related (ex_po G) b a"
			(proof
				(p #"tso_consistent G → ¬ (related (ex_po G) b a ∧ related (ex_eco G) a b)" tso_po_eco)
				(e #"related (ex_rf G) a b → related (ex_eco G) a b" ex_eco_rf)
				(by taut p e)))
		(theorem F pub tso_writes_in_order ((G class) (a b set))
			#"tso_consistent G → related (ex_po G) a b ∧ a ∈ ex_W G ∧ b ∈ ex_W G → ¬ related (ex_mo G) b a"
			(proof
				(p #"related (tso_ppo G) a b ↔ (related (ex_po G) a b ∧ a ∈ ex_access G ∧ b ∈ ex_access G) ∧ ¬ (a ∈ ex_W G ∧ b ∈ ex_R G)" related_tso_ppo)
				(ca #"a ∈ ex_access G ↔ a ∈ ex_R G ∨ a ∈ ex_W G" in_ex_access)
				(cb #"b ∈ ex_access G ↔ b ∈ ex_R G ∨ b ∈ ex_W G" in_ex_access)
				(n #"b ∈ ex_R G → ¬ b ∈ ex_W G" ex_R_not_W)
				(h1 #"related (tso_hb G) a b ↔ related (tso_ppo G) a b ∨ related (tso_fence G) a b ∨ related (tso_implied G) a b ∨ related (tso_rfe G) a b ∨ related (ex_mo G) a b ∨ related (ex_fr G) a b"
					related_tso_hb)
				(h2 #"related (tso_hb G) b a ↔ related (tso_ppo G) b a ∨ related (tso_fence G) b a ∨ related (tso_implied G) b a ∨ related (tso_rfe G) b a ∨ related (ex_mo G) b a ∨ related (ex_fr G) b a"
					related_tso_hb)
				(c1 #"related (tso_hb G) a b → related (closure (tso_hb G)) a b" related_closure_base)
				(c2 #"related (tso_hb G) b a → related (closure (tso_hb G)) b a" related_closure_base)
				(t #"related (closure (tso_hb G)) a b ∧ related (closure (tso_hb G)) b a → related (closure (tso_hb G)) a a" related_closure_trans)
				(y #"tso_consistent G → ¬ related (closure (tso_hb G)) a a" tso_hb_acyclic)
				(f #"related (ex_po G) a b ∧ a ∈ ex_W G ∧ b ∈ ex_W G → related (tso_hb G) a b" (by taut p ca cb n h1))
				(g #"related (ex_mo G) b a → related (tso_hb G) b a" (by taut h2))
				(by taut f g c1 c2 t y)))
		(theorem F pub single_no_moe ((G class) (a b set)) #"single_consistent G → ¬ related (tso_moe G) a b"
			(proof
				(m #"single_consistent G → related (ex_mo G) a b → related (ex_po G) a b" single_mo_po)
				(e #"related (tso_moe G) a b ↔ related (ex_mo G) a b ∧ ¬ related (ex_po G) a b" related_tso_external)
				(by taut m e)))
		(theorem F pub empty_allowed () #"single_consistent empty_class ∧ tso_consistent empty_class"
			(proof
				(s #"single_consistent empty_class" single_consistent_empty)
				(t #"single_consistent empty_class → tso_consistent empty_class" single_tso)
				(by taut s t)))))
