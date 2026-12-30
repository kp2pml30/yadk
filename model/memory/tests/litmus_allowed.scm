(define-library (model memory tests litmus_allowed)
	(import (owl toplevel)
		(core file)
		(prefix (only (model memory litmus lb) F) model/memory/litmus/lb:))
	(export F)
	(begin
		(define F (unit "model/memory/tests/litmus_allowed"))
		(import-unit F model/memory/litmus/lb:F)
		(theorem F pub lb_exists ((bound g set))
			#"∃ g ((raw_consistent g ∧ ¬ raw_ub g) ∧ ((related (ex_po g) u2 u4 ∧ related (ex_rf g) u10 u2) ∧ (related (ex_po g) u8 u10 ∧ related (ex_rf g) u4 u8)))"
			(proof
				(a #"raw_consistent lb_graph ∧ ¬ raw_ub lb_graph" lb_allowed)
				(s #"(related (ex_po lb_graph) u2 u4 ∧ related (ex_rf lb_graph) u10 u2) ∧ (related (ex_po lb_graph) u8 u10 ∧ related (ex_rf lb_graph) u4 u8)" lb_shape)
				(c #"v = lb_graph → ((raw_consistent v ∧ ¬ raw_ub v) ∧ ((related (ex_po v) u2 u4 ∧ related (ex_rf v) u10 u2) ∧ (related (ex_po v) u8 u10 ∧ related (ex_rf v) u4 u8)) ↔ (raw_consistent lb_graph ∧ ¬ raw_ub lb_graph) ∧ ((related (ex_po lb_graph) u2 u4 ∧ related (ex_rf lb_graph) u10 u2) ∧ (related (ex_po lb_graph) u8 u10 ∧ related (ex_rf lb_graph) u4 u8)))" (by congr))
				(k #"v = lb_graph → (raw_consistent v ∧ ¬ raw_ub v) ∧ ((related (ex_po v) u2 u4 ∧ related (ex_rf v) u10 u2) ∧ (related (ex_po v) u8 u10 ∧ related (ex_rf v) u4 u8))" (by taut a s c))
				(e #"v = lb_graph → ∃ g ((raw_consistent g ∧ ¬ raw_ub g) ∧ ((related (ex_po g) u2 u4 ∧ related (ex_rf g) u10 u2) ∧ (related (ex_po g) u8 u10 ∧ related (ex_rf g) u4 u8)))" (by exi k v))
				(ax_mp lb_graph_is_set (!! eex v e))))))
