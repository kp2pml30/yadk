(define-library (model memory litmus mp_chain)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model memory raw raw) F) model/memory/raw/raw:)
		(prefix (only (model memory exec finite_graph) F) model/memory/exec/finite_graph:)
		(prefix (only (model memory litmus eval) F) model/memory/litmus/eval:)
		(only (model memory litmus eval) litmus-graph litmus-related))
	(export F)
	(begin
		(define F (unit "model/memory/litmus/mp_chain"))
		(import-unit F model/memory/raw/raw:F)
		(import-unit F model/memory/exec/finite_graph:F)
		(import-unit F model/memory/litmus/eval:F)
		(def F pub mp_chain_events () class
			#"put_node (put_node (put_node (put_node (put_node (put_node (put_node (put_node empty_class mz tid_init kind_write mz ord_rlx mz excl_no) u1 tid_init kind_write u1 ord_rlx mz excl_no) u2 u1 kind_write mz ord_na u1 excl_no) u4 u1 kind_write u1 ord_rel u1 excl_no) u8 u2 kind_read u1 ord_rlx u1 excl_yes) u10 u2 kind_write u1 ord_rlx u2 excl_yes) u20 u4 kind_read u1 ord_acq u2 excl_no) u40 u4 kind_read mz ord_na u1 excl_no")
		(def F pub mp_chain_po () class
			#"put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po mp_chain_events mz u2) mz u4) mz u8) mz u10) mz u20) mz u40) u1 u2) u1 u4) u1 u8) u1 u10) u1 u20) u1 u40) u2 u4) u8 u10) u20 u40")
		(def F pub mp_chain_graph () class
			#"put_rmw (put_mo (put_mo (put_mo (put_mo (put_rf (put_rf (put_rf mp_chain_po u4 u8) u10 u20) u2 u40) mz u2) u1 u4) u4 u10) u1 u10) u8 u10")
		# The graph for `litmus-graph`: the events with their thread, kind, location, value, order and `x` if exclusive, then
		# `po`, `rf`, `mo`, `rmw`, and the 3 dependencies, all empty
		(define mp-chain
			'("mp_chain_graph" "mpcg"
				((0 0 w 0 0) (1 0 w 1 0) (2 1 w 0 1 na) (4 1 w 1 1 rel) (8 2 r 1 1 rlx x) (16 2 w 1 2 rlx x) (32 4 r 1 2 acq) (64 4 r 0 1 na))
				((0 2) (0 4) (0 8) (0 16) (0 32) (0 64) (1 2) (1 4) (1 8) (1 16) (1 32) (1 64) (2 4) (8 16) (32 64))
				((4 8) (16 32) (2 64))
				((0 2) (1 4) (4 16) (1 16))
				((8 16))
				() () ()))
		(define F (litmus-graph F mp-chain))
		(theorem F pub mp_chain_shape ()
			#"((related (ex_po mp_chain_graph) u2 u4 ∧ related (ex_rf mp_chain_graph) u4 u8) ∧ (related (ex_rmw mp_chain_graph) u8 u10 ∧ related (ex_rf mp_chain_graph) u10 u20)) ∧ (related (ex_po mp_chain_graph) u20 u40 ∧ related (ex_rf mp_chain_graph) u2 u40)"
			`(iani
				(iani (iani ,(litmus-related mp-chain 'po 2 4) ,(litmus-related mp-chain 'rf 4 8))
					(iani ,(litmus-related mp-chain 'rmw 8 16) ,(litmus-related mp-chain 'rf 16 32)))
				(iani ,(litmus-related mp-chain 'po 32 64) ,(litmus-related mp-chain 'rf 2 64))))
		(theorem F pub mp_chain_orders ()
			#"(ex_ord mp_chain_graph u2 = ord_na ∧ ex_ord mp_chain_graph u4 = ord_rel) ∧ ((ex_ord mp_chain_graph u8 = ord_rlx ∧ ex_ord mp_chain_graph u10 = ord_rlx) ∧ (ex_ord mp_chain_graph u20 = ord_acq ∧ ex_ord mp_chain_graph u40 = ord_na))"
			'(iani (iani (ax_mp mpcg_e2 le_event_ord) (ax_mp mpcg_e4 le_event_ord))
				(iani (iani (ax_mp mpcg_e8 le_event_ord) (ax_mp mpcg_e16 le_event_ord)) (iani (ax_mp mpcg_e32 le_event_ord) (ax_mp mpcg_e64 le_event_ord)))))
		(theorem F pub mp_chain_exclusive () #"ex_excl mp_chain_graph u8 = excl_yes ∧ ex_excl mp_chain_graph u10 = excl_yes"
			'(iani (ax_mp mpcg_e8 le_event_excl) (ax_mp mpcg_e16 le_event_excl)))
		(theorem F pub mp_chain_threads () #"(ex_tid mp_chain_graph u2 = u1 ∧ ex_tid mp_chain_graph u8 = u2) ∧ ex_tid mp_chain_graph u40 = u4"
			'(iani (iani (ax_mp mpcg_e2 le_event_tid) (ax_mp mpcg_e8 le_event_tid)) (ax_mp mpcg_e64 le_event_tid)))
		(theorem F pub mp_chain_values ()
			#"(ex_val mp_chain_graph u8 = u1 ∧ ex_val mp_chain_graph u10 = u2) ∧ (ex_val mp_chain_graph u20 = u2 ∧ ex_val mp_chain_graph u40 = u1)"
			'(iani (iani (ax_mp mpcg_e8 le_event_val) (ax_mp mpcg_e16 le_event_val)) (iani (ax_mp mpcg_e32 le_event_val) (ax_mp mpcg_e64 le_event_val))))
		(theorem F pub mp_chain_allowed () #"raw_consistent mp_chain_graph ∧ ¬ raw_ub mp_chain_graph" 'mpcg_allowed)
		(theorem F pub mp_chain_graph_is_set () #"is_set mp_chain_graph" 'mpcg_set)))
