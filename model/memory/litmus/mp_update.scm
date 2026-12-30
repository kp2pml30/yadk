(define-library (model memory litmus mp_update)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model memory raw raw) F) model/memory/raw/raw:)
		(prefix (only (model memory exec finite_graph) F) model/memory/exec/finite_graph:)
		(prefix (only (model memory litmus eval) F) model/memory/litmus/eval:)
		(only (model memory litmus eval) litmus-graph litmus-related))
	(export F)
	(begin
		(define F (unit "model/memory/litmus/mp_update"))
		(import-unit F model/memory/raw/raw:F)
		(import-unit F model/memory/exec/finite_graph:F)
		(import-unit F model/memory/litmus/eval:F)
		(def F pub mp_update_events () class
			#"put_node (put_node (put_node (put_node (put_node (put_node (put_node empty_class mz tid_init kind_write mz ord_rlx mz excl_no) u1 tid_init kind_write u1 ord_rlx mz excl_no) u2 u1 kind_write mz ord_na u1 excl_no) u4 u1 kind_read u1 ord_rlx mz excl_yes) u8 u1 kind_write u1 ord_rel u1 excl_yes) u10 u2 kind_read u1 ord_acq u1 excl_no) u20 u2 kind_read mz ord_na u1 excl_no")
		(def F pub mp_update_po () class
			#"put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po mp_update_events mz u2) mz u4) mz u8) mz u10) mz u20) u1 u2) u1 u4) u1 u8) u1 u10) u1 u20) u2 u4) u2 u8) u4 u8) u10 u20")
		(def F pub mp_update_graph () class
			#"put_rmw (put_mo (put_mo (put_rf (put_rf (put_rf mp_update_po u1 u4) u8 u10) u2 u20) mz u2) u1 u8) u4 u8")
		# The graph for `litmus-graph`: the events with their thread, kind, location, value, order and `x` if exclusive, then
		# `po`, `rf`, `mo`, `rmw`, and the 3 dependencies, all empty
		(define mp-update
			'("mp_update_graph" "mpug"
				((0 0 w 0 0) (1 0 w 1 0) (2 1 w 0 1 na) (4 1 r 1 0 rlx x) (8 1 w 1 1 rel x) (16 2 r 1 1 acq) (32 2 r 0 1 na))
				((0 2) (0 4) (0 8) (0 16) (0 32) (1 2) (1 4) (1 8) (1 16) (1 32) (2 4) (2 8) (4 8) (16 32))
				((1 4) (8 16) (2 32))
				((0 2) (1 8))
				((4 8))
				() () ()))
		(define F (litmus-graph F mp-update))
		(theorem F pub mp_update_shape ()
			#"((related (ex_po mp_update_graph) u2 u4 ∧ related (ex_rmw mp_update_graph) u4 u8) ∧ (related (ex_rf mp_update_graph) u1 u4 ∧ related (ex_rf mp_update_graph) u8 u10)) ∧ (related (ex_po mp_update_graph) u10 u20 ∧ related (ex_rf mp_update_graph) u2 u20)"
			`(iani
				(iani (iani ,(litmus-related mp-update 'po 2 4) ,(litmus-related mp-update 'rmw 4 8))
					(iani ,(litmus-related mp-update 'rf 1 4) ,(litmus-related mp-update 'rf 8 16)))
				(iani ,(litmus-related mp-update 'po 16 32) ,(litmus-related mp-update 'rf 2 32))))
		(theorem F pub mp_update_orders ()
			#"(ex_ord mp_update_graph u2 = ord_na ∧ ex_ord mp_update_graph u8 = ord_rel) ∧ (ex_ord mp_update_graph u10 = ord_acq ∧ ex_ord mp_update_graph u20 = ord_na)"
			'(iani (iani (ax_mp mpug_e2 le_event_ord) (ax_mp mpug_e8 le_event_ord)) (iani (ax_mp mpug_e16 le_event_ord) (ax_mp mpug_e32 le_event_ord))))
		(theorem F pub mp_update_exclusive () #"ex_excl mp_update_graph u4 = excl_yes ∧ ex_excl mp_update_graph u8 = excl_yes"
			'(iani (ax_mp mpug_e4 le_event_excl) (ax_mp mpug_e8 le_event_excl)))
		(theorem F pub mp_update_threads () #"ex_tid mp_update_graph u2 = u1 ∧ ex_tid mp_update_graph u20 = u2"
			'(iani (ax_mp mpug_e2 le_event_tid) (ax_mp mpug_e32 le_event_tid)))
		(theorem F pub mp_update_values ()
			#"(ex_val mp_update_graph u4 = mz ∧ ex_val mp_update_graph u8 = u1) ∧ (ex_val mp_update_graph u10 = u1 ∧ ex_val mp_update_graph u20 = u1)"
			'(iani (iani (ax_mp mpug_e4 le_event_val) (ax_mp mpug_e8 le_event_val)) (iani (ax_mp mpug_e16 le_event_val) (ax_mp mpug_e32 le_event_val))))
		(theorem F pub mp_update_allowed () #"raw_consistent mp_update_graph ∧ ¬ raw_ub mp_update_graph" 'mpug_allowed)
		(theorem F pub mp_update_graph_is_set () #"is_set mp_update_graph" 'mpug_set)))
