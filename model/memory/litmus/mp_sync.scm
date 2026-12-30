(define-library (model memory litmus mp_sync)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model memory raw raw) F) model/memory/raw/raw:)
		(prefix (only (model memory exec finite_graph) F) model/memory/exec/finite_graph:)
		(prefix (only (model memory litmus eval) F) model/memory/litmus/eval:)
		(only (model memory litmus eval) litmus-graph litmus-related))
	(export F)
	(begin
		(define F (unit "model/memory/litmus/mp_sync"))
		(import-unit F model/memory/raw/raw:F)
		(import-unit F model/memory/exec/finite_graph:F)
		(import-unit F model/memory/litmus/eval:F)
		(def F pub mp_sync_events () class
			#"put_node (put_node (put_node (put_node (put_node (put_node empty_class mz tid_init kind_write mz ord_rlx mz excl_no) u1 tid_init kind_write u1 ord_rlx mz excl_no) u2 u1 kind_write mz ord_na u1 excl_no) u4 u1 kind_write u1 ord_rel u1 excl_no) u8 u2 kind_read u1 ord_acq u1 excl_no) u10 u2 kind_read mz ord_na u1 excl_no")
		(def F pub mp_sync_po () class
			#"put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po mp_sync_events mz u2) mz u4) mz u8) mz u10) u1 u2) u1 u4) u1 u8) u1 u10) u2 u4) u8 u10")
		(def F pub mp_sync_graph () class #"put_mo (put_mo (put_rf (put_rf mp_sync_po u4 u8) u2 u10) mz u2) u1 u4")
		# The graph for `litmus-graph`: the events with their thread, kind, location, value and order, then `po`, `rf`, `mo`,
		# and `rmw` and the 3 dependencies, all 4 empty
		(define mp-sync
			'("mp_sync_graph" "mpsg"
				((0 0 w 0 0) (1 0 w 1 0) (2 1 w 0 1 na) (4 1 w 1 1 rel) (8 2 r 1 1 acq) (16 2 r 0 1 na))
				((0 2) (0 4) (0 8) (0 16) (1 2) (1 4) (1 8) (1 16) (2 4) (8 16))
				((4 8) (2 16))
				((0 2) (1 4))
				() () () ()))
		(define F (litmus-graph F mp-sync))
		(theorem F pub mp_sync_shape ()
			#"(related (ex_po mp_sync_graph) u2 u4 ∧ related (ex_rf mp_sync_graph) u4 u8) ∧ (related (ex_po mp_sync_graph) u8 u10 ∧ related (ex_rf mp_sync_graph) u2 u10)"
			`(iani (iani ,(litmus-related mp-sync 'po 2 4) ,(litmus-related mp-sync 'rf 4 8))
				(iani ,(litmus-related mp-sync 'po 8 16) ,(litmus-related mp-sync 'rf 2 16))))
		(theorem F pub mp_sync_orders ()
			#"(ex_ord mp_sync_graph u2 = ord_na ∧ ex_ord mp_sync_graph u4 = ord_rel) ∧ (ex_ord mp_sync_graph u8 = ord_acq ∧ ex_ord mp_sync_graph u10 = ord_na)"
			'(iani (iani (ax_mp mpsg_e2 le_event_ord) (ax_mp mpsg_e4 le_event_ord)) (iani (ax_mp mpsg_e8 le_event_ord) (ax_mp mpsg_e16 le_event_ord))))
		(theorem F pub mp_sync_threads () #"ex_tid mp_sync_graph u2 = u1 ∧ ex_tid mp_sync_graph u10 = u2"
			'(iani (ax_mp mpsg_e2 le_event_tid) (ax_mp mpsg_e16 le_event_tid)))
		(theorem F pub mp_sync_reads_one () #"ex_val mp_sync_graph u8 = u1 ∧ ex_val mp_sync_graph u10 = u1"
			'(iani (ax_mp mpsg_e8 le_event_val) (ax_mp mpsg_e16 le_event_val)))
		(theorem F pub mp_sync_allowed () #"raw_consistent mp_sync_graph ∧ ¬ raw_ub mp_sync_graph" 'mpsg_allowed)
		(theorem F pub mp_sync_graph_is_set () #"is_set mp_sync_graph" 'mpsg_set)))
