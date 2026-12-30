(define-library (model memory litmus iriw)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model memory raw raw) F) model/memory/raw/raw:)
		(prefix (only (model memory exec finite_graph) F) model/memory/exec/finite_graph:)
		(prefix (only (model memory litmus graph) F) model/memory/litmus/graph:)
		(only (model memory litmus graph) litmus-plain litmus-related))
	(export F)
	(begin
		(define F (unit "model/memory/litmus/iriw"))
		(import-unit F model/memory/raw/raw:F)
		(import-unit F model/memory/exec/finite_graph:F)
		(import-unit F model/memory/litmus/graph:F)
		(def F pub iriw_events () class
			#"put_event (put_event (put_event (put_event (put_event (put_event (put_event (put_event empty_class mz tid_init kind_write mz ord_rlx mz) u1 tid_init kind_write u1 ord_rlx mz) u2 u1 kind_write mz ord_rlx u1) u4 u2 kind_write u1 ord_rlx u1) u8 u4 kind_read mz ord_rlx u1) u10 u4 kind_read u1 ord_rlx mz) u20 u8 kind_read u1 ord_rlx u1) u40 u8 kind_read mz ord_rlx mz")
		(def F pub iriw_po () class
			#"put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po iriw_events mz u2) mz u4) mz u8) mz u10) mz u20) mz u40) u1 u2) u1 u4) u1 u8) u1 u10) u1 u20) u1 u40) u8 u10) u20 u40")
		(def F pub iriw_graph () class #"put_mo (put_mo (put_rf (put_rf (put_rf (put_rf iriw_po u2 u8) u1 u10) u4 u20) mz u40) mz u2) u1 u4")
		# The graph for `litmus-plain`: the events with their thread, kind, location and value, then `po`, `rf` and `mo`
		(define iriw
			'("iriw_graph" "iriwg"
				((0 0 w 0 0) (1 0 w 1 0) (2 1 w 0 1) (4 2 w 1 1) (8 4 r 0 1) (16 4 r 1 0) (32 8 r 1 1) (64 8 r 0 0))
				((0 2) (0 4) (0 8) (0 16) (0 32) (0 64) (1 2) (1 4) (1 8) (1 16) (1 32) (1 64) (8 16) (32 64))
				((2 8) (1 16) (4 32) (0 64))
				((0 2) (1 4))))
		(define F (litmus-plain F iriw))
		(theorem F pub iriw_shape ()
			#"((related (ex_po iriw_graph) u8 u10 ∧ related (ex_rf iriw_graph) u2 u8) ∧ related (ex_rf iriw_graph) u1 u10) ∧ ((related (ex_po iriw_graph) u20 u40 ∧ related (ex_rf iriw_graph) u4 u20) ∧ related (ex_rf iriw_graph) mz u40)"
			`(iani (iani (iani ,(litmus-related iriw 'po 8 16) ,(litmus-related iriw 'rf 2 8)) ,(litmus-related iriw 'rf 1 16))
				(iani (iani ,(litmus-related iriw 'po 32 64) ,(litmus-related iriw 'rf 4 32)) ,(litmus-related iriw 'rf 0 64))))
		(theorem F pub iriw_reads () #"(ex_val iriw_graph u8 = u1 ∧ ex_val iriw_graph u10 = mz) ∧ (ex_val iriw_graph u20 = u1 ∧ ex_val iriw_graph u40 = mz)"
			'(iani (iani (ax_mp iriwg_e8 lg_event_val) (ax_mp iriwg_e16 lg_event_val)) (iani (ax_mp iriwg_e32 lg_event_val) (ax_mp iriwg_e64 lg_event_val))))
		(theorem F pub iriw_allowed () #"raw_consistent iriw_graph ∧ ¬ raw_ub iriw_graph" 'iriwg_allowed)
		(theorem F pub iriw_graph_is_set () #"is_set iriw_graph" 'iriwg_set)))
