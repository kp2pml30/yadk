(define-library (model memory litmus race)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model memory raw raw) F) model/memory/raw/raw:)
		(prefix (only (model memory exec finite_graph) F) model/memory/exec/finite_graph:)
		(prefix (only (model memory litmus eval) F) model/memory/litmus/eval:)
		(only (model memory litmus eval) litmus-graph litmus-related))
	(export F)
	(begin
		(define F (unit "model/memory/litmus/race"))
		(import-unit F model/memory/raw/raw:F)
		(import-unit F model/memory/exec/finite_graph:F)
		(import-unit F model/memory/litmus/eval:F)
		(def F pub race_events () class
			#"put_node (put_node (put_node (put_node (put_node (put_node empty_class mz tid_init kind_write mz ord_rlx mz excl_no) u1 tid_init kind_write u1 ord_rlx mz excl_no) u2 u1 kind_write mz ord_na u1 excl_no) u4 u1 kind_write u1 ord_rlx u1 excl_no) u8 u2 kind_read u1 ord_rlx u1 excl_no) u10 u2 kind_read mz ord_na u1 excl_no")
		(def F pub race_po () class
			#"put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po race_events mz u2) mz u4) mz u8) mz u10) u1 u2) u1 u4) u1 u8) u1 u10) u2 u4) u8 u10")
		(def F pub race_graph () class #"put_mo (put_mo (put_rf (put_rf race_po u4 u8) u2 u10) mz u2) u1 u4")
		# The graph for `litmus-graph`: the events with their thread, kind, location, value and order, then `po`, `rf`, `mo`,
		# and `rmw` and the 3 dependencies, all 4 empty
		(define race
			'("race_graph" "raceg"
				((0 0 w 0 0) (1 0 w 1 0) (2 1 w 0 1 na) (4 1 w 1 1) (8 2 r 1 1) (16 2 r 0 1 na))
				((0 2) (0 4) (0 8) (0 16) (1 2) (1 4) (1 8) (1 16) (2 4) (8 16))
				((4 8) (2 16))
				((0 2) (1 4))
				() () () ()))
		(define F (litmus-graph F race))
		(theorem F pub race_shape ()
			#"(related (ex_po race_graph) u2 u4 ∧ related (ex_rf race_graph) u4 u8) ∧ (related (ex_po race_graph) u8 u10 ∧ related (ex_rf race_graph) u2 u10)"
			`(iani (iani ,(litmus-related race 'po 2 4) ,(litmus-related race 'rf 4 8))
				(iani ,(litmus-related race 'po 8 16) ,(litmus-related race 'rf 2 16))))
		(theorem F pub race_orders ()
			#"(ex_ord race_graph u2 = ord_na ∧ ex_ord race_graph u4 = ord_rlx) ∧ (ex_ord race_graph u8 = ord_rlx ∧ ex_ord race_graph u10 = ord_na)"
			'(iani (iani (ax_mp raceg_e2 le_event_ord) (ax_mp raceg_e4 le_event_ord)) (iani (ax_mp raceg_e8 le_event_ord) (ax_mp raceg_e16 le_event_ord))))
		(theorem F pub race_threads () #"ex_tid race_graph u2 = u1 ∧ ex_tid race_graph u10 = u2"
			'(iani (ax_mp raceg_e2 le_event_tid) (ax_mp raceg_e16 le_event_tid)))
		(theorem F pub race_unordered () #"¬ related (imm_hb race_graph) u2 u10 ∧ ¬ related (imm_hb race_graph) u10 u2" 'raceg_unordered)
		(theorem F pub race_reads_one () #"ex_val race_graph u8 = u1 ∧ ex_val race_graph u10 = u1"
			'(iani (ax_mp raceg_e8 le_event_val) (ax_mp raceg_e16 le_event_val)))
		(theorem F pub race_ub () #"raw_ub race_graph" 'raceg_ub)
		(theorem F pub race_graph_is_set () #"is_set race_graph" 'raceg_set)))
