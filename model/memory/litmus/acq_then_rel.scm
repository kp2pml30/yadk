(define-library (model memory litmus acq_then_rel)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model memory raw raw) F) model/memory/raw/raw:)
		(prefix (only (model memory exec finite_graph) F) model/memory/exec/finite_graph:)
		(prefix (only (model memory litmus eval) F) model/memory/litmus/eval:)
		(only (model memory litmus eval) litmus-graph litmus-related))
	(export F)
	(begin
		(define F (unit "model/memory/litmus/acq_then_rel"))
		(import-unit F model/memory/raw/raw:F)
		(import-unit F model/memory/exec/finite_graph:F)
		(import-unit F model/memory/litmus/eval:F)
		(def F pub acq_then_rel_events () class
			#"put_node (put_node (put_node (put_node (put_node (put_node empty_class mz tid_init kind_write mz ord_rlx mz excl_no) u1 tid_init kind_write u1 ord_rlx mz excl_no) u2 u1 kind_read mz ord_acq u1 excl_no) u4 u1 kind_write u1 ord_rel u1 excl_no) u8 u2 kind_write mz ord_rel u1 excl_no) u10 u2 kind_read u1 ord_acq u1 excl_no")
		(def F pub acq_then_rel_po () class
			#"put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po acq_then_rel_events mz u2) mz u4) mz u8) mz u10) u1 u2) u1 u4) u1 u8) u1 u10) u2 u4) u8 u10")
		(def F pub acq_then_rel_graph () class #"put_mo (put_mo (put_rf (put_rf acq_then_rel_po u8 u2) u4 u10) mz u8) u1 u4")
		# The graph for `litmus-graph`: the events with their thread, kind, location, value and order, then `po`, `rf`, `mo`,
		# and `rmw` and the 3 dependencies, all 4 empty
		(define acq-then-rel
			'("acq_then_rel_graph" "atrg"
				((0 0 w 0 0) (1 0 w 1 0) (2 1 r 0 1 acq) (4 1 w 1 1 rel) (8 2 w 0 1 rel) (16 2 r 1 1 acq))
				((0 2) (0 4) (0 8) (0 16) (1 2) (1 4) (1 8) (1 16) (2 4) (8 16))
				((8 2) (4 16))
				((0 8) (1 4))
				() () () ()))
		(define F (litmus-graph F acq-then-rel))
		(theorem F pub acq_then_rel_shape ()
			#"(related (ex_rf acq_then_rel_graph) u8 u2 ∧ related (ex_po acq_then_rel_graph) u2 u4) ∧ (related (ex_rf acq_then_rel_graph) u4 u10 ∧ related (ex_po acq_then_rel_graph) u8 u10)"
			`(iani (iani ,(litmus-related acq-then-rel 'rf 8 2) ,(litmus-related acq-then-rel 'po 2 4))
				(iani ,(litmus-related acq-then-rel 'rf 4 16) ,(litmus-related acq-then-rel 'po 8 16))))
		(theorem F pub acq_then_rel_orders ()
			#"(ex_ord acq_then_rel_graph u2 = ord_acq ∧ ex_ord acq_then_rel_graph u4 = ord_rel) ∧ (ex_ord acq_then_rel_graph u8 = ord_rel ∧ ex_ord acq_then_rel_graph u10 = ord_acq)"
			'(iani (iani (ax_mp atrg_e2 le_event_ord) (ax_mp atrg_e4 le_event_ord)) (iani (ax_mp atrg_e8 le_event_ord) (ax_mp atrg_e16 le_event_ord))))
		(theorem F pub acq_then_rel_threads () #"ex_tid acq_then_rel_graph u2 = u1 ∧ ex_tid acq_then_rel_graph u8 = u2"
			'(iani (ax_mp atrg_e2 le_event_tid) (ax_mp atrg_e8 le_event_tid)))
		(theorem F pub acq_then_rel_reads_one () #"ex_val acq_then_rel_graph u2 = u1 ∧ ex_val acq_then_rel_graph u10 = u1"
			'(iani (ax_mp atrg_e2 le_event_val) (ax_mp atrg_e16 le_event_val)))
		(theorem F pub acq_then_rel_allowed () #"raw_consistent acq_then_rel_graph ∧ ¬ raw_ub acq_then_rel_graph" 'atrg_allowed)
		(theorem F pub acq_then_rel_graph_is_set () #"is_set acq_then_rel_graph" 'atrg_set)))
