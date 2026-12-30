(define-library (model memory litmus publish_ok)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model memory raw raw) F) model/memory/raw/raw:)
		(prefix (only (model memory exec finite_graph) F) model/memory/exec/finite_graph:)
		(prefix (only (model memory litmus eval) F) model/memory/litmus/eval:)
		(only (model memory litmus eval) litmus-graph litmus-related))
	(export F)
	(begin
		(define F (unit "model/memory/litmus/publish_ok"))
		(import-unit F model/memory/raw/raw:F)
		(import-unit F model/memory/exec/finite_graph:F)
		(import-unit F model/memory/litmus/eval:F)
		(def F pub publish_ok_events () class
			#"put_node (put_node (put_node (put_node (put_node (put_node empty_class mz tid_init kind_write mz ord_rlx mz excl_no) u1 tid_init kind_write u1 ord_rlx mz excl_no) u2 u1 kind_write mz ord_rlx u1 excl_no) u4 u1 kind_write u1 ord_rel u1 excl_no) u8 u2 kind_read u1 ord_rlx u1 excl_no) u10 u2 kind_read mz ord_rlx u1 excl_no")
		(def F pub publish_ok_po () class
			#"put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po publish_ok_events mz u2) mz u4) mz u8) mz u10) u1 u2) u1 u4) u1 u8) u1 u10) u2 u4) u8 u10")
		(def F pub publish_ok_graph () class #"put_addr (put_mo (put_mo (put_rf (put_rf publish_ok_po u4 u8) u2 u10) mz u2) u1 u4) u8 u10")
		# The graph for `litmus-graph`: the events with their thread, kind, location, value and order, then `po`, `rf`, `mo`,
		# `rmw`, which is empty, the data dependencies, empty too, those of the address, and those of control, empty
		(define publish-ok
			'("publish_ok_graph" "pubg"
				((0 0 w 0 0) (1 0 w 1 0) (2 1 w 0 1) (4 1 w 1 1 rel) (8 2 r 1 1) (16 2 r 0 1))
				((0 2) (0 4) (0 8) (0 16) (1 2) (1 4) (1 8) (1 16) (2 4) (8 16))
				((4 8) (2 16))
				((0 2) (1 4))
				()
				()
				((8 16))
				()))
		(define F (litmus-graph F publish-ok))
		(theorem F pub publish_ok_shape ()
			#"(related (ex_po publish_ok_graph) u2 u4 ∧ related (ex_rf publish_ok_graph) u4 u8) ∧ (related (imm_addr publish_ok_graph) u8 u10 ∧ related (ex_rf publish_ok_graph) u2 u10)"
			`(iani (iani ,(litmus-related publish-ok 'po 2 4) ,(litmus-related publish-ok 'rf 4 8))
				(iani ,(litmus-related publish-ok 'addr 8 16) ,(litmus-related publish-ok 'rf 2 16))))
		(theorem F pub publish_ok_orders ()
			#"(ex_ord publish_ok_graph u2 = ord_rlx ∧ ex_ord publish_ok_graph u4 = ord_rel) ∧ (ex_ord publish_ok_graph u8 = ord_rlx ∧ ex_ord publish_ok_graph u10 = ord_rlx)"
			'(iani (iani (ax_mp pubg_e2 le_event_ord) (ax_mp pubg_e4 le_event_ord)) (iani (ax_mp pubg_e8 le_event_ord) (ax_mp pubg_e16 le_event_ord))))
		(theorem F pub publish_ok_reads_one () #"ex_val publish_ok_graph u8 = u1 ∧ ex_val publish_ok_graph u10 = u1"
			'(iani (ax_mp pubg_e8 le_event_val) (ax_mp pubg_e16 le_event_val)))
		(theorem F pub publish_ok_allowed () #"raw_consistent publish_ok_graph ∧ ¬ raw_ub publish_ok_graph" 'pubg_allowed)
		(theorem F pub publish_ok_graph_is_set () #"is_set publish_ok_graph" 'pubg_set)))
