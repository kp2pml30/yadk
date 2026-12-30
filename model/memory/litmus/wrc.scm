(define-library (model memory litmus wrc)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model memory raw raw) F) model/memory/raw/raw:)
		(prefix (only (model memory exec finite_graph) F) model/memory/exec/finite_graph:)
		(prefix (only (model memory litmus eval) F) model/memory/litmus/eval:)
		(only (model memory litmus eval) litmus-graph litmus-related))
	(export F)
	(begin
		(define F (unit "model/memory/litmus/wrc"))
		(import-unit F model/memory/raw/raw:F)
		(import-unit F model/memory/exec/finite_graph:F)
		(import-unit F model/memory/litmus/eval:F)
		(def F pub wrc_events () class
			#"put_node (put_node (put_node (put_node (put_node (put_node (put_node empty_class mz tid_init kind_write mz ord_rlx mz excl_no) u1 tid_init kind_write u1 ord_rlx mz excl_no) u2 u1 kind_write mz ord_rlx u1 excl_no) u4 u2 kind_read mz ord_rlx u1 excl_no) u8 u2 kind_write u1 ord_rlx u1 excl_no) u10 u4 kind_read u1 ord_rlx u1 excl_no) u20 u4 kind_read mz ord_rlx mz excl_no")
		(def F pub wrc_po () class
			#"put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po wrc_events mz u2) mz u4) mz u8) mz u10) mz u20) u1 u2) u1 u4) u1 u8) u1 u10) u1 u20) u4 u8) u10 u20")
		(def F pub wrc_graph () class #"put_data (put_mo (put_mo (put_rf (put_rf (put_rf wrc_po u2 u4) u8 u10) mz u20) mz u2) u1 u8) u4 u8")
		# The graph for `litmus-graph`: the events with their thread, kind, location and value, then `po`, `rf`, `mo`, `rmw`,
		# which is empty, the data dependencies, and the 2 other kinds of them, empty
		(define wrc
			'("wrc_graph" "wrcg"
				((0 0 w 0 0) (1 0 w 1 0) (2 1 w 0 1) (4 2 r 0 1) (8 2 w 1 1) (16 4 r 1 1) (32 4 r 0 0))
				((0 2) (0 4) (0 8) (0 16) (0 32) (1 2) (1 4) (1 8) (1 16) (1 32) (4 8) (16 32))
				((2 4) (8 16) (0 32))
				((0 2) (1 8))
				()
				((4 8))
				() ()))
		(define F (litmus-graph F wrc))
		(theorem F pub wrc_shape ()
			#"(related (ex_rf wrc_graph) u2 u4 ∧ (related (imm_data wrc_graph) u4 u8 ∧ related (ex_rf wrc_graph) u8 u10)) ∧ (related (ex_po wrc_graph) u10 u20 ∧ (related (ex_rf wrc_graph) mz u20 ∧ related (ex_mo wrc_graph) mz u2))"
			`(iani (iani ,(litmus-related wrc 'rf 2 4) (iani ,(litmus-related wrc 'data 4 8) ,(litmus-related wrc 'rf 8 16)))
				(iani ,(litmus-related wrc 'po 16 32) (iani ,(litmus-related wrc 'rf 0 32) ,(litmus-related wrc 'mo 0 2)))))
		(theorem F pub wrc_deps ()
			#"imm_data wrc_graph = adjoin_class empty_class (pair u4 u8) ∧ ((imm_addr wrc_graph = empty_class ∧ imm_ctrl wrc_graph = empty_class) ∧ imm_casdep wrc_graph = empty_class)"
			'(iani wrcg_f11 (iani (iani wrcg_f12 wrcg_f13) wrcg_f14)))
		(theorem F pub wrc_threads () #"(ex_tid wrc_graph u2 = u1 ∧ ex_tid wrc_graph u4 = u2) ∧ ex_tid wrc_graph u10 = u4"
			'(iani (iani (ax_mp wrcg_e2 le_event_tid) (ax_mp wrcg_e4 le_event_tid)) (ax_mp wrcg_e16 le_event_tid)))
		(theorem F pub wrc_reads () #"(ex_val wrc_graph u4 = u1 ∧ ex_val wrc_graph u10 = u1) ∧ ex_val wrc_graph u20 = mz"
			'(iani (iani (ax_mp wrcg_e4 le_event_val) (ax_mp wrcg_e16 le_event_val)) (ax_mp wrcg_e32 le_event_val)))
		(theorem F pub wrc_allowed () #"raw_consistent wrc_graph ∧ ¬ raw_ub wrc_graph" 'wrcg_allowed)
		(theorem F pub wrc_graph_is_set () #"is_set wrc_graph" 'wrcg_set)))
