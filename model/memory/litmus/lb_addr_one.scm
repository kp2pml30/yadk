(define-library (model memory litmus lb_addr_one)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model memory raw raw) F) model/memory/raw/raw:)
		(prefix (only (model memory exec finite_graph) F) model/memory/exec/finite_graph:)
		(prefix (only (model memory litmus eval) F) model/memory/litmus/eval:)
		(only (model memory litmus eval) litmus-graph litmus-related))
	(export F)
	(begin
		(define F (unit "model/memory/litmus/lb_addr_one"))
		(import-unit F model/memory/raw/raw:F)
		(import-unit F model/memory/exec/finite_graph:F)
		(import-unit F model/memory/litmus/eval:F)
		(def F pub lb_addr_one_events () class
			#"put_node (put_node (put_node (put_node (put_node (put_node empty_class mz tid_init kind_write mz ord_rlx mz excl_no) u1 tid_init kind_write u1 ord_rlx mz excl_no) u2 u1 kind_read mz ord_rlx u1 excl_no) u4 u1 kind_write u1 ord_rlx u1 excl_no) u8 u2 kind_read u1 ord_rlx u1 excl_no) u10 u2 kind_write mz ord_rlx u1 excl_no")
		(def F pub lb_addr_one_po () class
			#"put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po lb_addr_one_events mz u2) mz u4) mz u8) mz u10) u1 u2) u1 u4) u1 u8) u1 u10) u2 u4) u8 u10")
		(def F pub lb_addr_one_graph () class #"put_addr (put_mo (put_mo (put_rf (put_rf lb_addr_one_po u10 u2) u4 u8) mz u10) u1 u4) u2 u4")
		# The graph for `litmus-graph`: the events with their thread, kind, location and value, then `po`, `rf`, `mo`, `rmw`,
		# which is empty, the data dependencies, empty too, those of the address, and those of control, empty
		(define lb-addr-one
			'("lb_addr_one_graph" "lbag"
				((0 0 w 0 0) (1 0 w 1 0) (2 1 r 0 1) (4 1 w 1 1) (8 2 r 1 1) (16 2 w 0 1))
				((0 2) (0 4) (0 8) (0 16) (1 2) (1 4) (1 8) (1 16) (2 4) (8 16))
				((16 2) (4 8))
				((0 16) (1 4))
				()
				()
				((2 4))
				()))
		(define F (litmus-graph F lb-addr-one))
		(theorem F pub lb_addr_one_shape ()
			#"(related (imm_addr lb_addr_one_graph) u2 u4 ∧ related (ex_rf lb_addr_one_graph) u10 u2) ∧ (related (ex_po lb_addr_one_graph) u8 u10 ∧ related (ex_rf lb_addr_one_graph) u4 u8)"
			`(iani (iani ,(litmus-related lb-addr-one 'addr 2 4) ,(litmus-related lb-addr-one 'rf 16 2))
				(iani ,(litmus-related lb-addr-one 'po 8 16) ,(litmus-related lb-addr-one 'rf 4 8))))
		(theorem F pub lb_addr_one_deps ()
			#"imm_addr lb_addr_one_graph = adjoin_class empty_class (pair u2 u4) ∧ ((imm_data lb_addr_one_graph = empty_class ∧ imm_ctrl lb_addr_one_graph = empty_class) ∧ imm_casdep lb_addr_one_graph = empty_class)"
			'(iani lbag_f12 (iani (iani lbag_f11 lbag_f13) lbag_f14)))
		(theorem F pub lb_addr_one_reads_one () #"ex_val lb_addr_one_graph u2 = u1 ∧ ex_val lb_addr_one_graph u8 = u1"
			'(iani (ax_mp lbag_e2 le_event_val) (ax_mp lbag_e8 le_event_val)))
		(theorem F pub lb_addr_one_allowed () #"raw_consistent lb_addr_one_graph ∧ ¬ raw_ub lb_addr_one_graph" 'lbag_allowed)
		(theorem F pub lb_addr_one_graph_is_set () #"is_set lb_addr_one_graph" 'lbag_set)))
