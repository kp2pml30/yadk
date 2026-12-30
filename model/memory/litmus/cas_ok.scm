(define-library (model memory litmus cas_ok)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model memory raw raw) F) model/memory/raw/raw:)
		(prefix (only (model memory exec finite_graph) F) model/memory/exec/finite_graph:)
		(prefix (only (model memory litmus eval) F) model/memory/litmus/eval:)
		(only (model memory litmus eval) litmus-graph litmus-related))
	(export F)
	(begin
		(define F (unit "model/memory/litmus/cas_ok"))
		(import-unit F model/memory/raw/raw:F)
		(import-unit F model/memory/exec/finite_graph:F)
		(import-unit F model/memory/litmus/eval:F)
		(def F pub cas_ok_events () class
			#"put_node (put_node (put_node (put_node empty_class mz tid_init kind_write mz ord_rlx mz excl_no) u2 u1 kind_read mz ord_rlx mz excl_yes) u4 u1 kind_write mz ord_rlx u1 excl_yes) u8 u1 kind_read mz ord_rlx u1 excl_no")
		(def F pub cas_ok_po () class #"put_po (put_po (put_po (put_po (put_po (put_po cas_ok_events mz u2) mz u4) mz u8) u2 u4) u2 u8) u4 u8")
		(def F pub cas_ok_graph () class #"put_rmw (put_mo (put_rf (put_rf cas_ok_po mz u2) u4 u8) mz u4) u2 u4")
		# The graph for `litmus-graph`: the events with their thread, kind, location, value, order and `x` if exclusive, then
		# `po`, `rf`, `mo`, `rmw`, and the 3 dependencies, all empty
		(define cas-ok
			'("cas_ok_graph" "casg"
				((0 0 w 0 0) (2 1 r 0 0 rlx x) (4 1 w 0 1 rlx x) (8 1 r 0 1))
				((0 2) (0 4) (0 8) (2 4) (2 8) (4 8))
				((0 2) (4 8))
				((0 4))
				((2 4))
				() () ()))
		(define F (litmus-graph F cas-ok))
		(theorem F pub cas_ok_shape ()
			#"(related (ex_rmw cas_ok_graph) u2 u4 ∧ related (ex_rf cas_ok_graph) mz u2) ∧ (related (ex_po cas_ok_graph) u4 u8 ∧ related (ex_rf cas_ok_graph) u4 u8)"
			`(iani (iani ,(litmus-related cas-ok 'rmw 2 4) ,(litmus-related cas-ok 'rf 0 2))
				(iani ,(litmus-related cas-ok 'po 4 8) ,(litmus-related cas-ok 'rf 4 8))))
		(theorem F pub cas_ok_exclusive () #"ex_excl cas_ok_graph u2 = excl_yes ∧ ex_excl cas_ok_graph u4 = excl_yes"
			'(iani (ax_mp casg_e2 le_event_excl) (ax_mp casg_e4 le_event_excl)))
		(theorem F pub cas_ok_values () #"(ex_val cas_ok_graph u2 = mz ∧ ex_val cas_ok_graph u4 = u1) ∧ ex_val cas_ok_graph u8 = u1"
			'(iani (iani (ax_mp casg_e2 le_event_val) (ax_mp casg_e4 le_event_val)) (ax_mp casg_e8 le_event_val)))
		(theorem F pub cas_ok_allowed () #"raw_consistent cas_ok_graph ∧ ¬ raw_ub cas_ok_graph" 'casg_allowed)
		(theorem F pub cas_ok_graph_is_set () #"is_set cas_ok_graph" 'casg_set)))
