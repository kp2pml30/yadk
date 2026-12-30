(define-library (model memory litmus update_ok)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model memory raw raw) F) model/memory/raw/raw:)
		(prefix (only (model memory exec finite_graph) F) model/memory/exec/finite_graph:)
		(prefix (only (model memory litmus eval) F) model/memory/litmus/eval:)
		(only (model memory litmus eval) litmus-graph litmus-related))
	(export F)
	(begin
		(define F (unit "model/memory/litmus/update_ok"))
		(import-unit F model/memory/raw/raw:F)
		(import-unit F model/memory/exec/finite_graph:F)
		(import-unit F model/memory/litmus/eval:F)
		(def F pub update_ok_events () class
			#"put_node (put_node (put_node empty_class mz tid_init kind_write mz ord_rlx mz excl_no) u2 u1 kind_read mz ord_rlx mz excl_yes) u4 u1 kind_write mz ord_rlx u1 excl_yes")
		(def F pub update_ok_po () class #"put_po (put_po (put_po update_ok_events mz u2) mz u4) u2 u4")
		(def F pub update_ok_graph () class #"put_rmw (put_mo (put_rf update_ok_po mz u2) mz u4) u2 u4")
		# The graph for `litmus-graph`: the events with their thread, kind, location, value, order and `x` if exclusive, then
		# `po`, `rf`, `mo`, `rmw`, and the 3 dependencies, all empty
		(define update-ok
			'("update_ok_graph" "upg"
				((0 0 w 0 0) (2 1 r 0 0 rlx x) (4 1 w 0 1 rlx x))
				((0 2) (0 4) (2 4))
				((0 2))
				((0 4))
				((2 4))
				() () ()))
		(define F (litmus-graph F update-ok))
		(theorem F pub update_ok_shape ()
			#"related (ex_rmw update_ok_graph) u2 u4 ∧ (related (ex_rf update_ok_graph) mz u2 ∧ related (ex_mo update_ok_graph) mz u4)"
			`(iani ,(litmus-related update-ok 'rmw 2 4) (iani ,(litmus-related update-ok 'rf 0 2) ,(litmus-related update-ok 'mo 0 4))))
		(theorem F pub update_ok_exclusive () #"ex_excl update_ok_graph u2 = excl_yes ∧ ex_excl update_ok_graph u4 = excl_yes"
			'(iani (ax_mp upg_e2 le_event_excl) (ax_mp upg_e4 le_event_excl)))
		(theorem F pub update_ok_values () #"ex_val update_ok_graph u2 = mz ∧ ex_val update_ok_graph u4 = u1"
			'(iani (ax_mp upg_e2 le_event_val) (ax_mp upg_e4 le_event_val)))
		(theorem F pub update_ok_allowed () #"raw_consistent update_ok_graph ∧ ¬ raw_ub update_ok_graph" 'upg_allowed)
		(theorem F pub update_ok_graph_is_set () #"is_set update_ok_graph" 'upg_set)))
