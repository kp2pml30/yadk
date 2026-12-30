(define-library (model memory litmus update_fail)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model memory raw raw) F) model/memory/raw/raw:)
		(prefix (only (model memory exec finite_graph) F) model/memory/exec/finite_graph:)
		(prefix (only (model memory litmus eval) F) model/memory/litmus/eval:)
		(only (model memory litmus eval) litmus-graph litmus-related))
	(export F)
	(begin
		(define F (unit "model/memory/litmus/update_fail"))
		(import-unit F model/memory/raw/raw:F)
		(import-unit F model/memory/exec/finite_graph:F)
		(import-unit F model/memory/litmus/eval:F)
		(def F pub update_fail_events () class
			#"put_node (put_node empty_class mz tid_init kind_write mz ord_rlx mz excl_no) u2 u1 kind_read mz ord_rlx mz excl_yes")
		(def F pub update_fail_po () class #"put_po update_fail_events mz u2")
		(def F pub update_fail_graph () class #"put_rf update_fail_po mz u2")
		# The graph for `litmus-graph`: the events with their thread, kind, location, value, order and `x` if exclusive, then
		# `po`, `rf`, and `mo`, `rmw` and the 3 dependencies, all 5 empty
		(define update-fail
			'("update_fail_graph" "upfg"
				((0 0 w 0 0) (2 1 r 0 0 rlx x))
				((0 2))
				((0 2))
				()
				() () () ()))
		(define F (litmus-graph F update-fail))
		(theorem F pub update_fail_shape () #"related (ex_rf update_fail_graph) mz u2 ∧ ex_rmw update_fail_graph = empty_class"
			`(iani ,(litmus-related update-fail 'rf 0 2) upfg_f9))
		(theorem F pub update_fail_exclusive () #"ex_excl update_fail_graph u2 = excl_yes" '(ax_mp upfg_e2 le_event_excl))
		(theorem F pub update_fail_reads_zero () #"ex_val update_fail_graph u2 = mz" '(ax_mp upfg_e2 le_event_val))
		(theorem F pub update_fail_allowed () #"raw_consistent update_fail_graph ∧ ¬ raw_ub update_fail_graph" 'upfg_allowed)
		(theorem F pub update_fail_graph_is_set () #"is_set update_fail_graph" 'upfg_set)))
