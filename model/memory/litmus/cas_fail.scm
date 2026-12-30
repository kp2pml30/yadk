(define-library (model memory litmus cas_fail)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model memory raw raw) F) model/memory/raw/raw:)
		(prefix (only (model memory exec finite_graph) F) model/memory/exec/finite_graph:)
		(prefix (only (model memory litmus eval) F) model/memory/litmus/eval:)
		(only (model memory litmus eval) litmus-graph litmus-related))
	(export F)
	(begin
		(define F (unit "model/memory/litmus/cas_fail"))
		(import-unit F model/memory/raw/raw:F)
		(import-unit F model/memory/exec/finite_graph:F)
		(import-unit F model/memory/litmus/eval:F)
		(def F pub cas_fail_events () class
			#"put_node (put_node (put_node empty_class mz tid_init kind_write mz ord_rlx mz excl_no) u2 u1 kind_write mz ord_rlx u1 excl_no) u4 u2 kind_read mz ord_rlx u1 excl_yes")
		(def F pub cas_fail_po () class #"put_po (put_po cas_fail_events mz u2) mz u4")
		(def F pub cas_fail_graph () class #"put_mo (put_rf cas_fail_po u2 u4) mz u2")
		# The graph for `litmus-graph`: the events with their thread, kind, location, value, order and `x` if exclusive, then
		# `po`, `rf`, `mo`, and `rmw` and the 3 dependencies, all 4 empty
		(define cas-fail
			'("cas_fail_graph" "casfg"
				((0 0 w 0 0) (2 1 w 0 1) (4 2 r 0 1 rlx x))
				((0 2) (0 4))
				((2 4))
				((0 2))
				() () () ()))
		(define F (litmus-graph F cas-fail))
		(theorem F pub cas_fail_shape () #"related (ex_rf cas_fail_graph) u2 u4 ∧ ex_rmw cas_fail_graph = empty_class"
			`(iani ,(litmus-related cas-fail 'rf 2 4) casfg_f9))
		(theorem F pub cas_fail_exclusive () #"ex_excl cas_fail_graph u4 = excl_yes" '(ax_mp casfg_e4 le_event_excl))
		(theorem F pub cas_fail_reads_one () #"ex_val cas_fail_graph u4 = u1" '(ax_mp casfg_e4 le_event_val))
		(theorem F pub cas_fail_allowed () #"raw_consistent cas_fail_graph ∧ ¬ raw_ub cas_fail_graph" 'casfg_allowed)
		(theorem F pub cas_fail_graph_is_set () #"is_set cas_fail_graph" 'casfg_set)))
