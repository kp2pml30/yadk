(define-library (model memory litmus w22)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model memory raw raw) F) model/memory/raw/raw:)
		(prefix (only (model memory exec finite_graph) F) model/memory/exec/finite_graph:)
		(prefix (only (model memory litmus graph) F) model/memory/litmus/graph:)
		(only (model memory litmus graph) litmus-plain litmus-related))
	(export F)
	(begin
		(define F (unit "model/memory/litmus/w22"))
		(import-unit F model/memory/raw/raw:F)
		(import-unit F model/memory/exec/finite_graph:F)
		(import-unit F model/memory/litmus/graph:F)
		(def F pub w22_events () class
			#"put_event (put_event (put_event (put_event (put_event (put_event empty_class mz tid_init kind_write mz ord_rlx mz) u1 tid_init kind_write u1 ord_rlx mz) u2 u1 kind_write mz ord_rlx u1) u4 u1 kind_write u1 ord_rlx u2) u8 u2 kind_write u1 ord_rlx u1) u10 u2 kind_write mz ord_rlx u2")
		(def F pub w22_po () class
			#"put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po w22_events mz u2) mz u4) mz u8) mz u10) u1 u2) u1 u4) u1 u8) u1 u10) u2 u4) u8 u10")
		(def F pub w22_graph () class #"put_mo (put_mo (put_mo (put_mo (put_mo (put_mo w22_po mz u10) u10 u2) mz u2) u1 u4) u4 u8) u1 u8")
		# The graph for `litmus-plain`: the events with their thread, kind, location and value, then `po`, `rf` and `mo`
		(define w22
			'("w22_graph" "w22g"
				((0 0 w 0 0) (1 0 w 1 0) (2 1 w 0 1) (4 1 w 1 2) (8 2 w 1 1) (16 2 w 0 2))
				((0 2) (0 4) (0 8) (0 16) (1 2) (1 4) (1 8) (1 16) (2 4) (8 16))
				()
				((0 16) (16 2) (0 2) (1 4) (4 8) (1 8))))
		(define F (litmus-plain F w22))
		(theorem F pub w22_shape ()
			#"(related (ex_po w22_graph) u2 u4 ∧ related (ex_mo w22_graph) u4 u8) ∧ (related (ex_po w22_graph) u8 u10 ∧ related (ex_mo w22_graph) u10 u2)"
			`(iani (iani ,(litmus-related w22 'po 2 4) ,(litmus-related w22 'mo 4 8)) (iani ,(litmus-related w22 'po 8 16) ,(litmus-related w22 'mo 16 2))))
		(theorem F pub w22_writes_one () #"ex_val w22_graph u2 = u1 ∧ ex_val w22_graph u8 = u1"
			'(iani (ax_mp w22g_e2 lg_event_val) (ax_mp w22g_e8 lg_event_val)))
		(theorem F pub w22_allowed () #"raw_consistent w22_graph ∧ ¬ raw_ub w22_graph" 'w22g_allowed)
		(theorem F pub w22_graph_is_set () #"is_set w22_graph" 'w22g_set)))
