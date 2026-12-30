(define-library (model memory litmus mp)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model memory raw raw) F) model/memory/raw/raw:)
		(prefix (only (model memory exec finite_graph) F) model/memory/exec/finite_graph:)
		(prefix (only (model memory litmus graph) F) model/memory/litmus/graph:)
		(only (model memory litmus graph) litmus-plain litmus-related))
	(export F)
	(begin
		(define F (unit "model/memory/litmus/mp"))
		(import-unit F model/memory/raw/raw:F)
		(import-unit F model/memory/exec/finite_graph:F)
		(import-unit F model/memory/litmus/graph:F)
		(def F pub mp_events () class
			#"put_event (put_event (put_event (put_event (put_event (put_event empty_class mz tid_init kind_write mz ord_rlx mz) u1 tid_init kind_write u1 ord_rlx mz) u2 u1 kind_write mz ord_rlx u1) u4 u1 kind_write u1 ord_rlx u1) u8 u2 kind_read u1 ord_rlx u1) u10 u2 kind_read mz ord_rlx mz")
		(def F pub mp_po () class
			#"put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po mp_events mz u2) mz u4) mz u8) mz u10) u1 u2) u1 u4) u1 u8) u1 u10) u2 u4) u8 u10")
		(def F pub mp_graph () class #"put_mo (put_mo (put_rf (put_rf mp_po u4 u8) mz u10) mz u2) u1 u4")
		# The graph for `litmus-plain`: the events with their thread, kind, location and value, then `po`, `rf` and `mo`
		(define mp
			'("mp_graph" "mpg"
				((0 0 w 0 0) (1 0 w 1 0) (2 1 w 0 1) (4 1 w 1 1) (8 2 r 1 1) (16 2 r 0 0))
				((0 2) (0 4) (0 8) (0 16) (1 2) (1 4) (1 8) (1 16) (2 4) (8 16))
				((4 8) (0 16))
				((0 2) (1 4))))
		(define F (litmus-plain F mp))
		(theorem F pub mp_shape ()
			#"(related (ex_po mp_graph) u2 u4 ∧ related (ex_po mp_graph) u8 u10) ∧ (related (ex_rf mp_graph) u4 u8 ∧ related (ex_rf mp_graph) mz u10)"
			`(iani (iani ,(litmus-related mp 'po 2 4) ,(litmus-related mp 'po 8 16)) (iani ,(litmus-related mp 'rf 4 8) ,(litmus-related mp 'rf 0 16))))
		(theorem F pub mp_reads () #"ex_val mp_graph u8 = u1 ∧ ex_val mp_graph u10 = mz"
			'(iani (ax_mp mpg_e8 lg_event_val) (ax_mp mpg_e16 lg_event_val)))
		(theorem F pub mp_allowed () #"raw_consistent mp_graph ∧ ¬ raw_ub mp_graph" 'mpg_allowed)
		(theorem F pub mp_graph_is_set () #"is_set mp_graph" 'mpg_set)))
