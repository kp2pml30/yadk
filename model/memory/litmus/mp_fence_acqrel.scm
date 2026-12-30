(define-library (model memory litmus mp_fence_acqrel)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model memory raw raw) F) model/memory/raw/raw:)
		(prefix (only (model memory exec finite_graph) F) model/memory/exec/finite_graph:)
		(prefix (only (model memory litmus eval) F) model/memory/litmus/eval:)
		(only (model memory litmus eval) litmus-graph litmus-related))
	(export F)
	(begin
		(define F (unit "model/memory/litmus/mp_fence_acqrel"))
		(import-unit F model/memory/raw/raw:F)
		(import-unit F model/memory/exec/finite_graph:F)
		(import-unit F model/memory/litmus/eval:F)
		(def F pub mp_fence_acqrel_events () class
			#"put_node (put_node (put_node (put_node (put_node (put_node (put_node (put_node empty_class mz tid_init kind_write mz ord_rlx mz excl_no) u1 tid_init kind_write u1 ord_rlx mz excl_no) u2 u1 kind_write mz ord_na u1 excl_no) u4 u1 kind_fence mz ord_rel mz excl_no) u8 u1 kind_write u1 ord_rlx u1 excl_no) u10 u2 kind_read u1 ord_rlx u1 excl_no) u20 u2 kind_fence mz ord_acqrel mz excl_no) u40 u2 kind_read mz ord_na u1 excl_no")
		(def F pub mp_fence_acqrel_po () class
			#"put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po mp_fence_acqrel_events mz u2) mz u4) mz u8) mz u10) mz u20) mz u40) u1 u2) u1 u4) u1 u8) u1 u10) u1 u20) u1 u40) u2 u4) u2 u8) u4 u8) u10 u20) u10 u40) u20 u40")
		(def F pub mp_fence_acqrel_graph () class #"put_mo (put_mo (put_rf (put_rf mp_fence_acqrel_po u8 u10) u2 u40) mz u2) u1 u8")
		# The graph for `litmus-graph`: the events with their thread, kind, location, value and order, a fence with a location
		# and a value that mean nothing, then `po`, `rf`, `mo`, and `rmw` and the 3 dependencies, all 4 empty
		(define mp-fence-acqrel
			'("mp_fence_acqrel_graph" "mpfag"
				((0 0 w 0 0) (1 0 w 1 0) (2 1 w 0 1 na) (4 1 f 0 0 rel) (8 1 w 1 1) (16 2 r 1 1) (32 2 f 0 0 acqrel) (64 2 r 0 1 na))
				((0 2) (0 4) (0 8) (0 16) (0 32) (0 64) (1 2) (1 4) (1 8) (1 16) (1 32) (1 64) (2 4) (2 8) (4 8) (16 32) (16 64) (32 64))
				((8 16) (2 64))
				((0 2) (1 8))
				() () () ()))
		(define F (litmus-graph F mp-fence-acqrel))
		(theorem F pub mp_fence_acqrel_shape ()
			#"((related (ex_po mp_fence_acqrel_graph) u2 u4 ∧ related (ex_po mp_fence_acqrel_graph) u4 u8) ∧ related (ex_rf mp_fence_acqrel_graph) u8 u10) ∧ ((related (ex_po mp_fence_acqrel_graph) u10 u20 ∧ related (ex_po mp_fence_acqrel_graph) u20 u40) ∧ related (ex_rf mp_fence_acqrel_graph) u2 u40)"
			`(iani
				(iani (iani ,(litmus-related mp-fence-acqrel 'po 2 4) ,(litmus-related mp-fence-acqrel 'po 4 8)) ,(litmus-related mp-fence-acqrel 'rf 8 16))
				(iani (iani ,(litmus-related mp-fence-acqrel 'po 16 32) ,(litmus-related mp-fence-acqrel 'po 32 64)) ,(litmus-related mp-fence-acqrel 'rf 2 64))))
		(theorem F pub mp_fence_acqrel_orders ()
			#"(ex_ord mp_fence_acqrel_graph u2 = ord_na ∧ ex_ord mp_fence_acqrel_graph u8 = ord_rlx) ∧ (ex_ord mp_fence_acqrel_graph u10 = ord_rlx ∧ ex_ord mp_fence_acqrel_graph u40 = ord_na)"
			'(iani (iani (ax_mp mpfag_e2 le_event_ord) (ax_mp mpfag_e8 le_event_ord)) (iani (ax_mp mpfag_e16 le_event_ord) (ax_mp mpfag_e64 le_event_ord))))
		(theorem F pub mp_fence_acqrel_fences ()
			#"(ex_kind mp_fence_acqrel_graph u4 = kind_fence ∧ ex_ord mp_fence_acqrel_graph u4 = ord_rel) ∧ (ex_kind mp_fence_acqrel_graph u20 = kind_fence ∧ ex_ord mp_fence_acqrel_graph u20 = ord_acqrel)"
			'(iani (iani (ax_mp mpfag_e4 le_event_kind) (ax_mp mpfag_e4 le_event_ord)) (iani (ax_mp mpfag_e32 le_event_kind) (ax_mp mpfag_e32 le_event_ord))))
		(theorem F pub mp_fence_acqrel_threads () #"ex_tid mp_fence_acqrel_graph u2 = u1 ∧ ex_tid mp_fence_acqrel_graph u40 = u2"
			'(iani (ax_mp mpfag_e2 le_event_tid) (ax_mp mpfag_e64 le_event_tid)))
		(theorem F pub mp_fence_acqrel_reads_one () #"ex_val mp_fence_acqrel_graph u10 = u1 ∧ ex_val mp_fence_acqrel_graph u40 = u1"
			'(iani (ax_mp mpfag_e16 le_event_val) (ax_mp mpfag_e64 le_event_val)))
		(theorem F pub mp_fence_acqrel_allowed () #"raw_consistent mp_fence_acqrel_graph ∧ ¬ raw_ub mp_fence_acqrel_graph" 'mpfag_allowed)
		(theorem F pub mp_fence_acqrel_graph_is_set () #"is_set mp_fence_acqrel_graph" 'mpfag_set)))
