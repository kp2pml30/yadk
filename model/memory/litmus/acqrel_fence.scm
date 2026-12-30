(define-library (model memory litmus acqrel_fence)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model memory raw raw) F) model/memory/raw/raw:)
		(prefix (only (model memory exec finite_graph) F) model/memory/exec/finite_graph:)
		(prefix (only (model memory litmus eval) F) model/memory/litmus/eval:)
		(only (model memory litmus eval) litmus-graph litmus-related))
	(export F)
	(begin
		(define F (unit "model/memory/litmus/acqrel_fence"))
		(import-unit F model/memory/raw/raw:F)
		(import-unit F model/memory/exec/finite_graph:F)
		(import-unit F model/memory/litmus/eval:F)
		(def F pub acqrel_fence_events () class
			#"put_node (put_node (put_node (put_node (put_node (put_node (put_node empty_class mz tid_init kind_write mz ord_rlx mz excl_no) u1 tid_init kind_write u1 ord_rlx mz excl_no) u2 u1 kind_write mz ord_na u1 excl_no) u4 u1 kind_fence mz ord_acqrel mz excl_no) u8 u1 kind_write u1 ord_rlx u1 excl_no) u10 u2 kind_read u1 ord_acq u1 excl_no) u20 u2 kind_read mz ord_na u1 excl_no")
		(def F pub acqrel_fence_po () class
			#"put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po acqrel_fence_events mz u2) mz u4) mz u8) mz u10) mz u20) u1 u2) u1 u4) u1 u8) u1 u10) u1 u20) u2 u4) u2 u8) u4 u8) u10 u20")
		(def F pub acqrel_fence_graph () class #"put_mo (put_mo (put_rf (put_rf acqrel_fence_po u8 u10) u2 u20) mz u2) u1 u8")
		# The graph for `litmus-graph`: the events with their thread, kind, location, value and order, a fence with a location
		# and a value that mean nothing, then `po`, `rf`, `mo`, and `rmw` and the 3 dependencies, all 4 empty
		(define acqrel-fence
			'("acqrel_fence_graph" "arfg"
				((0 0 w 0 0) (1 0 w 1 0) (2 1 w 0 1 na) (4 1 f 0 0 acqrel) (8 1 w 1 1) (16 2 r 1 1 acq) (32 2 r 0 1 na))
				((0 2) (0 4) (0 8) (0 16) (0 32) (1 2) (1 4) (1 8) (1 16) (1 32) (2 4) (2 8) (4 8) (16 32))
				((8 16) (2 32))
				((0 2) (1 8))
				() () () ()))
		(define F (litmus-graph F acqrel-fence))
		(theorem F pub acqrel_fence_shape ()
			#"((related (ex_po acqrel_fence_graph) u2 u4 ∧ related (ex_po acqrel_fence_graph) u4 u8) ∧ related (ex_rf acqrel_fence_graph) u8 u10) ∧ (related (ex_po acqrel_fence_graph) u10 u20 ∧ related (ex_rf acqrel_fence_graph) u2 u20)"
			`(iani
				(iani (iani ,(litmus-related acqrel-fence 'po 2 4) ,(litmus-related acqrel-fence 'po 4 8)) ,(litmus-related acqrel-fence 'rf 8 16))
				(iani ,(litmus-related acqrel-fence 'po 16 32) ,(litmus-related acqrel-fence 'rf 2 32))))
		(theorem F pub acqrel_fence_fence () #"ex_kind acqrel_fence_graph u4 = kind_fence ∧ ex_ord acqrel_fence_graph u4 = ord_acqrel"
			'(iani (ax_mp arfg_e4 le_event_kind) (ax_mp arfg_e4 le_event_ord)))
		(theorem F pub acqrel_fence_orders ()
			#"(ex_ord acqrel_fence_graph u2 = ord_na ∧ ex_ord acqrel_fence_graph u8 = ord_rlx) ∧ (ex_ord acqrel_fence_graph u10 = ord_acq ∧ ex_ord acqrel_fence_graph u20 = ord_na)"
			'(iani (iani (ax_mp arfg_e2 le_event_ord) (ax_mp arfg_e8 le_event_ord)) (iani (ax_mp arfg_e16 le_event_ord) (ax_mp arfg_e32 le_event_ord))))
		(theorem F pub acqrel_fence_threads () #"ex_tid acqrel_fence_graph u2 = u1 ∧ ex_tid acqrel_fence_graph u20 = u2"
			'(iani (ax_mp arfg_e2 le_event_tid) (ax_mp arfg_e32 le_event_tid)))
		(theorem F pub acqrel_fence_reads_one () #"ex_val acqrel_fence_graph u10 = u1 ∧ ex_val acqrel_fence_graph u20 = u1"
			'(iani (ax_mp arfg_e16 le_event_val) (ax_mp arfg_e32 le_event_val)))
		(theorem F pub acqrel_fence_allowed () #"raw_consistent acqrel_fence_graph ∧ ¬ raw_ub acqrel_fence_graph" 'arfg_allowed)
		(theorem F pub acqrel_fence_graph_is_set () #"is_set acqrel_fence_graph" 'arfg_set)))
