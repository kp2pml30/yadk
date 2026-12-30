(define-library (model memory litmus sb_fences)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model memory raw raw) F) model/memory/raw/raw:)
		(prefix (only (model memory exec finite_graph) F) model/memory/exec/finite_graph:)
		(prefix (only (model memory litmus eval) F) model/memory/litmus/eval:)
		(only (model memory litmus eval) litmus-graph litmus-related))
	(export F)
	(begin
		(define F (unit "model/memory/litmus/sb_fences"))
		(import-unit F model/memory/raw/raw:F)
		(import-unit F model/memory/exec/finite_graph:F)
		(import-unit F model/memory/litmus/eval:F)
		(def F pub sb_fences_events () class
			#"put_node (put_node (put_node (put_node (put_node (put_node (put_node (put_node empty_class mz tid_init kind_write mz ord_rlx mz excl_no) u1 tid_init kind_write u1 ord_rlx mz excl_no) u2 u1 kind_write mz ord_rlx u1 excl_no) u4 u1 kind_fence mz ord_sc mz excl_no) u8 u1 kind_read u1 ord_rlx mz excl_no) u10 u2 kind_write u1 ord_rlx u1 excl_no) u20 u2 kind_fence mz ord_sc mz excl_no) u40 u2 kind_read mz ord_rlx u1 excl_no")
		(def F pub sb_fences_po () class
			#"put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po sb_fences_events mz u2) mz u4) mz u8) mz u10) mz u20) mz u40) u1 u2) u1 u4) u1 u8) u1 u10) u1 u20) u1 u40) u2 u4) u2 u8) u4 u8) u10 u20) u10 u40) u20 u40")
		(def F pub sb_fences_graph () class #"put_mo (put_mo (put_rf (put_rf sb_fences_po u1 u8) u2 u40) mz u2) u1 u10")
		# The graph for `litmus-graph`: the events with their thread, kind, location, value and order, a fence with a location
		# and a value that mean nothing, then `po`, `rf`, `mo`, and `rmw` and the 3 dependencies, all 4 empty
		(define sb-fences
			'("sb_fences_graph" "sbffg"
				((0 0 w 0 0) (1 0 w 1 0) (2 1 w 0 1) (4 1 f 0 0 sc) (8 1 r 1 0) (16 2 w 1 1) (32 2 f 0 0 sc) (64 2 r 0 1))
				((0 2) (0 4) (0 8) (0 16) (0 32) (0 64) (1 2) (1 4) (1 8) (1 16) (1 32) (1 64) (2 4) (2 8) (4 8) (16 32) (16 64) (32 64))
				((1 8) (2 64))
				((0 2) (1 16))
				() () () ()))
		(define F (litmus-graph F sb-fences))
		(theorem F pub sb_fences_shape ()
			#"((related (ex_po sb_fences_graph) u2 u4 ∧ related (ex_po sb_fences_graph) u4 u8) ∧ (related (ex_po sb_fences_graph) u10 u20 ∧ related (ex_po sb_fences_graph) u20 u40)) ∧ ((related (ex_rf sb_fences_graph) u1 u8 ∧ related (ex_mo sb_fences_graph) u1 u10) ∧ related (ex_rf sb_fences_graph) u2 u40)"
			`(iani
				(iani (iani ,(litmus-related sb-fences 'po 2 4) ,(litmus-related sb-fences 'po 4 8))
					(iani ,(litmus-related sb-fences 'po 16 32) ,(litmus-related sb-fences 'po 32 64)))
				(iani (iani ,(litmus-related sb-fences 'rf 1 8) ,(litmus-related sb-fences 'mo 1 16)) ,(litmus-related sb-fences 'rf 2 64))))
		(theorem F pub sb_fences_fences ()
			#"(ex_kind sb_fences_graph u4 = kind_fence ∧ ex_ord sb_fences_graph u4 = ord_sc) ∧ (ex_kind sb_fences_graph u20 = kind_fence ∧ ex_ord sb_fences_graph u20 = ord_sc)"
			'(iani (iani (ax_mp sbffg_e4 le_event_kind) (ax_mp sbffg_e4 le_event_ord)) (iani (ax_mp sbffg_e32 le_event_kind) (ax_mp sbffg_e32 le_event_ord))))
		(theorem F pub sb_fences_reads () #"ex_val sb_fences_graph u8 = mz ∧ ex_val sb_fences_graph u40 = u1"
			'(iani (ax_mp sbffg_e8 le_event_val) (ax_mp sbffg_e64 le_event_val)))
		(theorem F pub sb_fences_allowed () #"raw_consistent sb_fences_graph ∧ ¬ raw_ub sb_fences_graph" 'sbffg_allowed)
		(theorem F pub sb_fences_graph_is_set () #"is_set sb_fences_graph" 'sbffg_set)))
