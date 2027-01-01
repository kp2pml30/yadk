# What the blocks from `next` to the first ops do, with all that layer 1 has at their starts and ends
(define-library (backend baseline proof loop-walks)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof safe) path-blocks)
		(prefix (only (backend baseline proof invariant) F) backend/baseline/proof/invariant:)
		(prefix (only (backend baseline proof targets) F) backend/baseline/proof/targets:)
		(prefix (only (backend baseline proof walk-next) F) backend/baseline/proof/walk-next:)
		(prefix (only (backend baseline proof walk-numbers) F) backend/baseline/proof/walk-numbers:)
		(prefix (only (backend baseline proof walk-control) F) backend/baseline/proof/walk-control:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-walks"))
		(import-unit F backend/baseline/proof/invariant:F)
		(import-unit F backend/baseline/proof/targets:F)
		(import-unit F backend/baseline/proof/walk-next:F)
		(import-unit F backend/baseline/proof/walk-numbers:F)
		(import-unit F backend/baseline/proof/walk-control:F)
		(define F
			(path-blocks F (get backend/baseline/proof/walk-next:F 'decls '())
				'(next next_record next_record_384 next_record_372 next_record_259 unused next_record_50 next_record_248 next_record_228 next_record_148 types next_record_136 next_record_127
					refused digits refused_18 enter enter_141 enter_133 enter_128 enter_123 enter_105 enter_94 enter_87 ended)))
		(define F (path-blocks F (get backend/baseline/proof/walk-numbers:F 'decls '()) '(sink_const sink_const_39 sink_add sink_add_78 sink_add_83 sink_add_88 sink_add_97 sink_add_106 sink_add_112)))
		(define F (path-blocks F (get backend/baseline/proof/walk-control:F 'decls '()) '(sink_exit sink_exit_26)))))
