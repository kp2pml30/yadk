# Each immediate shift has a direct count test and separate returns for allocation and zero.
(define-library (backend baseline proof loop-sh-paths)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof safe) path-blocks)
		(prefix (only (backend baseline proof invariant) F) backend/baseline/proof/invariant:)
		(prefix (only (backend baseline proof targets) F) backend/baseline/proof/targets:)
		(prefix (only (backend baseline proof walk-numbers) F) backend/baseline/proof/walk-numbers:))
	(export F sh-roots sh-returns sh-blocks)
	(begin
		(define F (unit "backend/baseline/proof/loop-sh-paths"))
		(import-unit F backend/baseline/proof/invariant:F)
		(import-unit F backend/baseline/proof/targets:F)
		(import-unit F backend/baseline/proof/walk-numbers:F)
		(define sh-roots '(sink_shl sink_lshr))
		(define sh-returns '(sink_shl_122 sink_shl_113 sink_shl_108 sink_shl_103 sink_shl_144
				sink_lshr_102 sink_lshr_89 sink_lshr_84 sink_lshr_128))
		(define sh-blocks (append sh-roots '(sink_shl_150 sink_lshr_133) sh-returns))
		(define F (path-blocks F (get backend/baseline/proof/walk-numbers:F 'decls '()) sh-blocks))))
