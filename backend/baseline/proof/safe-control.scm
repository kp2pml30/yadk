# The blocks of walk-control.scm need nothing but what holds at their start, and leave the same of the next ones
(define-library (backend baseline proof safe-control)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof safe) safe-blocks decls-text)
		(prefix (only (backend baseline proof invariant) F) backend/baseline/proof/invariant:)
		(prefix (only (backend baseline proof walk-control) F) backend/baseline/proof/walk-control:))
	(export F mm0)
	(begin
		(define F (unit "backend/baseline/proof/safe-control"))
		(import-unit F backend/baseline/proof/invariant:F)
		(import-unit F backend/baseline/proof/walk-control:F)
		(define waiting
			'(arguments_117 arguments_125 arguments_195 arguments_226 arguments_233 arguments_26 arguments_352 arguments_444 arguments_450 arguments_463 arguments_470 arguments_514
				arguments_568 arguments_583 arguments_591 arguments_634 arguments_64 arguments_695 arguments_73 arguments_792 arguments_88 arguments_96 arguments bring clear_reads
				first_arm_82 first_arm gather keep loads out parameters resolve restore save sink_arm sink_block_167 sink_block_171 sink_block_173 sink_block_246 sink_branch
				sink_cas_169 sink_cas_178 sink_cas_195 sink_cas_208 sink_cas_217 sink_cas_222 sink_exit sink_jump_40 sink_jump sink_jump_indirect_38 sink_jump_indirect
				sink_load_165 sink_load_170 sink_load_65 sink_mmap_108 sink_mmap_117 sink_mmap_126 sink_mmap_135 sink_mmap_140 sink_mmap_81 sink_mmap_90 sink_mmap_99 sink_mmap
				sink_store_166 sink_store_171 sink_update_117 sink_update_224 sink_update_237 sink_update_246 sink_update_251 sort sort_late to_a_page transfer_113 transfer_126
				transfer_139 transfer_152 transfer_175 transfer_201 transfer_210 transfer_219 transfer_232 transfer unkeep update_loop_113 update_loop_126 update_loop_146))
		(define F (safe-blocks F (get backend/baseline/proof/walk-control:F 'decls '()) waiting))
		(define mm0 (decls-text F '("invariant.mm0" "walk-control.mm0") "Written by `../tests/safe.sh`: the rows for memory, branches, calls and blocks"))))
