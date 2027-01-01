# What the blocks from `next` to the first ops do, with all that layer 1 has at their starts and ends
#
#   `rows` has the blocks of each op, for the units behind this one too
(define-library (backend baseline proof loop-walks)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof safe) path-blocks)
		(prefix (only (backend baseline proof invariant) F) backend/baseline/proof/invariant:)
		(prefix (only (backend baseline proof targets) F) backend/baseline/proof/targets:)
		(prefix (only (backend baseline proof walk-next) F) backend/baseline/proof/walk-next:)
		(prefix (only (backend baseline proof walk-numbers) F) backend/baseline/proof/walk-numbers:)
		(prefix (only (backend baseline proof walk-control) F) backend/baseline/proof/walk-control:))
	(export F rows way-blocks row-blocks return-blocks)
	(begin
		(define F (unit "backend/baseline/proof/loop-walks"))
		(import-unit F backend/baseline/proof/invariant:F)
		(import-unit F backend/baseline/proof/targets:F)
		(import-unit F backend/baseline/proof/walk-next:F)
		(import-unit F backend/baseline/proof/walk-numbers:F)
		(import-unit F backend/baseline/proof/walk-control:F)
		(define way-blocks
			'(next next_record next_record_384 next_record_372 next_record_259 unused next_record_50 next_record_248 next_record_228 next_record_148 types next_record_136 next_record_127
				refused digits refused_18 enter enter_141 enter_133 enter_128 enter_123 enter_105 enter_94 enter_87 ended))
		(define F (path-blocks F (get backend/baseline/proof/walk-next:F 'decls '()) way-blocks))
		# the rows: the block, those to which it goes itself, and those to which its calls return
		(define number-rows
			'((sink_const () (sink_const_39))
				(sink_add (sink_add_112) (sink_add_106 sink_add_97 sink_add_88 sink_add_83 sink_add_78))
				(sink_sub (sink_sub_112) (sink_sub_106 sink_sub_97 sink_sub_88 sink_sub_83 sink_sub_78))
				(sink_mul (sink_mul_138) (sink_mul_132 sink_mul_123 sink_mul_114 sink_mul_109 sink_mul_104))
				(sink_and (sink_and_93) (sink_and_84 sink_and_71 sink_and_62 sink_and_57))
				(sink_or (sink_or_93) (sink_or_84 sink_or_71 sink_or_62 sink_or_57))
				(sink_xor (sink_xor_125) (sink_xor_116 sink_xor_103 sink_xor_90 sink_xor_85))))
		(define control-rows
			'((sink_exit () (sink_exit_26))
				(sink_branch (sink_branch_70 first_arm save first_arm_82 first_arm_100) (sink_branch_73 sink_branch_49 first_arm_113))))
		# the row of the 2nd arms, to which `second_arm` goes and not `go`
		(define arm-rows '((sink_arm (restore sink_arm_34) (sink_arm_48))))
		(define rows (append number-rows control-rows))
		(define (blocks-of rows) (foldr (λ (r bs) (cons (car r) (append (cadr r) (append (caddr r) bs)))) '() rows))
		(define row-blocks (blocks-of (append rows arm-rows)))
		(define return-blocks (foldr (λ (r bs) (append (caddr r) bs)) '() (append rows arm-rows)))
		(define F (path-blocks F (get backend/baseline/proof/walk-numbers:F 'decls '()) (blocks-of number-rows)))
		(define F (path-blocks F (get backend/baseline/proof/walk-control:F 'decls '()) (blocks-of (append control-rows arm-rows))))))
