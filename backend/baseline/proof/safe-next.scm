# The blocks of walk-next.scm need nothing but what holds at their start, and leave the same of the next ones
(define-library (backend baseline proof safe-next)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof safe) safe-blocks decls-text)
		(prefix (only (backend baseline proof invariant) F) backend/baseline/proof/invariant:)
		(prefix (only (backend baseline proof walk-next) F) backend/baseline/proof/walk-next:))
	(export F mm0)
	(begin
		(define F (unit "backend/baseline/proof/safe-next"))
		(import-unit F backend/baseline/proof/invariant:F)
		(import-unit F backend/baseline/proof/walk-next:F)
		(define waiting
			'(digits drain enter_123 enter_141 finish_34 flush_50 flush_62 flush go next_record_127 next_record_136 next_record_259 next_record_372 next_record refused_18
				second_arm undo))
		(define F (safe-blocks F (get backend/baseline/proof/walk-next:F 'decls '()) waiting))
		(define mm0 (decls-text F '("invariant.mm0" "walk-next.mm0") "Written by `../tests/safe.sh`: the blocks between 2 items"))))
