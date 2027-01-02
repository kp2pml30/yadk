# Read the immediate shift facts and record words together.
(define-library (backend baseline proof loop-sh-words)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof loop-kinds) let-theorem words-theorems small)
		(only (backend baseline proof loop-sh-ops) sh-ops sh-reads sh-facts)
		(prefix (only (backend baseline proof loop-kinds) F) backend/baseline/proof/loop-kinds:)
		(prefix (only (backend baseline proof loop-sh-ops) F) backend/baseline/proof/loop-sh-ops:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-sh-words"))
		(import-unit F backend/baseline/proof/loop-kinds:F)
		(import-unit F backend/baseline/proof/loop-sh-ops:F)
		(define (words op)
			# For lshr the first reads binder carries the raw width.
			(car (words-theorems (cadr op) (car op) (sh-reads op) (small (sh-facts op "z1")))))
		(define F (add-decls F (map (λ (op) (let-theorem (cadr op) (car op))) sh-ops)))
		(define F (add-decls F (map words sh-ops)))))
