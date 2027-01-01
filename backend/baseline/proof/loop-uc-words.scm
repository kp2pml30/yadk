# Each conversion is a let, with the op and result type determined by the record and any signature witness.
(define-library (backend baseline proof loop-uc-words)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof loop-kinds) let-theorem words-theorems)
		(only (backend baseline proof loop-uc-ops) uc-ops uc-reads uc-facts)
		(prefix (only (backend baseline proof loop-kinds) F) backend/baseline/proof/loop-kinds:)
		(prefix (only (backend baseline proof loop-uc-ops) F) backend/baseline/proof/loop-uc-ops:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-uc-words"))
		(import-unit F backend/baseline/proof/loop-kinds:F)
		(import-unit F backend/baseline/proof/loop-uc-ops:F)
		(define (words op)
			# n in the code signature is the first bound variable of the reads projection.
			(car (words-theorems (cadr op) (car op) (uc-reads op) (uc-facts op "z1"))))
		(define F (add-decls F (map (λ (op) (let-theorem (cadr op) (car op))) uc-ops)))
		(define F (add-decls F (map words uc-ops)))))
