# The way of `row-new` that pushes 25 items: the later half of its pieces, a unit of its own as all of them together take 5 GB
(define-library (backend baseline proof newunknownend)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof ways) way)
		(only (backend baseline proof newitems) unknown-way)
		(prefix (only (backend baseline proof newitems) F) backend/baseline/proof/newitems:))
	(export F first-half)
	(begin
		(define F (unit "backend/baseline/proof/newunknownend"))
		(import-unit F backend/baseline/proof/newitems:F)
		# what comes before piece 14 of the way, and this unit with the rest. Declarations are kept the last first
		(define halves
			(let loop ((decls (get (apply way (cons F unknown-way)) 'decls '())) (out '()))
				(if (eq? (cadr (car decls)) 'blr_new_unknown_w14) (cons (reverse out) (put F 'decls decls)) (loop (cdr decls) (cons (car decls) out)))))
		(define first-half (car halves))
		(define F (cdr halves))
	))
