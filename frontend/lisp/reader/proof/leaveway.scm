# The way of `row-leave`: the item is at D, its scope's names are on the list from X up to U
(define-library (frontend lisp reader proof leaveway)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof common) ok-goal)
		(only (backend baseline proof ways) way)
		(prefix (only (frontend lisp reader proof smallway) F) frontend/lisp/reader/proof/smallway:))
	(export F leave-way)
	(begin
		(define F (unit "frontend/lisp/reader/proof/leaveway"))
		(import-unit F frontend/lisp/reader/proof/smallway:F)

		(define leave-way
			(list "lrw_leave" "row-leave" '((in "lrw_ready" "reader") (base D 64) (word X) (word U) (load A "reader_todo" (at D 0)) (load D 40 X) (load A "reader_undone" U))
				'((at A 0)) '() '(still) '() (ok-goal "take-back" '("U" "A" "X"))))
		(define F (apply way (cons F leave-way)))
))
