# The ways of `row-second`: the item is at D with the node V, and the words G, K and F of the block at work. T is the end of the stack
(define-library (frontend lisp reader proof secondway)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof common) ok-goal offset)
		(only (backend baseline proof ways) way)
		(prefix (only (frontend lisp reader proof nextway) F) frontend/lisp/reader/proof/nextway:))
	(export F second-ways)
	(begin
		(define F (unit "frontend/lisp/reader/proof/secondway"))
		(import-unit F frontend/lisp/reader/proof/nextway:F)

		(define item
			`((in "lrw_ready" "reader") (base D 64) (word T) (word V) (word G) (word K) (word F) (load A "reader_todo" (at D 0)) (load A "reader_todo-end" T)
				(load D 8 V) (load D 16 G) (load D 24 K) (load D 32 F)))
		(define second-ways
			(list
				(list "lrw_second" "row-second" `(,@item (apart A 0 ,(offset "blc_size_reader") D 0 64) (fact (ltu T (at D 64)) no "~ paLT T (pAdd D u40)")) '((at A 0)) '()
					'(spans (A "reader_todo" "reader_todos") (D 0 56))
					'((load A "reader_todo" (at D 64)) (load D 0 0) (load D 8 V) (load D 16 G) (load D 24 K) (load D 32 F) (load D 40 0) (load D 48 0)) (ok-goal "next-item" '("A")))
				(list "lrw_secondFull" "row-second" `(,@item (fact (ltu T (at D 64)) yes "paLT T (pAdd D u40)")) '((at A 0)) '() '(still) '() (ok-goal "unreadable" (list "A" (number-text 41))))))
		(define F (fold (λ (F w) (apply way (cons F w))) F second-ways))
))
