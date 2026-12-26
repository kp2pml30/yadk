# The ways of `row-end` up to its loop and behind it: the item is at D, its block goes from X to T, and the finished ones begin at H
(define-library (frontend lisp reader proof endway)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof common) ok-goal)
		(only (backend baseline proof ways) way)
		(prefix (only (frontend lisp reader proof smallway) F) frontend/lisp/reader/proof/smallway:))
	(export F end-ways)
	(begin
		(define F (unit "frontend/lisp/reader/proof/endway"))
		(import-unit F frontend/lisp/reader/proof/smallway:F)
		(define str string-append)

		(define (less v r) (str "pAdd " r " X = " v #" /\ (yb_bits u40 " v #" /\ yb_bits u40 " r ")"))
		(define end-ways
			(list
				(list "lrw_end" "row-end"
					`((in "lrw_ready" "reader") (base D 64) (word X) (word T) (word H) (word I) (word J) (load A "reader_todo" (at D 0)) (load D 40 X) (load A "reader_low" T) (load A "reader_high" H)
						(fact (sub T X) I ,(less "T" "I")) (fact (sub H X) J ,(less "H" "J")) (fact (ltu J I) no "~ paLT J I"))
					'((at A 0)) '() '(span A "reader_low" "reader_high") '((load A "reader_low" X)) (ok-goal "row-end-copy-down+10" '("T" "H" "A" "X")))
				(list "lrw_endDone" "row-end-copy-down+10" '((in "lrw_ready" "reader") (word X) (word T) (fact (eq X X) yes)) '(X T (at A 0) X) '()
					'(span A "reader_high" "reader_out-end") '((load A "reader_high" T)) (ok-goal "next-item" '("A")))))
		(define F (fold (λ (F w) (apply way (cons F w))) F end-ways))
))
