# The ways of `next-item` to a row: the item is at D, behind the start T of the stack, and has the node X, or none. Its kind I has the word W in the table
(define-library (frontend lisp reader proof nextway)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof common) field leads-goal offset)
		(only (backend baseline proof ways) way)
		(prefix (only (frontend lisp reader proof smallway) F) frontend/lisp/reader/proof/smallway:))
	(export F item-ways)
	(begin
		(define F (unit "frontend/lisp/reader/proof/nextway"))
		(import-unit F frontend/lisp/reader/proof/smallway:F)

		(define item
			`((in "lrw_ready" "reader") (base D 64) (apart A 0 ,(offset "blc_size_reader") D 0 64) (word T) (load A "reader_todo" (at D 64)) (load A "reader_todos" T)
				(fact (sub (at D 64) 64) (at D 0) #"pAdd D u40 = pAdd D u40 /\ (yb_bits u40 (pAdd D u40) /\ yb_bits u40 D)") (fact (ltu (at D 0) T) no "~ paLT D T")))
		(define dispatch
			`((below I 15) (load D 0 I) (base E 8) (apart A 0 ,(field "reader_rows") E 0 8) (load E 0 W)
				(fact (add (at A ,(field "reader_rows")) (lin 0 (8 I))) (at E 0) "cgr_sum (pAdd A blf_reader_rows) (pAdd mz (pMul u8 I)) E")))
		(define (goes name node changes)
			(list name "next-item" `(,@item ,@node ,@dispatch) '((at A 0)) '("next-item+21") changes '((load A "reader_todo" (at D 0))) (leads-goal '("A"))))
		(define item-ways
			(list
				(goes "lrw_nextNode"
					'((base X 32) (load D 8 (at X 0)) (fact (eq (at X 0) 0) no "~ X = mz") (word V) (word C) (word G) (load X 24 C) (load A "reader_text" V)
						(apart A "reader_todo" "reader_todos" X 0 32) (fact (add V C) G #"paRem (pAdd V C) (pow2 u40) G /\ yb_bits u40 G" wrap))
					'(spans (A "reader_begun" "reader_number") (A "reader_todo" "reader_todos")))
				(goes "lrw_nextPlain" '((load D 8 0)) '(span A "reader_todo" "reader_todos"))))
		(define F (fold (λ (F w) (apply way (cons F w))) F item-ways))
))
