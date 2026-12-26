# The way of `row-frame` behind its loops
(define-library (backend baseline proof framing)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof ways) way)
		(only (backend baseline proof zeros) current)
		(only (backend baseline proof cutways) end-way x-name any-of put-code tag split)
		(only (backend baseline proof frames) many most)
		(prefix (only (backend baseline proof zeros) F) backend/baseline/proof/zeros:))
	(export F counted-by names-of kept-words frame-end frame-items)
	(begin
		(define F (unit "backend/baseline/proof/framing"))
		(import-unit F backend/baseline/proof/zeros:F)
		(define names (offset "blc_names"))

		# --An end of `end-way` behind `En` words instead of `Nn`
		(define (counted-by way)
			(define (item i)
				(cond ((equal? i (list 'load 'A (current "e") 'Nn)) (list 'load 'A (current "e") 'En)) ((equal? i '(fact (ltu Nn Nn) no "~ paLT Nn Nn")) '(fact (ltu En En) no "~ paLT En En")) (else i)))
			(append (take way 2) (cons (cons (list 'below 'En most) (map item (list-ref way 2))) (cons '(En (at A 0) Nn) (drop way 4)))))
		# the object gets the names, from its word 1 on, and what the row knows for it
		(define names-of (list "op-fill" 0 0 0 0 x-name 1 'Vv 'Lk 0))
		(define kept-words (list (list 'below 'Vv many) (list 'load 'A (current "v") 'Vv) (list 'load 'A (current "list") 'Lk)))

		(define frame-items (append (list (any-of x-name 1) names-of) (append (put-code 'Bv) (append (tag (+ (expt 2 31) 13)) (split '(lin 1 (1 Vv)))))))
		(define frame-end (counted-by (end-way "frame" "-zeros+81" #true (append kept-words (list (list 'load 'A (current "b") 'Bv))) frame-items '() '())))
		(define F (apply way (cons F frame-end)))
	))
