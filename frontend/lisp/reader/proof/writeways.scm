# The ways of `write-record`: I is the op, E how many words its list has, X, Y, Z, U and V its fields, D the place, T the end, H that of the room and C the count
# before it. Then 1 turn of its loop, which writes word K at Q, and its end
(define-library (frontend lisp reader proof writeways)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof common) offset leads-goal ok-goal)
		(only (backend baseline proof ways) way)
		(prefix (only (frontend lisp reader proof smallway) F) frontend/lisp/reader/proof/smallway:))
	(export F record-way many-way full-way zero-way zeroed-way most)
	(begin
		(define F (unit "frontend/lisp/reader/proof/writeways"))
		(import-unit F frontend/lisp/reader/proof/smallway:F)
		(define most 2000000)
		(define str string-append)
		(define ready '(in "lrw_ready" "reader"))
		(define small (expt 2 32))
		(define loop "write-record-no-words+26")

		(define given `(,ready (below C ,(+ most 1)) (below E ,small) (word I) (word X) (word Y) (word Z) (word U) (word V) (load A "reader_count" C)))
		(define args '((at A 0) I E X Y Z U V))
		(define all "(pAdd u1 (pAdd C E))")
		(define fits `(fact (ltu ,most (lin 1 (1 C) (1 E))) no ,(str "~ paLT " (number-text most) " " all)))
		(define words "(pAdd mz (pMul u8 E))")
		(define record-way
			(list "lrw_record" "write-record"
				(append given
					`((word T) (base D 64) (apart A 0 ,(offset "blc_size_reader") D 0 64) (load A "reader_put-frame" W) (load A "reader_low" (at D 0)) (load A "reader_high" H) ,fits
						(fact (add (at D 64) (lin 0 (8 E))) T ,(str "cgr_sum (pAdd D u40) " words " T")) (fact (ltu H T) no "~ paLT H T")))
				args '() '(spans (A "reader_count" "reader_made") (A "reader_low" "reader_high") (D 0 64))
				'((load D 0 I) (load D 8 0) (load D 16 E) (load D 24 X) (load D 32 Y) (load D 40 Z) (load D 48 U) (load D 56 V)
					(load A "reader_count" (lin 1 (1 C) (1 E))) (load A "reader_low" T) (load A "reader_put-frame" W))
				(ok-goal loop '("mz" "A" "E" "D"))))
		(define F (apply way (cons F record-way)))
		(define (refused n) (ok-goal "unreadable" (list "A" (number-text n))))
		(define many-way
			(list "lrw_recordMany" "write-record" (append given `((fact (ltu ,most (lin 1 (1 C) (1 E))) yes ,(str "paLT " (number-text most) " " all)))) args '() '(still) '() (refused 40)))
		(define F (apply way (cons F many-way)))
		# D is any place here, as the blocks may begin next to it
		(define full-way
			(list "lrw_recordFull" "write-record"
				(append given
					`((word G) (word T) (base D 0) (load A "reader_low" (at D 0)) (load A "reader_high" H) ,fits (fact (add (at D 0) 64) G "cgr_sum D u40 G")
						(fact (add G (lin 0 (8 E))) T ,(str "cgr_sum G " words " T")) (fact (ltu H T) yes "paLT H T")))
				args '() '(span A "reader_count" "reader_made") '() (refused 41)))
		(define F (apply way (cons F full-way)))

		(define turn `(,ready (below K ,small) (below E ,small)))
		(define zero-way
			(list "lrw_zero" loop `(,@turn (base D 64) (base Q 8) (fact (add (at D 64) (lin 0 (8 K))) (at Q 0) "cgr_sum (pAdd D u40) (pAdd mz (pMul u8 K)) Q") (fact (ltu K E) yes "paLT K E"))
				'(K (at A 0) E (at D 0)) '() '(span Q 0 8) '((load Q 0 0)) (ok-goal loop '("(pAdd u1 K)" "A" "E" "D"))))
		(define F (apply way (cons F zero-way)))
		(define zeroed-way
			(list "lrw_zeroed" loop `(,@turn (base D 0) (load A "reader_put-frame" W) (fact (ltu K E) no "~ paLT K E")) '(K (at A 0) E (at D 0)) '() '(still) '() (leads-goal '("A" "D"))))
		(define F (apply way (cons F zeroed-way)))
))
