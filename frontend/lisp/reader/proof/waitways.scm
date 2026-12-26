# The ways of quoted data behind the calls: what `made` becomes, the octets of a string and of a list, and the items of a list of the kind K, whose next node is X
(define-library (frontend lisp reader proof waitways)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof common) ok-goal)
		(only (backend baseline proof ways) way way-go)
		(prefix (only (frontend lisp reader proof smallway) F) frontend/lisp/reader/proof/smallway:))
	(export F made-way made-ways string-way typed-way count-way counted-way end-way push-ways full-way)
	(begin
		(define F (unit "frontend/lisp/reader/proof/waitways"))
		(import-unit F frontend/lisp/reader/proof/smallway:F)
		(define str string-append)
		(define ready '(in "lrw_ready" "reader"))
		(define goes-on (ok-goal "next-item" '("A")))

		# -- Behind a call: S is the slot that it gave
		(define (made-way name block)
			(list name block `(,ready (word S)) '((at A 0) S) '() '(span A "reader_made" "reader_primitives") '((load A "reader_made" S)) goes-on))
		(define made-ways
			(list (made-way "lrw_madeSymbol" "row-datum+14") (made-way "lrw_madeNumber" "row-datum+27") (made-way "lrw_madeString" "row-datum+47")
				(made-way "lrw_madeOctets" "row-datum+82") (made-way "lrw_madePair" "row-pair+16")))
		(define F (fold (λ (F w) (apply way (cons F w))) F made-ways))
		(define F (fold (λ (F w) (apply way-go (cons F w))) F made-ways))

		# the place of a string is that of its quote, C octets behind the start H of the text
		(define string-way
			(list "lrw_stringOctets" "row-datum+61"
				`(,ready (word S) (base X 32) (load A 3896 (at X 0)) (load A 3904 V) (word H) (word C) (word B) (word O) (load A "reader_text" H) (load X 24 C)
					(fact (add H C) B #"(paRem (pAdd H C) (pow2 u40) B /\ yb_bits u40 B)" wrap) (fact (add B 1) O #"(paRem (pAdd B u1) (pow2 u40) O /\ yb_bits u40 O)" wrap))
				'((at A 0) S) '() '(span A "reader_octets-frame" "reader_is-frame") '((load A "reader_octets-frame" (word "row-datum+52")) (load A 5560 S)) (ok-goal "octets-slot" '("A" "V" "O" "mz"))))
		(define F (apply way (cons F string-way)))
		(define F (apply way-go (cons F string-way)))
		(define typed-way
			(list "lrw_stringTyped" "row-datum+52" `(,ready (word S) (load A 5560 Z)) '((at A 0) S) '() '(span A "reader_const-frame" "reader_slot-frame")
				'((load A "reader_const-frame" (word "row-datum+47"))) (ok-goal "constant" (list "A" (number-text 87) "mz" "Z" "S" (number-text 7)))))
		(define F (apply way (cons F typed-way)))
		(define F (apply way-go (cons F typed-way)))

		# -- The nodes of a list of octets, J of them so far
		(define count-way
			(list "lrw_countOctets" "count-octets" `(,ready (below J ,(expt 2 48)) (word V) (base X 32) (fact (eq (at X 0) 0) no "~ X = mz") (word Y) (load X 16 Y)) '((at X 0) J (at A 0) V) '() '(still) '()
				(ok-goal "count-octets" '("Y" "(pAdd u1 J)" "A" "V"))))
		(define F (apply way (cons F count-way)))
		(define counted-way
			(list "lrw_countedOctets" "count-octets" `(,ready (word J) (word V)) '(0 J (at A 0) V) '() '(span A "reader_octets-frame" "reader_is-frame")
				'((load A "reader_octets-frame" (word "row-datum+82"))) (ok-goal "octets-slot" '("A" "J" "V" "u1"))))
		(define F (apply way (cons F counted-way)))

		# -- `wait-elements`: the item goes to I
		(define end-way (list "lrw_waitEnd" "wait-elements" `(,ready (word K)) '(0 (at A 0) K) '() '(still) '() goes-on))
		(define F (apply way (cons F end-way)))
		(define (fits yes) `(fact (ltu E (at I 64)) ,(if yes 'yes 'no) ,(str (if yes "" "~ ") "paLT E (pAdd I u40)")))
		(define node `((base X 32) (fact (eq (at X 0) 0) no "~ X = mz") (word Y) (load X 16 Y) (word E) (load A "reader_todo" (at I 0)) (load A "reader_todo-end" E)))
		(define (push-way name k what next is through)
			(list name "wait-elements"
				`(,ready (base I 64) ,@node (apart A 0 "reader_primitives" I 0 64) (apart X 0 32 I 0 64) ,(fits #false) ,@is)
				`((at X 0) (at A 0) ,k) `(,@through "row-datum+123") '(spans (A "reader_todo" "reader_todos") (I 0 64))
				`((load A "reader_todo" (at I 64)) (load I 0 ,what) (load I 8 (at X 0)) ,@(map (λ (c) `(load I ,c 0)) '(16 24 32 40 48))) (ok-goal "wait-elements" (list next "A" (number-text k)))))
		(define more '((fact (eq Y 0) no "~ Y = mz"))) (define last '((fact (eq Y 0) yes "Y = mz")))
		(define push-ways
			(list (push-way "lrw_waitMore" 3 12 "Y" more '()) (push-way "lrw_waitLast" 3 12 "Y" last '("row-datum+127"))
				(push-way "lrw_dottedMore" 4 12 "Y" more '()) (push-way "lrw_dottedLast" 4 11 "Y" last '("row-datum+127"))))
		(define F (fold (λ (F w) (apply way (cons F w))) F push-ways))
		# I is any place here, as the items may end next to it
		(define full-way
			(list "lrw_waitFull" "wait-elements" `(,ready ,@node (base I 0) (word K) (word O) (fact (add (at I 0) 64) O "cgr_sum I u40 O") (fact (ltu E O) yes "paLT E O")) '((at X 0) (at A 0) K) '() '(still) '()
				(ok-goal "unreadable" (list "A" (number-text 41)))))
		(define F (apply way (cons F full-way)))
))
