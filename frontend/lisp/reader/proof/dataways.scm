# The ways of quoted data from `next-item` on: the item at I is the next one and has the node X, whose value is V. A list goes on in `wait-elements`
(define-library (frontend lisp reader proof dataways)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof common) field ok-goal)
		(only (backend baseline proof ways) way)
		(prefix (only (frontend lisp reader proof smallway) F) frontend/lisp/reader/proof/smallway:))
	(export F leaf-ways list-ways octets-way pair-way element-ways)
	(begin
		(define F (unit "frontend/lisp/reader/proof/dataways"))
		(import-unit F frontend/lisp/reader/proof/smallway:F)
		(define str string-append)
		(define (adds x k) (list 'sub (list 'at x k) k))

		# the row K, whose block is NAME, with SIZE octets from I on
		(define (item k name size)
			`((in "lrw_ready" "reader") (base I ,size) (apart A 0 "reader_primitives" I 0 ,size)(word T) (load A "reader_todo" (at I 64)) (load A "reader_todos" T)
				(fact ,(adds 'I 64) (at I 0) #"(pAdd I u40 = pAdd I u40 /\ (yb_bits u40 (pAdd I u40) /\ yb_bits u40 I))") (fact (ltu (at I 0) T) no "~ paLT I T")
				(load I 0 ,k) (load A ,(+ (field "reader_rows") (* 8 k)) (word ,name))))
		# its place is C, and B the octet of the text there
		(define node
			`((base X 32) (load I 8 (at X 0)) (fact (eq (at X 0) 0) no "~ X = mz") (word H) (word C) (word B) (load A "reader_text" H) (load X 24 C) (apart A 0 "reader_primitives" X 0 32)
				(fact (add H C) B #"(paRem (pAdd H C) (pow2 u40) B /\ yb_bits u40 B)" wrap)))
		(define moved '((A "reader_begun" "reader_number") (A "reader_todo" "reader_todos")))
		(define popped '(load A "reader_todo" (at I 0)))
		(define (row name k value spans ends goal)
			(list name "next-item" `(,@(item 11 "row-datum" 64) ,@node (load X 0 ,k) (load X 8 ,value)) '((at A 0)) '("next-item+21" "row-datum") `(spans ,@moved ,@spans) (cons popped ends) goal))

		(define slot-frame '(A "reader_slot-frame" "reader_bind-frame"))
		(define const-frame '(A "reader_const-frame" "reader_slot-frame"))
		(define leaf-ways
			(list
				(row "lrw_datumSymbol" 0 'V (list slot-frame) '((load A "reader_slot-frame" (word "row-datum+14"))) (ok-goal "slot-of" '("A" "V")))
				(row "lrw_datumNumber" 1 'V (list const-frame) '((load A "reader_const-frame" (word "row-datum+27"))) (ok-goal "constant" (list "A" (number-text 86) "mz" "mz" "mz" "V")))
				(row "lrw_datumString" 2 'V (list slot-frame) '((load A "reader_slot-frame" (word "row-datum+61")) (load A 3896 (at X 0)) (load A 3904 V)) (ok-goal "slot-of" '("A" "mz")))))
		(define octets-way (row "lrw_datumOctets" 5 'V '() '() (ok-goal "count-octets" '("V" "mz" "A" "V"))))
		(define (list-way name k) (row name k 'V '((A "reader_made" "reader_primitives")) '((load A "reader_made" 1)) (ok-goal "wait-elements" (list "V" "A" (number-text k)))))
		(define list-ways (list (list-way "lrw_datumList" 3) (list-way "lrw_datumDotted" 4)))
		(define F (fold (λ (F w) (apply way (cons F w))) F (append leaf-ways (cons octets-way list-ways))))

		(define pair-way
			(list "lrw_pairRow" "next-item" `(,@(item 13 "row-pair" 64) (load I 8 0) (load I 40 V) (load A "reader_made" Z)) '((at A 0)) '("next-item+21" "row-pair") `(spans ,(cadr moved) ,const-frame)
				(list popped '(load A "reader_const-frame" (word "row-pair+16"))) (ok-goal "constant" (list "A" (number-text 87) "mz" "Z" "V" "u1"))))
		(define F (apply way (cons F pair-way)))

		# -- An element puts the item of the pair in its own place, and that of its datum behind it
		(define (element size) `(,@(item 12 "row-element" size) ,@node (word E) (load A "reader_todo-end" E)))
		(define (fits k yes) `(fact (ltu E (at I ,k)) ,(if yes 'yes 'no) ,(str (if yes "" "~ ") "paLT E (pAdd I " (number-text k) ")")))
		(define (record b k what node x) (zip (λ (c v) (list 'load b (+ k c) v)) '(0 8 16 24 32 40 48) (list what node 0 0 0 x 0)))
		(define (element-way name size facts spans ends goal)
			(list name "next-item" (append (element size) facts) '((at A 0)) '("next-item+21" "row-element") `(spans ,@moved ,@spans) ends goal))
		(define refused (ok-goal "unreadable" (list "A" (number-text 41))))
		(define element-ways
			(list
				(element-way "lrw_elementRow" 128 `((apart X 0 32 I 0 128) (load A "reader_made" Z) ,(fits 64 #false) ,(fits 128 #false)) '((I 0 128))
					`((load A "reader_todo" (at I 128)) ,@(record 'I 0 13 0 'Z) ,@(record 'I 64 11 '(at X 0) 0)) (ok-goal "next-item" '("A")))
				(element-way "lrw_elementNone" 64 (list (fits 64 #true)) '() '() refused)
				(element-way "lrw_elementOne" 64 `((load A "reader_made" Z) (word O) (fact (add (at I 64) 64) O "cgr_sum (pAdd I u40) u40 O") ,(fits 64 #false) (fact (ltu E O) yes "paLT E O")) '((I 0 64)) '() refused)))
		(define F (fold (λ (F w) (apply way (cons F w))) F element-ways))
))
