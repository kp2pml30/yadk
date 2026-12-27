# row-choice saves the first arm V and the block at work across both calls. W, the returned record address, is ignored.
(define-library (frontend lisp reader proof armways)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof common) ok-goal offset saved)
		(only (backend baseline proof ways) way way-go)
		(prefix (only (frontend lisp reader proof smallway) F) frontend/lisp/reader/proof/smallway:))
	(export F test-way branch-way push-both-way push-one-way push-none-way)
	(begin
		(define F (unit "frontend/lisp/reader/proof/armways"))
		(import-unit F frontend/lisp/reader/proof/smallway:F)
		(define ready '(in "lrw_ready" "reader"))
		(define frame '(span A "reader_put-frame" "reader_const-frame"))
		(define returned '((at A 0) W))
		(define (fields v) (zip (λ (i value) (list 'load 'A (saved "reader_put" i) value)) '(1 2 3 4) (list v 'G 'K 'F)))
		(define (saved-at label) `((load A "reader_put-frame" (word ,label)) ,@(fields 'V)))
		(define (write op a b) (ok-goal "write-record" (list "A" (number-text op) "mz" a b "mz" "mz" "mz")))
		(define test-way
			(list "lrw_choiceTest" "row-choice"
				`(,ready (base D 64) (load A "reader_todo" (at D 0)) (load D 8 V) (load D 40 X) (load D 16 G) (load D 24 K) (load D 32 F))
				'((at A 0)) '() frame (saved-at "row-choice+92") (write 92 "F" "X")))
		(define branch-way
			(list "lrw_choiceBranch" "row-choice+92" `(,ready (word W) ,@(fields 'V)) returned '() frame (saved-at "row-choice+71") (write 97 "mz" "F")))

		# After the branch, D is the next free item, T the end of the stack and Y the next name.
		(define (start size v)
			`(,ready (word W) ,@(fields v) (base D ,size) (load A "reader_todo" (at D 0)) (word T) (load A "reader_todo-end" T)))
		(define (space size)
			`((apart A 0 ,(offset "blc_size_reader") D 0 ,size) (fact (ltu T (at D 64)) no "~ paLT T (pAdd D u40)")
				(word Y) (fact (add F 1) Y "cgr_sum F u1 Y")))
		(define (changes size) `(spans (A "reader_todo" "reader_todos") (D 0 ,size)))
		(define (item d p) (zip (λ (i v) (list 'load 'D (+ d i) v)) '(0 8 16 24 32 40 48) (list 0 p 'G 'K 'Y 0 0)))
		(define refused (ok-goal "unreadable" (list "A" (number-text 41))))
		(define push-none-way
			(list "lrw_choiceNone" "row-choice+71" `(,@(start 64 'V) (fact (ltu T (at D 64)) yes "paLT T (pAdd D u40)")) returned '() '(still) '() refused))
		(define push-one-way
			(list "lrw_choiceOne" "row-choice+71"
				`(,@(start 64 'V) ,@(space 64) (word O) (fact (add (at D 64) 64) O "cgr_sum (pAdd D u40) u40 O") (fact (ltu T O) yes "paLT T O"))
				returned '() (changes 56) '() refused))
		(define push-both-way
			(list "lrw_choiceBoth" "row-choice+71"
				`(,@(start 128 '(at X 0)) ,@(space 128) (fact (ltu T (at D 128)) no "~ paLT T (pAdd D u80)")
					(base X 32) (apart A 0 ,(offset "blc_size_reader") X 0 32) (apart D 0 128 X 0 32) (load X 16 H))
				returned '() (changes 128) `((load A "reader_todo" (at D 128)) ,@(item 0 '(at X 0)) ,@(item 64 'H)) (ok-goal "next-item" '("A"))))
		(define F (fold (λ (F w) (apply way (cons F w))) F (list test-way branch-way push-none-way push-one-way push-both-way)))
		(define F (fold (λ (F w) (apply way-go (cons F w))) F (list test-way branch-way push-both-way)))
))
