# The ways of `slot-of`: I is the symbol, Z its struct, K the word that has its slot, S the slot of a new constant and W where it goes on
(define-library (frontend lisp reader proof slotways)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof common) leads-goal ok-goal)
		(only (backend baseline proof ways) way)
		(only (frontend lisp reader proof constway) most)
		(prefix (only (frontend lisp reader proof smallway) F) frontend/lisp/reader/proof/smallway:))
	(export F known-way true-way false-way other-way back-way)
	(begin
		(define F (unit "frontend/lisp/reader/proof/slotways"))
		(import-unit F frontend/lisp/reader/proof/smallway:F)
		(define str string-append)
		(define ready '(in "lrw_ready" "reader"))
		(define symbol
			`(,ready (below I ,(expt 2 48)) (base B 8) (base Z 32) (load A "reader_symbols" (at B 0)) (fact (add (at B 0) (lin 0 (32 I))) (at Z 0) "cgr_sum B (pAdd mz (pMul u20 I)) Z")))
		(define known-way
			(list "lrw_slotKnown" "slot-of"
				(append symbol '((word K) (word S) (load Z 24 K) (fact (eq K 0) no "~ K = mz") (fact (sub K 1) S #"(pAdd S u1 = K /\ (yb_bits u40 K /\ yb_bits u40 S))") (load A "reader_slot-frame" W)))
				'((at A 0) I) '() '(none) '() (leads-goal '("A" "S"))))
		(define F (apply way (cons F known-way)))
		# those of the booleans have numbers of their own
		(define (new-way name facts through word)
			(list name "slot-of" (append symbol (cons '(load Z 24 0) facts)) '((at A 0) I) through '(span A "reader_const-frame" "reader_slot-frame")
				'((load A "reader_const-frame" (word "slot-of+20")) (load A 3768 (at Z 0))) (ok-goal "constant" (list "A" (number-text 86) "mz" "mz" "mz" word))))
		(define (is k) `(fact (eq I ,k) yes ,(str "I = " (number-text k))))
		(define (isnt k) `(fact (eq I ,k) no ,(str "~ I = " (number-text k))))
		(define true-way (new-way "lrw_slotTrue" (list (is 19)) '("slot-of+29") (number-text 21)))
		(define false-way (new-way "lrw_slotFalse" (list (isnt 19) (is 21)) '("slot-of+34" "slot-of+29") (number-text 13)))
		(define other-way (new-way "lrw_slotOther" (list (isnt 19) (isnt 21)) '("slot-of+34" "slot-of+29") "(pAdd u1 (pMul u8 I))"))
		(define F (apply way (cons F true-way)))
		(define F (apply way (cons F false-way)))
		(define F (apply way (cons F other-way)))
		(define back-way
			(list "lrw_slotBack" "slot-of+20" `(,ready (below S ,(+ most 1)) (base Z 32) (apart A 0 "reader_primitives" Z 0 32) (apart A "reader_const-frame" "reader_bind-frame" Z 0 32) (load A 3768 (at Z 0)) (load A "reader_slot-frame" W))
				'((at A 0) S) '() '(span Z 24 32) '((load Z 24 (lin 1 (1 S)))) (leads-goal '("A" "S"))))
		(define F (apply way (cons F back-way)))
))
