# The ways of `walk` and `number-of`. A round of `walk` with I ones behind it is at the step S for the digit D of the octet, which leaves H: the link is at Q
(define-library (frontend lisp reader proof treeways)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof common) leads-goal ok-goal)
		(only (backend baseline proof ways) way)
		(prefix (only (frontend lisp reader proof smallway) F) frontend/lisp/reader/proof/smallway:))
	(export F tree-ways)
	(begin
		(define F (unit "frontend/lisp/reader/proof/treeways"))
		(import-unit F frontend/lisp/reader/proof/smallway:F)
		(define str string-append)

		(define ready '(in "lrw_ready" "reader"))
		(define (from-struct b k) `((base ,b ,k) (apart A 0 "reader_put-frame" ,b 0 ,k)))
		# X + 1 is not 0, and 1 less is X
		(define (more x) `((below ,x ,(expt 2 48)) (fact (eq (lin 1 (1 ,x)) 0) no ,(str "~ pAdd u1 " (symbol->string x) " = mz"))
			(fact (sub (lin 1 (1 ,x)) 1) ,x ,(let ((x (symbol->string x))) (str "pAdd " x " u1 = pAdd u1 " x #" /\ (yb_bits u40 (pAdd u1 " x #") /\ yb_bits u40 " x ")")))))
		(define round `(,@(more 'I) (below H 64) (below D 4) (fact (add (at S 0) (lin 0 (8 D))) (at Q 0) "cgr_sum S (pAdd mz (pMul u8 D)) Q")))
		(define at-round '((lin 1 (1 I)) (lin 0 (4 H) (1 D)) (at S 0) (at A 0)))
		(define (zeros b n) (map (λ (i) `(load ,b ,(* 8 i) 0)) (iota 0 1 n)))
		(define tree-ways
			(list
				(list "lrw_walkStarts" "walk" `(,ready (word C) (word S) (load A "reader_step" S)) '((at A 0) C) '() '(still) '() (ok-goal "steps" '("u4" "C" "S" "A")))
				(list "lrw_walkEnds" "steps" `(,ready (word H) (word S) (load A "reader_walk-frame" W)) '(0 H S (at A 0)) '() '(span A "reader_step" "reader_open")
					'((load A "reader_step" S)) (leads-goal '("A")))
				(list "lrw_walkKnown" "steps" `(,ready ,@round (base S 40) (base Q 8) (load Q 0 X) (fact (eq X 0) no "~ X = mz")) at-round '() '(still) '()
					(ok-goal "steps" '("I" "H" "X" "A")))
				(list "lrw_walkNew" "steps"
					`(,ready ,@round (base S 40) ,@(from-struct 'Q 8) ,@(from-struct 'X 40) (apart Q 0 8 X 0 40) (load Q 0 0)
						(load A "reader_free-step" (at X 0)) (load A "reader_steps-end" E) (fact (ltu E (at X 40)) no "~ paLT E (pAdd X (Tb0 (Tb0 (Tb0 (Tb1 u2)))))"))
					at-round '("no-links") '(spans (A "reader_free-step" "reader_steps-end") (X 0 40) (Q 0 8))
					`((load A "reader_free-step" (at X 40)) ,@(zeros 'X 5) (load Q 0 (at X 0))) (ok-goal "steps" '("I" "H" "X" "A")))
				(list "lrw_numberKnown" "number-of" `(,ready (base S 40) ,@(more 'V) (load A "reader_step" (at S 0)) (load S 32 (lin 1 (1 V))) (load A "reader_number-frame" W))
					'((at A 0)) '() '(still) '() (leads-goal '("A" "V")))
				(list "lrw_numberNew" "number-of"
					`(,ready ,@(from-struct 'S 40) ,@(from-struct 'Z 32) (apart S 0 40 Z 0 32) (base B 8) (below V ,(expt 2 48)) (load A "reader_step" (at S 0)) (load S 32 0)
						(load A "reader_symbol-count" V) (load A "reader_symbols" (at B 0)) (fact (add (at B 0) (lin 0 (32 V))) (at Z 0) "cgr_sum B (pAdd mz (pMul u20 V)) Z")
						(load A "reader_symbol-end" E) (fact (ltu E (at Z 32)) no "~ paLT E (pAdd Z u20)") (load A "reader_number-frame" W))
					'((at A 0)) '() '(spans (Z 0 32) (A "reader_symbol-count" "reader_symbol-end") (S 32 40))
					`(,@(zeros 'Z 4) (load A "reader_symbol-count" (lin 1 (1 V))) (load S 32 (lin 1 (1 V)))) (leads-goal '("A" "V")))))
		(define F (fold (λ (F w) (apply way (cons F w))) F tree-ways))
))
