# The ways through the procedures and loops of the second loop's names: X is a node, E the symbol with the number V, whose scope is K, and Z the scope now
(define-library (frontend lisp reader proof nameways)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof common) leads-goal ok-goal offset)
		(only (backend baseline proof ways) way way-go)
		(prefix (only (frontend lisp reader proof smallway) F) frontend/lisp/reader/proof/smallway:))
	(export F name-ways name-way small)
	(begin
		(define F (unit "frontend/lisp/reader/proof/nameways"))
		(import-unit F frontend/lisp/reader/proof/smallway:F)
		(define str string-append)
		(define small (expt 2 58))
		(define ready '((in "lrw_ready" "reader")))
		(define struct (offset "blc_size_reader"))
		(define (off b k) `(apart A 0 ,struct ,b 0 ,k))
		(define (is-not x n) `(fact (eq ,x ,n) no ,(str "~ " (symbol->string x) " = " (if (number? n) (number-text n) (symbol->string n)))))
		(define (refused n) (ok-goal "unreadable" (list "A" (number-text n))))

		# the symbol E with the number V
		(define symbol `((below V ,small) (base S 0) (base E 32) (load A "reader_symbols" (at S 0)) (fact (add (at S 0) (lin 0 (32 V))) (at E 0) "cgr_sum S (pAdd mz (pMul u20 V)) E")))
		(define other-scope `((word K) (word Z) (load E 16 K) (load A "reader_scope" Z) ,(is-not 'K 'Z)))
		(define this-scope '((word Z) (load E 16 Z) (load A "reader_scope" Z) (fact (eq Z Z) yes)))
		# whether V has a # before it
		(define (hash which) `((word D) (fact (sub V 13) D "paRem (pAdd D (Tb1 (Tb0 (Tb1 u1)))) (pow2 u40) V /\\ (yb_bits u40 V /\\ yb_bits u40 D)" wrap)
			(fact (ltu 10 D) ,which ,(str (if (eq? which 'yes) "" "~ ") "paLT (Tb0 (Tb1 u2)) D"))))
		(define a-node '((base X 32)))
		(define takes-return '(load A "reader_takes-frame" W))
		(define shape-return '(load A "reader_shape-frame" W))

		# -- A name is bound to the place I
		(define bind-args '((at A 0) V I))
		(define list-end '((base U 32) (word T) (load A "reader_undone" (at U 0)) (load A "reader_undone-end" T)))
		(define bind-ways
			(list
				(list "lrw_bindTwice" "bind-symbol" `(,@ready ,@symbol (word I) ,@this-scope) bind-args '() '(still) '() (refused 38))
				(list "lrw_bindFull" "bind-symbol" `(,@ready ,@symbol (word I) ,@other-scope ,@list-end (fact (ltu T (at U 32)) yes "paLT T (pAdd U u20)")) bind-args '() '(still) '() (refused 41))
				(list "lrw_bindSymbol" "bind-symbol"
					`(,@ready ,@symbol (word I) ,@other-scope ,@list-end (fact (ltu T (at U 32)) no "~ paLT T (pAdd U u20)") (word G) (word J) (word H) (load E 0 G) (load E 8 J) (load A "reader_level" H)
						(load A "reader_bind-frame" W) ,(off 'U 32) ,(off 'E 32) (apart E 0 32 U 0 32))
					bind-args '() '(spans (A "reader_undone" "reader_undone-end") (U 0 32) (E 0 24))
					'((load A "reader_undone" (at U 32)) (load U 0 V) (load U 8 G) (load U 16 J) (load E 0 H) (load E 8 I) (load E 16 Z)) (leads-goal '("A")))))

		# -- The symbol that a list begins with
		(define head-args '((at A 0) (at X 0)))
		(define plain-list '((load X 0 3)))
		(define head-ways
			(list
				(list "lrw_headDotted" "head-of" `(,@ready ,@a-node (load X 0 4)) head-args '() '(still) '() (refused 37))
				(list "lrw_headOther" "head-of" `(,@ready ,@a-node (word K) (load X 0 K) ,(is-not 'K 4) ,(is-not 'K 3) ,shape-return) head-args '() '(still) '() (leads-goal '("A" "mz")))
				(list "lrw_headNone" "head-of" `(,@ready ,@a-node ,@plain-list (load X 8 0) ,shape-return) head-args '() '(still) '() (leads-goal '("A" "mz")))
				(list "lrw_headSymbol" "head-of" `(,@ready ,@a-node ,@plain-list (base Y 32) (load X 8 (at Y 0)) (fact (eq (at Y 0) 0) no "~ Y = mz") (load Y 0 0) (below V ,small) (load Y 8 V) ,shape-return)
					head-args '("head-of+25") '(still) '() (leads-goal '("A" "(pAdd u1 V)")))
				(list "lrw_headDatum" "head-of" `(,@ready ,@a-node ,@plain-list (base Y 32) (load X 8 (at Y 0)) (fact (eq (at Y 0) 0) no "~ Y = mz") (word K) (load Y 0 K) ,(is-not 'K 0) ,shape-return)
					head-args '("head-of+25") '(still) '() (leads-goal '("A" "mz")))))

		# -- Whether an expression is 1 op
		(define is-return '(load A "reader_is-frame" W))
		(define direct-ways
			(list
				(list "lrw_directName" "is-direct" `(,@ready ,@a-node (load X 0 0) ,is-return) head-args '() '(still) '() (leads-goal '("A" "u1")))
				(list "lrw_directList" "is-direct" `(,@ready ,@a-node (word K) (load X 0 K) ,(is-not 'K 0)) head-args '() '(span A "reader_shape-frame" "reader_variable-frame")
					'((load A "reader_shape-frame" (word "is-direct+21"))) (ok-goal "head-of" '("A" "X")))))
		(define direct-back
			(list
				(list "lrw_directQuote" "is-direct+21" `(,@ready ,is-return) '((at A 0) 14) '("is-direct+16") '(still) '() (leads-goal '("A" "u1")))
				(list "lrw_directLambda" "is-direct+21" `(,@ready ,is-return) '((at A 0) 15) '("is-direct+16") '(still) '() (leads-goal '("A" "u1")))
				(list "lrw_directNot" "is-direct+21" `(,@ready (word V) ,(is-not 'V 14) ,(is-not 'V 15) ,is-return) '((at A 0) V) '("is-direct+16") '(still) '() (leads-goal '("A" "mz")))))

		# -- The parameters: a name, or a list of names, each of which gets the next scope
		(define (new-scope kind) `(,@ready ,@a-node (load X 0 ,kind) (word Q) (load X 8 Q) (below Z ,small) (load A "reader_scope" Z) ,(off 'X 32)))
		(define scope-changes '(span A "reader_scope" "reader_slots"))
		(define takes-ways
			(list
				(list "lrw_takesName" "takes-of" `(,@ready ,@a-node (load X 0 0) (word V) (load X 8 V) ,@(hash 'yes) ,takes-return) head-args '() '(still) '() (leads-goal '("A" "u1")))
				(list "lrw_takesHash" "takes-of" `(,@ready ,@a-node (load X 0 0) (word V) (load X 8 V) ,@(hash 'no)) head-args '() '(still) '() (refused 38))
				(list "lrw_takesShape" "takes-of" `(,@ready ,@a-node (word K) (load X 0 K) ,(is-not 'K 0) ,(is-not 'K 3) ,(is-not 'K 4)) head-args '("takes-of+79") '(still) '() (refused 37))
				(list "lrw_takesList" "takes-of" (new-scope 3) head-args '("takes-of+79") scope-changes '((load A "reader_scope" (lin 1 (1 Z)))) (ok-goal "count-names" '("Q" "mz" "A" "(Tb1 u1)")))
				(list "lrw_takesDotted" "takes-of" (new-scope 4) head-args '("takes-of+79") scope-changes '((load A "reader_scope" (lin 1 (1 Z)))) (ok-goal "count-names" '("Q" "mz" "A" "u4")))))
		(define count-args '((at X 0) C (at A 0) K))
		(define count-given `(,@ready ,@a-node (fact (eq (at X 0) 0) no "~ X = mz") (below C ,small)))
		(define a-symbol `((load X 0 0) (load X 8 V)))
		(define count-ways
			(list
				(list "lrw_countList" "count-names" `(,@ready (below C ,small) (fact (sub (lin 0 (2 C)) 0) (lin 0 (2 C)) "pAdd (pAdd mz (pMul u2 C)) mz = pAdd mz (pMul u2 C) /\\ (yb_bits u40 (pAdd mz (pMul u2 C)) /\\ yb_bits u40 (pAdd mz (pMul u2 C)))") ,takes-return)
					'(0 C (at A 0) 3) '("takes-of+42") '(still) '() (leads-goal '("A" "(pAdd mz (pMul u2 C))")))
				(list "lrw_countDotted" "count-names" `(,@ready (below C ,small) (word V) (fact (sub (lin 0 (2 C)) 1) V "pAdd V u1 = pAdd mz (pMul u2 C) /\\ (yb_bits u40 (pAdd mz (pMul u2 C)) /\\ yb_bits u40 V)") ,takes-return)
					'(0 C (at A 0) 4) '("takes-of+42") '(still) '() (leads-goal '("A" "V")))
				(list "lrw_countShape" "count-names" `(,@count-given (word K) (word J) (load X 0 J) ,(is-not 'J 0)) count-args '() '(still) '() (refused 37))
				(list "lrw_countHash" "count-names" `(,@count-given (word K) (word V) ,@a-symbol ,@(hash 'no)) count-args '() '(still) '() (refused 38))
				(list "lrw_countTwice" "count-names" `(,@count-given (word K) ,@symbol ,@a-symbol ,@(hash 'yes) ,@this-scope) count-args '() '(still) '() (refused 38))
				(list "lrw_countName" "count-names" `(,@count-given (word K) ,@symbol ,@a-symbol ,@(hash 'yes) (word H) (word Z) (load E 16 H) (load A "reader_scope" Z) ,(is-not 'H 'Z) (word Q) (load X 16 Q) (apart E 16 24 X 0 32))
					count-args '() '(span E 16 24) '((load E 16 Z)) (ok-goal "count-names" '("Q" "(pAdd u1 C)" "A" "K")))))

		# -- Names are taken back, the last one first, and bound, the first one first
		(define back-ways
			(list
				(list "lrw_backDone" "take-back" `(,@ready (word U) (word B) (fact (ltu B U) no "~ paLT B U") (word H) (word G) (load A "reader_level" H) (fact (sub H 1) G "(pAdd G u1 = H /\\ (yb_bits u40 H /\\ yb_bits u40 G))"))
					'(U (at A 0) B) '() '(spans (A "reader_undone" "reader_undone-end") (A "reader_level" "reader_scope")) '((load A "reader_undone" B) (load A "reader_level" G)) (ok-goal "next-item" '("A")))
				(list "lrw_backName" "take-back" `(,@ready ,@symbol (base U 32) (word B) (fact (ltu B (at U 32)) yes "paLT B (pAdd U u20)") (fact (sub (at U 32) 32) (at U 0) "pAdd U u20 = pAdd U u20 /\\ (yb_bits u40 (pAdd U u20) /\\ yb_bits u40 U)")
						(word G) (word J) (load U 0 V) (load U 8 G) (load U 16 J) (apart E 0 16 U 0 32))
					'((at U 32) (at A 0) B) '() '(span E 0 16) '((load E 0 G) (load E 8 J)) (ok-goal "take-back" '("U" "A" "B")))))
		(define (saved i) (+ (offset "blf_reader_bind-frame") (* 8 i)))
		(define names-ways
			(list
				(list "lrw_namesDone" "bind-names" `(,@ready (word I) (word F)) '(0 I F (at A 0)) '() '(still) '() (ok-goal "row-body-of+98" '("F" "A")))
				(list "lrw_namesNext" "bind-names" `(,@ready ,@a-node (fact (eq (at X 0) 0) no "~ X = mz") (word I) (word F) (word V) (load X 8 V) ,(off 'X 32)) '((at X 0) I F (at A 0)) '()
					'(span A "reader_bind-frame" "reader_takes-frame") `((load A "reader_bind-frame" (word "row-body-of+118")) (load A ,(saved 1) F) (load A ,(saved 2) (at X 0)) (load A ,(saved 3) I))
					(ok-goal "bind-symbol" '("A" "V" "I")))))
		(define names-back
			(list (list "lrw_namesBack" "row-body-of+118" `(,@ready ,@a-node (below I ,small) (word F) (load A ,(saved 1) F) (load A ,(saved 2) (at X 0)) (load A ,(saved 3) I) (word Q) (load X 16 Q))
				'((at A 0)) '() '(still) '() (ok-goal "bind-names" '("Q" "(pAdd u1 I)" "F" "A")))))

		(define returns (append direct-back names-back))
		(define name-ways (append bind-ways (append head-ways (append direct-ways (append takes-ways (append count-ways (append back-ways (append names-ways returns))))))))
		(define (name-way name) (or (assoc name name-ways) (error "nameways: no way" name)))
		(define F (fold (λ (F w) (apply way (cons F w))) F name-ways))
		(define F (fold (λ (F w) (apply way-go (cons F w))) F (list (car direct-back) (car names-back))))
))
