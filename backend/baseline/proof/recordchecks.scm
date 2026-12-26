# The ways through the checks of a record, none of which writes: its op, the words that it doesn't use, its blocks, its stage and its types
#
# The record is at Q and has the op I and E words; its word K lies at PK. U is what is left of D, the word of the table `used`
(define-library (backend baseline proof recordchecks)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof common) field offset ok-goal)
		(only (backend baseline proof ways) way way-steps)
		(prefix (only (backend baseline proof spell) F) backend/baseline/proof/spell:))
	(export F read-op lap exits rank-ways types-start types-lap types-end wrapped below-by nat-bits)
	(begin
		(define F (unit "backend/baseline/proof/recordchecks"))
		(import-unit F backend/baseline/proof/spell:F)
		(define str string-append)
		(define used (field "used"))
		(define any-type (offset "blc_any-type"))
		(define (nat-bits x y) (str "(yb_bits u40 " x #" /\ yb_bits u40 " y ")"))
		# X less Y is V, and that round 2^64
		(define (below-by x y v) (str "pAdd " v " " y " = " x #" /\ " (nat-bits x v)))
		(define (wrapped x y v) (str "paRem (pAdd " v " " y ") (pow2 u40) " x #" /\ " (nat-bits x v)))
		(define (sum x y z) (str "cgr_sum " x " " y " " z))
		(define record '((at A 0) (at Q 0) E I))
		(define (minus k v) `((word ,v) (fact (sub I ,k) ,v ,(below-by "I" (number-text k) (symbol->string v)))))
		(define (minus-wrap k v) `((word ,v) (fact (sub I ,k) ,v ,(wrapped "I" (number-text k) (symbol->string v)) wrap)))
		(define (isnt x k) `(fact (eq ,x ,k) no ,(str "~ " (symbol->string x) " = " (number-text k))))
		# the word at OFFS behind Q, at P, is V
		(define (word-at offs p v) `((fact (add (at Q 0) ,offs) (at ,p 0) ,(sum "Q"(number-text offs) (symbol->string p))) (base ,p 8) (load ,p 0 ,v)))
		(define entry `((word Is) (fact (shl 3 I) Is "cgr_shl u8 I Is") (fact (add (at A ,used) Is) (at Uq 0) ,(sum (str "(pAdd A " (number-text used) ")") "Is" "Uq")) (base Uq 8) (load Uq 0 D)))
		(define (still-way name block items params through goal) (list name block items params through '(still) '() goal))

		(define read-op
			(still-way "blw_recordOp" "next-record+235"
				`((base Q 8) (word E) (word I) (load A "lowest" Lw) (load A "ops" Ko) (word Do) (fact (sub I Lw) Do ,(below-by "I" "Lw" "Do")) (fact (ltu Do Ko) yes "paLT Do Ko") ,@entry)
				record '() (ok-goal "unused" '("u1" "D" "A" "Q" "E" "I"))))

		# --Word J of the 7: it is used, or 0
		(define (lap used?)
			(still-way (if used? "blw_recordHas" "blw_recordLacks") "unused"
				`((base Q 8) (word E) (word I) (word J) (word U) (word Jn) (word Un) (fact (ltu J 8) yes "paLT J u8")
					(fact (trunc 1 U) ,(if used? 1 0) ,(str "pNat " (if used? "u1" "mz") #" /\ paRem U u2 " (if used? "u1" "mz")))
					,@(if used? '() `((word Js) (fact (shl 3 J) Js"cgr_shl u8 J Js") (fact (add (at Q 0) Js) (at Pj 0) ,(sum "Q" "Js" "Pj")) (base Pj 8) (load Pj 0 0)))
					(fact (add J 1) Jn ,(sum "J" "u1" "Jn")) (fact (shr 1 U) Un "cgr_shr u2 U Un"))
				'(J U (at A 0) (at Q 0) E I) '("next-record+46") (ok-goal "unused" '("Jn" "Un" "A" "Q" "E" "I"))))
		# behind them D has how many blocks it names: none, 1 in `b` or 2 in `c` and `d`
		(define (given-one x) `(fact (ltu ,x Gv) yes ,(str "paLT " (symbol->string x) " Gv")))
		(define exits
			(map (λ (k)
				(still-way (str "blw_recordBlocks" (number->string k)) "unused"
					`((base Q 8) (word E) (word I) (word U) ,@entry (fact (shr 7 D) ,k ,(str "cgr_shr u80 D " (number-text k)))
						,@(case k ((0) '()) ((1) `((load A "given" Gv) ,@(word-at 32 'P4 'Wb) ,(given-one 'Wb)))
							(else `((load A "given" Gv) ,@(word-at 40 'P5 'Wc) ,@(word-at 48 'P6 'Wd) ,(given-one 'Wc) ,(given-one 'Wd)))))
					'(8 U (at A 0) (at Q 0) E I) '("next-record+224") (ok-goal "next-record+204" '("A" "Q" "E" "I"))))
				'(0 1 2)))

		# --In rank 2: no branch is open where a body starts, and the op is of its stage. These ways are proved in `recordranks` and `recordstages`
		(define ranked '((base Q 8) (word E) (load A "rank" 2)))
		(define nested '((load A "open" Zo) (load A "opens" Zo) (fact (eq Zo Zo) yes)))
		(define no-lambda '((load A "lambda" Ln) (load A "lambda-end" Ln) (fact (eq Ln Ln) yes)))
		(define begins `(,@(word-at 32 'P4 'Wb) (fact (ltu 26 Wb) yes ,(str "paLT " (number-text 26) " Wb"))))
		(define not-start (list (isnt 'I 0) (isnt 'I 37) (isnt 'I 80)))
		(define checks '("next-record+197" "next-record+192" "next-record+187" "next-record+177" "next-record+176" "next-record+170"))
		(define (rank-way name items i) (still-way name "next-record+204" items `((at A 0) (at Q 0) E ,i) checks (ok-goal "next-record+134" (list "A" "Q" "E" (if (number? i) (number-text i) "I")))))
		(define u53 (number-text 83))
		(define (text-fact op x y v text) (list 'fact (list op x y) v text))
		(define late-facts (list (text-fact 'ltu 'I 83 'no (str "~ paLT I " u53)) (isnt 'I 83) (isnt 'I 95)))
		(define above-85 (text-fact 'ltu 85 'I 'yes (str "paLT " (number-text 85) " I")))
		(define rank-ways
			(list
				(rank-way "blw_recordLow" '((base Q 8) (word E) (word I) (load A "rank" Rk) (fact (eq Rk 2) no "~ Rk = u2")) 'I)
				(rank-way "blw_recordAny" (append ranked nested) 0)
				(rank-way "blw_recordProgram" (append ranked nested) 37)
				(rank-way "blw_recordConstant" (append ranked nested) 80)
				(rank-way "blw_recordRuntime" `(,@ranked (word I) ,@not-start ,@(minus-wrap 83 'Dg) (fact (ltu 2 Dg) yes "paLT u2 Dg") ,(text-fact 'ltu 'I 83 'yes (str "paLT I " u53))) 'I)
				(rank-way "blw_recordEntry" `(,@ranked ,@nested ,@no-lambda ,@begins (load A "stage" 0)) 83)
				(rank-way "blw_recordOpens" `(,@ranked ,@nested ,@no-lambda ,@begins (load A "stage" 2) (word I) ,@not-start ,@late-facts ,@(minus 83 'Dg) (fact (ltu 2 Dg) no "~ paLT u2 Dg")
					,@(minus-wrap 86 'Dh) (fact (ltu 3 Dh) yes "paLT (Tb1 u1) Dh") ,(text-fact 'ltu 85 'I 'no (str "~ paLT " (number-text 85) " I"))) 'I)
				(rank-way "blw_recordSlots" `(,@ranked ,@no-lambda (load A "stage" 1) (word I) ,@not-start ,@late-facts ,@(minus 83 'Dg) (fact (ltu 2 Dg) yes "paLT u2 Dg")
					,@(minus 86 'Dh) (fact (ltu 3 Dh) no "~ paLT (Tb1 u1) Dh") ,above-85) 'I)
				(rank-way "blw_recordInner" `(,@ranked ,@no-lambda (load A "stage" 2) (word I) ,@not-start ,@late-facts ,@(minus 83 'Dg) (fact (ltu 2 Dg) yes "paLT u2 Dg")
					,@(minus 86 'Dh) (fact (ltu 3 Dh) yes "paLT (Tb1 u1) Dh") ,above-85) 'I)
				(rank-way "blw_recordLambda" `(,@ranked (load A "lambda" Ln) (load A "lambda-end" Le) (fact (eq Ln Le) no "~ Ln = Le") (load A "stage" 2)) 95)))

		# --Only the block 0 of rank 0 has types to check
		(define types-start
			(list (still-way "blw_recordTyped" "next-record+134" '((base Q 8) (word E)) '((at A 0) (at Q 0) E 0) '() (ok-goal "types" '("mz" "A" "Q" "E")))
				(still-way "blw_recordUntyped" "next-record+134" `((base Q 8) (word E) (word I) ,(isnt 'I 0)) record '() (ok-goal "next-record+122" '("A" "Q" "E")))))
		(define types-lap
			(still-way "blw_recordType" "types"
				`((base Q 8) (word E) (word J) (word Jn) (word Js) (word Ql) (fact (ltu J E) yes "paLT J E") (fact (add (at Q 0) 64) Ql ,(sum "Q" "u40" "Ql")) (fact (shl 3 J) Js "cgr_shl u8 J Js")
					(fact (add Ql Js) (at Pj 0) ,(sum "Ql" "Js" "Pj")) (base Pj 8) (load Pj 0 X) ,(isnt 'X any-type) (fact (add J 1) Jn ,(sum "J" "u1" "Jn")))
				'(J (at A 0) (at Q 0) E) '() (ok-goal "types" '("Jn" "A" "Q" "E"))))
		(define types-end
			(still-way "blw_recordTypes" "types" '((base Q 8) (word E) (fact (ltu E E) no "~ paLT E E")) '(E (at A 0) (at Q 0) E) '() (ok-goal "next-record+122" '("A" "Q" "E"))))
		(define F (fold (λ (F w) (apply way (cons F w))) F `(,read-op ,(lap #true) ,(lap #false) ,@exits ,@types-start ,types-lap ,types-end)))
))
