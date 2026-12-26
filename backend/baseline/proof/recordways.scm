# The ways of `next` that write: with an empty stack to the check of a record, whose start of a body in rank 2 sets the ops that may come, and the copy of the record
#
# The record is at Q and has the op I and E words; its word K lies at PK, and the input ends at Zs
(define-library (backend baseline proof recordways)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof common) field offset ok-goal)
		(only (backend baseline proof ways) way way-steps)
		(only (backend baseline proof recordchecks) wrapped below-by)
		(prefix (only (backend baseline proof recordchecks) F) backend/baseline/proof/recordchecks:))
	(export F next-ways copy)
	(begin
		(define F (unit "backend/baseline/proof/recordways"))
		(import-unit F backend/baseline/proof/recordchecks:F)
		(define str string-append)
		(define stack (field "stack"))
		(define (sum x y z) (str "cgr_sum " x " " y " " z))
		(define (outside p) `(apart A 0 ,stack ,p 0 8))
		(define (word-at offs p v) `((fact (add (at Q 0) ,offs) (at ,p 0) ,(sum "Q" (number-text offs) (symbol->string p))) (base ,p 8) ,(outside p) (load ,p 0 ,v)))
		(define (isnt x k) `(fact (eq ,x ,k) no ,(str "~ " (symbol->string x) " = " (number-text k))))
		(define minus-u53 (λ (wrap?) (if wrap? `(fact (sub I 83) Dg ,(wrapped "I" (number-text 83) "Dg") wrap) `(fact (sub I 83) Dg ,(below-by "I" (number-text 83) "Dg")))))

		(define at-end
			`((base Q 8) ,(outside 'Q) (load A "top" (at A ,stack)) (fact (eq (at A ,stack) (at A ,stack)) yes) (load A "next" (at Q 0)) (load A "stop" Zs) (fact (eq (at Q 0) Zs) no "~ Q = Zs")
				(load A "records" C) (word Cn) (word Df) (word Bf) (word Zf) (fact (add C 1) Cn "paRem (pAdd C u1) (pow2 u40) Cn /\\ yb_bits u40 Cn" wrap)
				(fact (sub Zs (at Q 0)) Df ,(below-by "Zs" "Q" "Df")) (fact (ltu Df 64) no "~ paLT Df u40") ,@(word-at 16 'P2 'E)
				(fact (sub Df 64) Bf ,(below-by "Df" "u40" "Bf")) (fact (shr 3 Bf) Zf "cgr_shr u8 Bf Zf") (fact (ltu Zf E) no "~ paLT Zf E")))
		(define (next-way name i items ends)
			(list name "next" (append at-end items) '((at A 0)) '("next-record") (if (null? ends) '(spans (A "records" "rank")) '(spans (A "records" "rank") (A "lowest" "final"))) ends
				(ok-goal "next-record+235" (list "A" "Q" "E" (if (number? i) (number-text i) "I")))))
		(define next-ways
			(list
				(next-way "blw_readLow" 'I '((load Q 0 I) (load A "rank" Rk) (fact (eq Rk 2) no "~ Rk = u2")) '())
				(next-way "blw_readProgram" 37 '((load Q 0 37) (load A "rank" 2)) '((load A "lowest" 37) (load A "ops" 43)))
				(next-way "blw_readOpens" 'I `((load Q 0 I) (load A "rank" 2) (word Dg) ,(isnt 'I 37) ,(minus-u53 #false) (fact (ltu 2 Dg) no "~ paLT u2 Dg")) '((load A "lowest" 83) (load A "ops" 18)))
				(next-way "blw_readOther" 'I `((load Q 0 I) (load A "rank" 2) (word Dg) ,(isnt 'I 37) ,(minus-u53 #true) (fact (ltu 2 Dg) yes "paLT u2 Dg")) '())))

		# --The copy, to `current`
		(define current (field "current"))
		(define names '((8 P1 Wn) (16 P2 E) (24 P3 Wa) (32 P4 Wb) (40 P5 Wc) (48 P6 Wd) (56 P7 Wv)))
		(define copy
			(list "blw_recordCopy" "next-record+122"
				`((base Q 8) ,(outside 'Q) (load Q 0 I) (word Es) ,@(foldr append '() (map (λ (w) (word-at (car w) (cadr w) (caddr w))) names)) (word Ql) (word Qn)
					(fact (add (at Q 0) 64) Ql ,(sum "Q" "u40" "Ql")) (fact (shl 3 E) Es "cgr_shl u8 E Es") (fact (add Ql Es) Qn ,(sum "Ql" "Es" "Qn")))
				'((at A 0) (at Q 0) E) '() '(spans (A "next" "records"))
				`((load A "next" Qn) (load A "item" (at A ,current)) (load A ,current I) ,@(map (λ (w) `(load A ,(+ current (car w)) ,(caddr w))) names)
					(load A ,(+ current 64) 0) (load A ,(+ current (offset "blf_work_list")) Ql) (load A ,(+ current (offset "blf_work_shift")) 0))
				(ok-goal "enter" '("A"))))
		(define F (fold (λ (F w) (apply way (cons F w))) F (append next-ways (list copy))))
))
