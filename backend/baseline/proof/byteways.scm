# The ways of `row-octets`: from its start to the last word of its list, 1 turn over an octet of that word, and from the last turn to the pushes
(define-library (backend baseline proof byteways)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof common) field offset ok-goal)
		(only (backend baseline proof ways) way way-steps)
		(only (backend baseline proof zeros) current at-work)
		(only (backend baseline proof cutways) num-of put-slot words-of size-of)
		(prefix (only (backend baseline proof zeros) F) backend/baseline/proof/zeros:))
	(export F start-way turn-way end-way start-steps turn-steps end-steps items-of many eighths full)
	(begin
		(define F (unit "backend/baseline/proof/byteways"))
		(import-unit F backend/baseline/proof/zeros:F)
		(define str string-append)
		(define item (offset "blc_size_work"))
		(define blocks (expt 2 40))
		(define many (expt 2 27))
		# what a list has at most words, but the last one, and what this one is below
		(define eighths (expt 2 24))
		(define full (expt 2 56))
		(define most (- (expt 2 64) 1))
		(define loop-goal (λ (i w) (ok-goal "octets" (list i w "A"))))

		# --The slot, the number of octets, 8 Hv + Rv, and the last word Wv, which lies at Qv
		(define length-text "(pAdd (pMul u8 Hv) Rv)")
		(define start-way
			(list "blr_octets_start" "row-octets"
				(list '(grouped) at-work (list 'below 'Cv most) (list 'below 'Hv eighths) '(below Rv 8) (list 'below 'Wv full)
					(list 'load 'A (current "c") 'Cv) '(load A "slot" Cv) '(load A "slots" Sl) '(fact (eq Cv Cv) yes "Cv = Cv") '(fact (ltu Cv Sl) yes "paLT Cv Sl")
					(list 'load 'A (current "v") '(lin 0 (8 Hv) (1 Rv))) (list 'fact (list 'ltu '(lin 0 (8 Hv) (1 Rv)) many) 'yes (str "paLT " length-text " " (number-text many)))
					(list 'load 'A (current "e") '(lin 1 (1 Hv))) '(fact (eq (lin 1 (1 Hv)) (lin 1 (1 Hv))) yes "(pAdd u1 Hv) = (pAdd u1 Hv)")
					'(fact (sub (lin 1 (1 Hv)) 1) Hv "(pAdd Hv u1 = (pAdd u1 Hv) /\\ (yb_bits u40 (pAdd u1 Hv) /\\ yb_bits u40 Hv))")
					(list 'load 'A (current "front") 0) '(fact (ltu Hv 0) no "~ paLT Hv mz") '(fact (sub Hv 0) Hv "(pAdd Hv mz = Hv /\\ (yb_bits u40 Hv /\\ yb_bits u40 Hv))")
					(list 'load 'A (current "list") 'Lk) (list 'load 'A (current "shift") 0) '(base Qv 8) '(load Qv 0 Wv) '(apart A "slot" "slots" Qv 0 8)
					'(fact (add Lk (lin 0 (8 Hv))) (at Qv 0) "cgr_sum Lk (pAdd mz (pMul u8 Hv)) Qv"))
				'((at A 0)) '("row-octets+289") '(span A "slot" "slots") '((load A "slot" (lin 1 (1 Cv)))) (loop-goal "Rv" "Wv")))
		(define start-steps (apply way-steps start-way))
		(define F (apply way (cons F start-way)))

		# --1 octet, Tv, of the word
		(define turn-way
			(list "blr_octets_turn" "octets"
				(list '(below Iv 8) '(below Jv 8) (list 'below 'Qv (quotient full 256)) '(below Tv 256)
					'(fact (eq Iv 0) no "~ Iv = mz") '(fact (sub Iv 1) Jv "(pAdd Jv u1 = Iv /\\ (yb_bits u40 Iv /\\ yb_bits u40 Jv))"))
				'(Iv (lin 0 (256 Qv) (1 Tv)) (at A 0)) '() '(still) '() (loop-goal "Jv" "Qv")))
		(define turn-steps (apply way-steps turn-way))
		(define F (apply way (cons F turn-way)))

		# --Items in the order of the pushes, as in `cutways`: 3 and 4 are free. E is the number of the words
		(define (items-of e)
			(append (put-slot 2 'Cv 3 1)
				(list (list "op-put-words" 0 0 0 0 0 8 e 'Lk 0)
					(list "op-put-octets" 8 0 1 3 4 0) (num-of 4 (list 'lin (+ (expt 2 31) 5) '(16 Vv))) (num-of 3 0)
					(list "any-block" 0 0 'Lv 0 0 0 2 (list 'at 'A (field "types")) 0)
					(list "op-new" 0 3 4 'Lv 1 1 1 (list 'at 'A (field "numbers")) 2) (num-of 4 (list 'lin 8 (list 8 e))) (num-of 3 0))))
		(define octets-items (items-of 'Ev))
		(define octets (size-of octets-items))
		(define (at-top k) (if (= k 0) "Pv" (str "(pAdd Pv " (number-text k) ")")))
		(define (back k) (let ((to (at-top (+ k item))) (from (at-top k))) (str "(pAdd " from " " (number-text item) " = " to #" /\ (yb_bits u40 " to #" /\ yb_bits u40 " from "))")))
		(define backs
			(foldr (λ (i r) (let ((k (* item (car i)))) (if (member (cadr i) '("op-set" "op-put-octets")) (cons (list 'fact (list 'sub (list 'at 'Pv (+ k item)) item) (list 'at 'Pv k) (back k)) r) r)))
				'() (zip cons (iota 0 1 (length octets-items)) octets-items)))
		(define end-way
			(list "blr_octets_end" "octets"
				(append (list '(grouped) at-work (list 'below 'Vv many) (list 'below 'Ev many)
						(list 'load 'A (current "c") 'Cv) (list 'load 'A (current "v") 'Vv) (list 'load 'A (current "e") 'Ev) (list 'load 'A (current "list") 'Lk))
					backs
					(list (list 'below 'Bc blocks) '(load A "block-count" Bc) '(load A "shift" Sh) '(load A "blocks-end" Be) '(word Lv)
						'(fact (sub Bc Sh) Lv "(pAdd Lv Sh = Bc /\\ (yb_bits u40 Bc /\\ yb_bits u40 Lv))") '(fact (ltu Bc Be) yes "paLT Bc Be")
						'(load A "top" (at Pv 0)) (list 'base 'Pv octets) (list 'apart 'A 0 "stack" 'Pv 0 octets) (list 'apart 'A "blocks" "args" 'Pv 0 octets)))
				'(0 0 (at A 0)) '()
				(list 'spans '(A "top" "stack") (list 'Pv 0 octets) '(A "block-count" "blocks-seen"))
				(append (list (list 'load 'A "top" (list 'at 'Pv octets)) '(load A "block-count" (lin 1 (1 Bc))))
					(foldr append '() (zip (λ (i xs) (map (λ (w) (list 'load 'Pv (+ (* item i) (car w)) (cdr w))) (words-of xs))) (iota 0 1 (length octets-items)) octets-items)))
				(ok-goal "next" '("A"))))
		(define end-steps (apply way-steps end-way))
		(define F (apply way (cons F end-way)))
	))
