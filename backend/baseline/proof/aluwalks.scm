# The ways of the rows `add`, `sub`, `and`, `or` and `trunc`: from the item to `take`, and behind each call to the next one. (add-ways F WAYS) proves them; units of their own do so
#
# X is the new name, Y and Z are the operands, Nw is the width of the item, and Rv the register. T is the kind of the place of Y
(define-library (backend baseline proof aluwalks)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof common) saved ok-goal)
		(only (backend baseline proof ways) way way-go)
		(only (backend baseline proof rowchains) item-items)
		(prefix (only (backend baseline proof rowchains) F) backend/baseline/proof/rowchains:))
	(export F item names three given-way narrow-way move-way way-name at-block frame start-way behind-way next-way name-items width-items wide-items add-ways sum-ways bits-ways trunc-ways)
	(begin
		(define F (unit "backend/baseline/proof/aluwalks"))
		(import-unit F backend/baseline/proof/rowchains:F)
		(define str string-append)
		(define span '(span A "head-frame" "args"))
		(define item '((load A "item" Pi)))
		(define (at-block row k) (str row (str "+" (number->string k))))
		(define (way-name row k) (str "blw_" (str (list->string (filter (λ (c) (not (eq? c #\-))) (string->list row))) (if k (str "_" (number->string k)) ""))))

		# --Items
		# the word FIELD of the item, a name, as V
		(define (name-items q field v)
			(append (item-items q field v) `((below ,v 4096) (fact (ltu ,v 4096) yes ,(str "paLT " (symbol->string v) " " (number-text 4096))))))
		(define width-items
			(append (item-items 'Qn "n" 'Nw)
				'((below Nw 65) (below Nm 64) (fact (sub Nw 1) Nm #"(pAdd Nm u1 = Nw /\ (yb_bits u40 Nw /\ yb_bits u40 Nm))") (fact (ltu Nm 64) yes "paLT Nm u40"))))
		# the place of Y has the width Nw
		(define wide-items `((below T 256) (below G ,(expt 2 40)) (name Y Q) (load Q 0 (lin 0 (1 T) (256 Nw) (65536 G))) (load A "gen" G) (fact (eq G G) yes)))

		# --Ways
		# from the start of ROW with ITEMS to `take`, which goes back to its block at K. KEPT are values that the frame of `take` has for later
		(define (frame callee row k kept)
			(cons (list 'load 'A (str callee "-frame") (list 'word (at-block row k))) (zip (λ (v i) (list 'load 'A (saved callee i) v)) kept (iota 1 1 (+ 1 (length kept))))))
		(define (start-way row items through k kept)
			(list (way-name row #false) row (append item items) '((at A 0)) (map (λ (k) (at-block row k)) through) span (frame "take" row k kept) (ok-goal "take" '("A"))))
		# from the block of ROW at K, with PARAMS behind A and the words KEPT of the frame of CALLER, to CALLEE with ARGS, which goes back to the block at TO
		(define (behind-way row k params caller kept items callee args to saves)
			(list (way-name row k) (at-block row k)
				(append item (append (zip (λ (v i) (list 'load 'A (saved caller i) v)) kept (iota 1 1 (+ 1 (length kept)))) items))
				(cons '(at A 0) params) '() span (frame callee row to saves) (ok-goal callee (cons "A" args))))
		(define (next-way row k) (list (way-name row k) (at-block row k) '((load A "gen" G)) '((at A 0)) '() span '() (ok-goal "next" '("A"))))
		(define (add-ways F ways)
			(fold (λ (F w) (apply way-go (cons F w))) (fold (λ (F w) (apply way (cons F w))) F ways) (cdr ways)))

		(define register '((below Rv 16)))
		(define names (append (name-items 'Qa "a" 'X) (name-items 'Qb "b" 'Y)))
		(define three (append names (name-items 'Qc "c" 'Z)))
		(define (given-way row k to) (behind-way row k '() "narrow" '() (append (item-items 'Qa "a" 'X) (item-items 'Qn "n" 'Nw)) "given" '("X" "Nw") to '()))
		(define (narrow-way row k caller to) (behind-way row k '() caller '(Rv) (append register (item-items 'Qn "n" 'Nw)) "narrow" '("Rv" "Nw") to '()))
		(define (move-way row k to) (behind-way row k '(Rv) "take" '() (append register (item-items 'Qb "b" 'Y)) "move" '("Rv" "Y") to '(Rv)))
		# G is the operation of `alu`
		(define (sum-ways row g)
			(list
				(start-way row (append three (append width-items (append wide-items '((fact (eq Nw Nw) yes))))) '(112) 106 '())
				(move-way row 106 97)
				(behind-way row 97 '() "move" '(Rv) (append register (item-items 'Qc "c" 'Z)) "alu" (list "Rv" "Z" (number-text g)) 88 '(Rv))
				(narrow-way row 88 "alu" 83) (given-way row 83 78) (next-way row 78)))
		(define (bits-ways row g)
			(list
				(start-way row (append three (cons '(below Nw 65) wide-items)) '(93) 84 '(Nw))
				(behind-way row 84 '(Rv) "take" '(Nw) (append register (item-items 'Qb "b" 'Y)) "move" '("Rv" "Y") 71 '(Nw Rv))
				(behind-way row 71 '() "move" '(Nw Rv) (append register (item-items 'Qc "c" 'Z)) "alu" (list "Rv" "Z" (number-text g)) 62 '(Nw))
				(behind-way row 62 '() "alu" '(Nw) (item-items 'Qa "a" 'X) "given" '("X" "Nw") 57 '())
				(next-way row 57)))
		(define trunc-ways
			(let ((row "sink-trunc"))
				(list (start-way row (append names width-items) '() 66 '()) (move-way row 66 57) (narrow-way row 57 "move" 52) (given-way row 52 47) (next-way row 47))))
))
