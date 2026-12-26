# The ways of the rows `zext`, `to-word` and `to-code`, which go on in the block `copy` with a width W: Nw from the item, or a number
#
# (copy-ways ROW ITEMS W) are those from the start of ROW with the ITEMS of its width, by the place of Y: a known one of the kind T, for `assign`; one of this block that is in
# a register or its cell, and one of the block H, both for `take`. COPY-BACK are those behind `take`, `move` and `given`, and KNOWN-BACK that behind `assign`
(define-library (backend baseline proof copywalks)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof common) ok-goal)
		(only (backend baseline proof ways) way-go sum-text)
		(only (backend baseline proof rowchains) item-items)
		(only (backend baseline proof aluwalks) item at-block frame behind-way next-way name-items add-ways)
		(prefix (only (backend baseline proof aluwalks) F) backend/baseline/proof/aluwalks:))
	(export F copy-ways known-word copy-back known-back)
	(begin
		(define F (unit "backend/baseline/proof/copywalks"))
		(import-unit F backend/baseline/proof/aluwalks:F)
		(define span '(span A "head-frame" "args"))
		(define gen `((below G ,(expt 2 40)) (load A "gen" G)))
		(define own (append '((below J 256) (name Y Q) (load Q 0 (lin 0 (1 T) (256 J) (65536 G))) (fact (eq G G) yes)) gen))
		(define (known-word w) (if (number? w) (sum-text (* 256 w) '(1 T) '(65536 G)) (sum-text 0 '(1 T) (list 256 w) '(65536 G))))
		(define (copy-ways row items w)
			(define names (append (name-items 'Qa "a" 'X) (name-items 'Qb "b" 'Y)))
			(define (name kind) (string-append "blw_" (string-append kind (list->string (filter (λ (c) (not (eq? c #\-))) (string->list row))))))
			# T first, as the sum that is written has it first
			(define (start kind first rest ends goal)
				(list (name kind) row (append item (append names (append first (append items rest)))) '((at A 0)) '("copy" "copy+85") span ends goal))
			(define (taken kind first rest) (start kind first rest (frame "take" "copy" 54 (list w)) (ok-goal "take" '("A"))))
			(list
				(start "known" '((below T 256) (fact (ltu T 2) no "~ paLT T u2")) (append own '((load Q 8 Vx) (name X Qx))) (frame "assign" "copy" 80 '())
					(ok-goal "assign" (list "A" "Qx" (known-word w) "Vx")))
				(taken "own" '((below T 2) (fact (ltu T 2) yes "paLT T u2")) own)
				(taken "other" '() (append '((below K 65536) (below H 281474976710656) (name Y Q) (load Q 0 (lin 0 (1 K) (65536 H))) (fact (eq H G) no "~ H = G")) '((load A "gen" G))))))
		(define copy-back
			(list
				(behind-way "copy" 54 '(Rv) "take" '(Nw) (cons '(below Rv 16) (item-items 'Qb "b" 'Y)) "move" '("Rv" "Y") 45 '(Nw))
				(behind-way "copy" 45 '() "move" '(Nw) (item-items 'Qa "a" 'X) "given" '("X" "Nw") 40 '())
				(next-way "copy" 40)))
		(define known-back (next-way "copy" 80))
		(define F (apply way-go (cons (add-ways F (cons known-back copy-back)) known-back)))
))
