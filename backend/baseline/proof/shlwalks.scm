# The ways of the rows `shl` and `lshr` by a number Kv: below 64 `take`, `move`, the shift, for `shl` `narrow`, and `given`; else the result is known, 0, and `assign` has it
#
# The place of Y has the item's width Nw for `shl`. For `lshr` Nw is the width of that place, or 0 if it is OLD, one of the block H in front
(define-library (backend baseline proof shlwalks)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof common) ok-goal)
		(only (backend baseline proof ways) sum-text)
		(only (backend baseline proof rowchains) item-items)
		(only (backend baseline proof aluwalks) names given-way move-way way-name at-block frame start-way behind-way next-way width-items wide-items add-ways)
		(only (backend baseline proof divwalks) old-items)
		(only (backend baseline proof signedwalks) text-way count-items register same-width last-reg)
		(prefix (only (backend baseline proof signedwalks) F) backend/baseline/proof/signedwalks:))
	(export F zero-word small-ways large-ways)
	(begin
		(define F (unit "backend/baseline/proof/shlwalks"))
		(import-unit F backend/baseline/proof/signedwalks:F)
		(define (strs xs) (foldr string-append "" xs))
		(define third 65536)
		(define (shl? op) (equal? op "shl"))
		(define (row-of op) (string-append "sink-" op))

		# --The shift: G is 4 or 5
		(define (group op) (if (shl? op) 4 5))
		(define (shift-text op) (strs (list "(blo_shift " (number-text (group op)) " U V Kv)")))
		(define (shift-lemma op) (string->symbol (strs (list "blw_" op "Text"))))
		(define F (fold (λ (F op)
			(add-theorem F (shift-lemma op) '((U V Kv class))
				(strs (list #"pNat U /\ (pNat V /\ pNat Kv) -> " (sum-text (+ (+ 72 (* 256 #xC1)) (* (+ 192 (* 8 (group op))) third)) '(1 U) (list third 'V) (list (expt 2 24) 'Kv)) " = " (shift-text op)))
				'(:steps (by lia)))) F '("shl" "lshr")))
		(define shift-in '(U V Kv))

		# --The start, whose name says if Kv is SMALL and if the place is OLD
		(define (place-items op old?)
			(cond ((shl? op) (append width-items (append wide-items same-width))) (old? old-items) (else (cons '(below Nw 256) wide-items))))
		(define (started op small? old? way) (cons (strs (list (car way) (if small? "" "_large") (if old? "_old" ""))) (cdr way)))
		(define (kept-width op old?) (if (shl? op) '() (if old? '(0) '(Nw))))

		(define (small-ways op old?)
			(define row (row-of op))
			(define start (append names (append (place-items op old?) (count-items #true))))
			(define low `((low 0 4 ,(shift-text op) ,(shift-lemma op) ,shift-in)))
			(if (shl? op)
				(list (started op #true old? (start-way row start '(150) 122 '())) (move-way row 122 113)
					(text-way (way-name row 113) row 113 "move" (list register) (count-items #true) 'Qn "n" 'Nw '() 4 low "narrow" (list last-reg "Nw") 108)
					(given-way row 108 103) (next-way row 103))
				(list (started op #true old? (start-way row start '(133) 102 (kept-width op old?)))
					(behind-way row 102 '(Rv) "take" '(Nw) (cons '(below Rv 16) (item-items 'Qb "b" 'Y)) "move" '("Rv" "Y") 89 '(Nw Rv))
					(text-way (way-name row 89) row 89 "move" (list 'Nw register) (cons '(below Nw 256) (count-items #true)) 'Qa "a" 'X '() 4 low "given" (list "X" "Nw") 84)
					(next-way row 84))))

		# the word of the place that is 0, of a width that is not OLD
		(define (zero-word old?) (if old? (sum-text 2 (list third 'G)) (sum-text 2 '(256 Nw) (list third 'G))))
		(define (large-ways op old?)
			(define row (row-of op))
			(define back (if (shl? op) 144 128))
			(define start (start-way row (append names (append (place-items op old?) (append (if old? (list (list 'below 'G (expt 2 40))) '()) (append (count-items #false) '((name X Qx)))))) (if (shl? op) '(150) '(133)) back '()))
			(list
				(started op #false old? (append (take start 6) (list (frame "assign" row back '()) (ok-goal "assign" (list "A" "Qx" (zero-word old?) (number-text 0))))))
				(next-way row back)))
		(define F
			(fold add-ways F (append
				(map (λ (op) (small-ways op #false)) '("shl" "lshr"))
				(map (λ (op) (large-ways op #false)) '("shl" "lshr")))))
		# the ways behind the start are those above
		(define F (fold (λ (F ways) (add-ways F (take ways 1))) F (list (small-ways "lshr" #true) (large-ways "lshr" #true))))
))
