# 1 turn of `copy-down` in each of the 3 places of `goes-in-front`: the word X at D goes to E, and the loop is at both next
(define-library (frontend lisp reader proof copyway)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(only (backend baseline proof common) ok-goal)
		(only (backend baseline proof ways) way)
		(prefix (only (frontend lisp reader proof smallway) F) frontend/lisp/reader/proof/smallway:))
	(export F turns)
	(begin
		(define F (unit "frontend/lisp/reader/proof/copyway"))
		(import-unit F frontend/lisp/reader/proof/smallway:F)
		(define str string-append)

		(define (back v) (let ((up (str "(pAdd " v " u8)"))) (str "(" up " = " up #" /\ (yb_bits u40 " up #" /\ yb_bits u40 " v "))")))
		# the block BLOCK has the values KEPT behind the 2 places
		(define (turn name block kept words)
			(list name block
				`((in "lrw_ready" "reader") ,@(map (λ (v) (list 'word v)) (cons 'F kept)) (base D 8) (base E 8) (load D 0 X)
					(fact (eq (at D 8) F) no "~ pAdd D u8 = F")
					(fact (sub (at D 8) 8) (at D 0) ,(back "D")) (fact (sub (at E 8) 8) (at E 0) ,(back "E")))
				`((at D 8) (at E 8) (at A 0) ,@kept F) '() '(span E 0 8) '((load E 0 X))
				(ok-goal block `("D" "E" "A" ,@words "F"))))
		(define turns
			(list (turn "lrw_copyRow" "row-end-copy-down+10" '() '()) (turn "lrw_copyConsts" "blocks-done-copy-down+42" '(H) '("H")) (turn "lrw_copyRuntime" "blocks-done-copy-down+93" '() '())))
		(define F (fold (λ (F t) (apply way (cons F t))) F turns))
))
