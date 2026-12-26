# The ways of `next` with an item on the stack, whose top is at Q: one of rank 0 is at work where it lies, any other one is copied to `current`
(define-library (backend baseline proof nextways)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof common) field offset ok-goal)
		(only (backend baseline proof ways) way)
		(prefix (only (backend baseline proof turncalls) F) backend/baseline/proof/turncalls:))
	(export F next-low next-high copied)
	(begin
		(define F (unit "backend/baseline/proof/nextways"))
		(import-unit F backend/baseline/proof/turncalls:F)
		(define str string-append)
		(define item (offset "blc_size_work"))
		(define up (offset "blc_up"))
		(define end (str "(pAdd Q " (number-text item) ")"))
		(define popped
			`((base Q ,item) (apart A 0 ,(field "stack") Q 0 ,item) (load A "top" (at Q ,item))
				(fact (eq (at Q ,item) (at A ,(field "stack"))) no ,(str "~ " end " = (pAdd A " (number-text (field "stack")) ")"))
				(fact (sub (at Q ,item) ,item) (at Q 0) ,(str end " = " end #" /\ (yb_bits u40 " end #" /\ yb_bits u40 Q)"))
				(load Q 0 Op) (load A "final" ,up)))
		(define less (str "paLT Op " (number-text up)))
		(define next-low
			(list "blw_nextLow" "next" (append popped `((fact (ltu Op ,up) yes ,less))) '((at A 0)) '() '(spans (A "top" "stack") (A "item" "current"))
				'((load A "top" (at Q 0)) (load A "item" (at Q 0))) (ok-goal "enter" '("A"))))

		# --The words of the item that are copied, each with its name
		(define copied '(("op" . Op) ("n" . Wn) ("e" . We) ("a" . Wa) ("b" . Wb) ("c" . Wc) ("d" . Wd) ("v" . Wv) ("list" . Wl) ("shift" . Ws)))
		(define (at-word name) (field (str "work_" name)))
		(define (to-current name) (+ (field "current") (at-word name)))
		(define next-high
			(list "blw_nextHigh" "next"
				(append popped `((fact (ltu Op ,up) no ,(str "~ " less))) (map (λ (w) (list 'load 'Q (at-word (car w)) (cdr w))) (cdr copied)))
				'((at A 0)) '() '(spans (A "top" "stack") (A "item" "records"))
				(append '((load A "top" (at Q 0)) (load A "item" (at A "current"))) (map (λ (w) (list 'load 'A (to-current (car w)) (cdr w))) copied) (list (list 'load 'A (to-current "front") 0)))
				(ok-goal "enter" '("A"))))
		(define F (fold (λ (F w) (apply way (cons F w))) F (list next-low next-high)))
))
