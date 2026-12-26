# A theorem on set variables for classes that are sets: `(lifted F NAME FIXED BINDERS SPECS TEXT PROOF)` proves TEXT of the names of the classes, from PROOF
# of TEXT of those of the sets. A spec is (SET CLASS), FIXED has the other classes, BINDERS more binders; the hypothesis of the class X is `hX: xSet X`.
# With (SET CLASS NAT) there is none: TEXT is an implication, and NAT proves `pNat CLASS` from what it assumes
(define-library (frontend lisp reader proof lifts)
	(import (owl toplevel)
		(backend object proof tac)
		(only (frontend lisp source fine) add-theorem))
	(export lifted)
	(begin
		(define str string-append)
		(define (cat . xs) (string->symbol (apply str xs)))
		(define (lifted F name fixed binders specs text proof)
			(define sets (map car specs)) (define classes (map cadr specs)) (define d (length specs))
			(define (of names) (apply text (map symbol->string names)))
			(define equal (foldr (λ (s r) (let ((e (str (symbol->string (car s)) " = " (symbol->string (cadr s))))) (if r (str e #" /\ (" r ")") e))) #false specs))
			(define equals (foldr (λ (i r) (if r `(iand ,(at d i) ,r) (at d i))) #false (iota 1 1 (+ d 1))))
			(define congruence (cat (symbol->string name) "_c"))
			(define variables (filter (λ (b) (not (string? (cadr b)))) binders)) (define hyps (filter (λ (b) (string? (cadr b))) binders))
			(define F1
				(add-theorem F congruence (append (list (append fixed classes '(class))) variables (list (append sets '(set)))) (str equal " -> ((" (of sets) ") <-> (" (of classes) "))") '(:steps (by congr))))
			(define numbers? (find (λ (s) (pair? (cddr s))) specs)) (define closed (map cadr (filter (λ (s) (null? (cddr s))) specs)))
			(define (set-of s i) (if (null? (cddr s)) `(La1i ,(cat "h" (symbol->string (cadr s)))) `(Lsyl abl_natSet (Lsyl ,(caddr s) ,(up i)))))
			(define all (foldr (λ (s p) (λ (i) `(!! opsUse ,(car s) ,(set-of s i) ,(p (+ i 1))))) (λ (i) `(mpbid (Lsyl ,congruence ,equals) (La1i ,proof))) specs))
			(add-theorem F1 name (append (list (append fixed classes '(class))) variables hyps (map (λ (c) (list (cat "h" (symbol->string c)) (str "xSet " (symbol->string c)))) closed)) (of classes)
				(named (if numbers? `(Lmpd Lid ,(all 0)) `(ax_mp tru ,(all 0))))))
))
