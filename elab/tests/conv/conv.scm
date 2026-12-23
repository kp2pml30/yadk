# conversion of (core conv), run by conv.sh: the cases, or with an argument a nest of 100000
(import (owl toplevel) (ya sys) (core context) (core conv))

(define ctx (ctx-add-def (ctx-add-def ctx-empty 'y (list '() '(z) '())) 'all (list '() '(al x (p x)) '((x nat)))))
(define (nest n e) (if (= n 0) e (nest (- n 1) (list 'k '(a) e))))
(define (conv e1 e2) (conversion ctx e1 e2))

(define cases
	(list
		(list "equal, not shared" (conv (nest 3 '(z)) (nest 3 (list 'z))) '(#false))
		(list "an unfolding at the end" (conv (nest 2 '(y)) (nest 2 '(z))) '((k (a) (k (a) (:unfold y () () (z))))))
		(list "beside equal arguments" (conv '(k (y) (k (a) (b))) '(k (z) (k (a) (b)))) '((k (:unfold y () () (z)) (k (a) (b)))))
		(list "other terms" (conv (nest 2 '(b)) (nest 2 '(z))) 'fail)
		(list "another arity" (conv '(k (a)) '(k (a) (a))) 'fail)
		(list "a dummy met" (conv '(all) '(al v (p v))) '((:unfold all () (v) (al v (p v)))))
		(list "a dummy met twice" (conv '(all) '(al v (p w))) 'fail)))

(define (main sys)
	(if (null? (cdr (command-line sys)))
		(let ((bad (filter (λ (t) (not (equal? (cadr t) (caddr t)))) cases)))
			(for-each (λ (t) (debug-print "FAIL conv: " (car t) ": got " (cadr t))) bad)
			(if (null? bad) 0 1))
		(let ((r (conv (nest 100000 '(y)) (nest 100000 '(z)))))
			(if (and (pair? r) (equal? (car r) (nest 100000 '(:unfold y () () (z))))
					(equal? (locate-clash ctx (nest 2 '(b)) (nest 2 '(z))) '(clash (b) (2 2) (z) (2 2)))
					(eq? (car (locate-clash ctx (nest 100000 '(b)) (nest 100000 '(z)))) 'clash)) 0 1))))
