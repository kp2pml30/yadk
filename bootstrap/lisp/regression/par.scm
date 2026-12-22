# par-map, run by par.sh with YA_LISP_JOBS 1, 2 and 8: MODE selects the case
(import (ya sys) (ya par) (ya store))

(define k (expt 3 80))
(define tag "item-")

# for the case big
(define big (map (λ (i) (list i (string->symbol (string-append "s" (number->string i))) "abc")) (iota 0 1 30000)))

# captured free variables, bignums, strings, symbols, nested lists and a map
(define (f x)
	(list x (* x k) (string-append tag (number->string x)) (if (even? x) 'even 'odd)
		(list (iota 0 1 (remainder x 5)) (list->string (list #\λ))) (put empty x (- 0 x))))

(define (main sys)
	(let ((xs (iota 0 1 40)) (mode (cadr (command-line sys))))
		(cond
			((equal? mode "map")
				(let ((ys (par-map f xs)))
					(if (equal? ys (map f xs))
						(debug-print ys)
						(error "par-map is not map:" ys))))
			((equal? mode "store")
				(debug-print (par-map (λ (x)
					(lets ((term st ((store-lvar c-store) ((store-new c-store)) x))
							(kind i args ((store-view c-store) st term))) i)) xs)))
			((equal? mode "store-budget")
				# 256 jobs on 1 worker, 1024 epochs each: 2^18 epochs across jobs
				(let ((jobs (iota 0 1 256)))
					(unless (equal? jobs (par-map (λ (x)
						(let loop ((n 1024))
							(if (= n 0) x
								(begin (store-free ((store-new c-store))) (loop (- n 1)))))) jobs))
						(error "lost a store job" jobs))))
			((equal? mode "nested")
				(debug-print (par-map (λ (x) (par-map (λ (y) (* x y k)) (iota 0 1 5))) (iota 0 1 12))))
			((equal? mode "empty")
				(debug-print (par-map f #n)))
			((equal? mode "error") # the lowest failing index wins
				(par-map (λ (x) (if (memq x '(31 5 9 17)) (error "job failed:" x 'sym "str") x)) xs))
			((equal? mode "vm-error")
				(par-map (λ (x) (if (> x 6) (car x) x)) xs))
			((equal? mode "try") # an error, a VM error and a result
				(debug-print (par-try (λ (x) (case (remainder x 4) ((0) (error "job failed:" x)) ((1) (car x)) ((2) #f) (else x))) (iota 0 1 8))))
			((equal? mode "big") # a worker image of more than 200000 objects
				(let ()
					(debug-print (par-map (λ (x) (if (eq? x -1) big x)) (iota 0 1 4)))))
			((equal? mode "digest") # of content: not of its sharing or age, but of each constant
				(lets ((closure (λ (x) (λ (y) (cons x y)))) (part (λ () (list (string-append "a" "b") 1 k 'sym)))
						(p (part)) (young (part)) (old (part)) (same? (λ (x y) (equal? (par-digest (closure x)) (par-digest (closure y))))))
					(debug-print
						(list
							(same? (cons p p) (cons (part) (part))) (same? (cons young old) (cons old young))
							(same? p (list "ab" 1 k 'syn)) (same? p (list "ab" 2 k 'sym)) (same? p (list "ab" 1 (+ k 1) 'sym))
							(same? '(#true) '(#false)) (same? (cons p p) p)))))
			((equal? mode "digest-store")
				(let ((st ((store-new c-store)))) (par-digest (λ (x) st))))
			((equal? mode "captured-store")
				(let ((st ((store-new c-store)))) (par-map (λ (x) ((store-stats c-store) st)) xs)))
			((equal? mode "effect")
				(par-map (λ (x) (write-file-string (sys-fs sys) "/dev/null" "x")) xs)))
		0))
