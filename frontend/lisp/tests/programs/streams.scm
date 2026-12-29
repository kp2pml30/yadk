# Numbered lines of stdin to stdout, more than the buffer has to stderr, and a status
(define (fill n) (list->bytevector (let loop ((i 0) (l '())) (if (= i n) l (loop (+ i 1) (cons (+ 65 (remainder i 26)) l))))))
(define main
	(do
		(<- in read-all)
		(print "octets: " (length in))
		(print-error "first " 1 ", then " 70000)
		(expect "write" (put-all 2 (fill 70000)))
		(print-error "")
		(exit (if (null? in) 3 0))))
