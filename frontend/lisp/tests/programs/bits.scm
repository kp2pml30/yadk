# Each line of stdin is an op and 2 integers in decimal. It prints the result; `~` has no use of the second one

(define (digit? c) (and (<= #\0 c) (<= c #\9)))
# (K N REST) for the integer that L begins with. All sums are of negative numbers, whose range is the wider one
(define (number l k)
	(let ((minus? (= (car l) #\-)))
		(let loop ((l (if minus? (cdr l) l)) (n 0))
			(if (and (pair? l) (digit? (car l))) (loop (cdr l) (- (* n 10) (- (car l) #\0))) (k (if minus? n (- 0 n)) l)))))
(define (result op a b)
	(case op
		((#\<) (<< a b)) ((#\>) (>> a b)) ((#\&) (band a b)) ((#\|) (bior a b)) ((#\^) (bxor a b)) ((#\~) (bnot a)) ((#\p) (expt a b))
		(else (error "no such op"))))
(define (lines l)
	(if (null? l) (pure '())
		(number (cddr l) (lambda (a r) (number (cdr r) (lambda (b r) (do (print (result (car l) a b)) (lines (cdr r)))))))))

(define main (do (<- l read-all) (lines l)))
