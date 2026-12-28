# Each line of stdin is 2 integers in decimal. It prints their sum, difference, product, quotient and remainder, and which of
# `=`, `<` and `>` holds; - for a quotient and a remainder by 0

(define (digit? c) (and (<= #\0 c) (<= c #\9)))
# (K N REST) for the integer that L begins with
(define (number l k)
	(if (= (car l) #\-) (number (cdr l) (lambda (n r) (k (- 0 n) r)))
		(let loop ((l l) (n 0)) (if (and (pair? l) (digit? (car l))) (loop (cdr l) (+ (* n 10) (- (car l) #\0))) (k n l)))))
(define (both a b)
	(let ((divided (lambda (f) (if (= b 0) "-" (f a b)))))
		(print (+ a b) " " (- a b) " " (* a b) " " (divided quotient) " " (divided remainder) " " (if (= a b) "=" "")
			(if (< a b) "<" "") (if (> a b) ">" ""))))
(define (lines l) (if (null? l) (pure '()) (number l (lambda (a r) (number (cdr r) (lambda (b r) (do (both a b) (lines (cdr r)))))))))

(define main (do (<- l read-all) (lines l)))
