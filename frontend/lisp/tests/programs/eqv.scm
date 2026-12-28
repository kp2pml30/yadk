# Integers at the borders, each made twice at run time and compared with constants: is it `eq?`, `eqv?`, `eqv?` to 1 more, does `memv` find it
# among others, and `assv`; then other values compared with themselves

(define (power k) (if (= k 0) 1 (* 2 (power (- k 1)))))
(define (made sign k d) (+ (* sign (power k)) d))
(define (named x)
	(case x
		((0) "0") ((-1) "-1") ((536870911) "2^29-1") ((536870912) "2^29") ((-536870912) "-2^29") ((-536870913) "-2^29-1")
		((1073741824 a) "2^30") ((18446744073709551615) "2^64-1") ((18446744073709551616) "2^64") ((-18446744073709551616) => (lambda (y) (if (eqv? x y) "-2^64" "?")))
		(else "none")))
(define (truths . bs) (foldr (lambda (b s) (str (if b " yes" " no") s)) "" bs))
(define (row sign k d)
	(let* ((x (made sign k d)) (y (made sign k d)) (l (memv x (list 'a "a" (+ y 1) y 5))))
		(print (named x) (truths (eq? x y) (eqv? x y) (eqv? x (+ y 1)) (and (pair? l) (equal? (cdr l) '(5))) (equal? (assv x (list (cons (- y 1) 1) (cons y 2))) (cons y 2))))))
(define (with-itself x) (truths (eq? x x) (eqv? x x)))

(define main
	(do
		(row 1 0 -1) (row 1 0 -2) (row 1 29 -1) (row 1 29 0) (row -1 29 0) (row -1 29 -1) (row 1 30 0) (row 1 64 -1) (row 1 64 0) (row -1 64 0) (row 1 64 1) (row -1 65 0)
		(print (named 'a) " " (named "a") " " (named '()))
		(print (with-itself 'a) (with-itself '()) (with-itself #f) (with-itself "a") (with-itself '(1)) (with-itself car) (truths (eqv? (power 64) 'a) (eqv? 'a (power 64)) (eqv? #f '())))
		(print (truths (pair? (memv 7 '(1 2))) (pair? (assv (power 64) '((1 . 2))))))))
