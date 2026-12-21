# a test whose operands are not values or variables: they are computed first, left to right

(define (f x c) (if (eq? x (if c 'a 'b)) 'yes 'no))
(define (g x c) (if (eq? x (and c 'a)) 'yes 'no))
(define (h x c) (if (eq? (if c 'a 'b) x) 'yes 'no))
(define (k x) (if (eq? x (lambda (y) y)) 'yes 'no))
(define (both c d) (if (eq? (if c 1 2) (if d 1 2)) 'same 'other))
(define (order) (if (eq? (begin (print 'left) 1) (begin (print 'right) 1)) 'ok 'bad))

(print (list (f 'a #t) (f 'a #f) (g 'a #t) (g 'a #f) (h 'b #f) (k 1)))
(print (list (both #t #t) (both #t #f) (both #f #f)))
(print (order))
