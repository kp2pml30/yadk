# Lists, truth and order

(define (not x) (if x #f #t))
(define (list . xs) xs)
(define (caar l) (car (car l)))
(define (cadr l) (car (cdr l)))
(define (cdar l) (cdr (car l)))
(define (cddr l) (cdr (cdr l)))
(define (caddr l) (car (cdr (cdr l))))
(define (cdddr l) (cdr (cdr (cdr l))))
(define (cadddr l) (car (cdr (cdr (cdr l)))))

(define (> a b) (< b a))
(define (<= a b) (not (< b a)))
(define (>= a b) (not (< a b)))
(define (max a b) (if (< a b) b a))
(define (min a b) (if (< b a) b a))

(define (list? l) (or (null? l) (and (pair? l) (list? (cdr l)))))
# (F ACCUMULATOR ELEMENT), from the first; (F ELEMENT ACCUMULATOR), from the last
(define (fold f a l) (if (null? l) a (fold f (f a (car l)) (cdr l))))
(define (foldr f a l) (if (null? l) a (f (car l) (foldr f a (cdr l)))))
(define (length l) (fold (lambda (n x) (+ n 1)) 0 l))
(define (reverse l) (fold (lambda (r x) (cons x r)) '() l))
(define (map f l) (if (null? l) '() (let ((x (f (car l)))) (cons x (map f (cdr l))))))
(define (filter ok? l) (foldr (lambda (x r) (if (ok? x) (cons x r) r)) '() l))
(define (append . ls)
	(cond ((null? ls) '()) ((null? (cdr ls)) (car ls)) (else (foldr cons (apply-append (cdr ls)) (car ls)))))
(define (apply-append ls) (if (null? (cdr ls)) (car ls) (foldr cons (apply-append (cdr ls)) (car ls))))
(define (any ok? l) (and (pair? l) (or (ok? (car l)) (any ok? (cdr l)))))
(define (all ok? l) (or (null? l) (and (ok? (car l)) (all ok? (cdr l)))))
(define (list-ref l n) (if (= n 0) (car l) (list-ref (cdr l) (- n 1))))

# each bit the other way round
(define (bnot n) (- -1 n))
# N to the power K, from 0 on, by squaring: a square that is not needed is not made, as it may be too big
(define (expt n k)
	(if (< k 0) (error "expt: negative exponent")
		(let loop ((n n) (k k) (r 1))
			(let ((r (if (= (band k 1) 0) r (* r n)))) (if (< k 2) r (loop (* n n) (>> k 1) r))))))

# integers of any size by their numbers, all else as `eq?`
(define (eqv? a b) (or (eq? a b) (and (integer? a) (integer? b) (= a b))))
# by structure; closures have none
(define (equal? a b)
	(cond
		((integer? a) (and (integer? b) (= a b)))
		((pair? a) (and (pair? b) (equal? (car a) (car b)) (equal? (cdr a) (cdr b))))
		((typed? a) (and (typed? b) (eq? (type-name a) (type-name b)) (equal? (inner a) (inner b))))
		((bytevector? a)
			(and (bytevector? b) (= (bytevector-length a) (bytevector-length b))
				(let loop ((i (bytevector-length a))) (or (= i 0) (and (= (bytevector-u8-ref a (- i 1)) (bytevector-u8-ref b (- i 1))) (loop (- i 1)))))))
		((and (procedure? a) (procedure? b)) (error "equal? of 2 closures"))
		(else (eq? a b))))
# what L has from the first X on; the first pair of L with the key X
(define (memq x l) (cond ((null? l) #f) ((eq? x (car l)) l) (else (memq x (cdr l)))))
(define (memv x l) (cond ((null? l) #f) ((eqv? x (car l)) l) (else (memv x (cdr l)))))
(define (member x l) (cond ((null? l) #f) ((equal? x (car l)) l) (else (member x (cdr l)))))
(define (assq x l) (cond ((null? l) #f) ((eq? x (caar l)) (car l)) (else (assq x (cdr l)))))
(define (assv x l) (cond ((null? l) #f) ((eqv? x (caar l)) (car l)) (else (assv x (cdr l)))))
(define (assoc x l) (cond ((null? l) #f) ((equal? x (caar l)) (car l)) (else (assoc x (cdr l)))))
