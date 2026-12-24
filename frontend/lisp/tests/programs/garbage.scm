# Makes about 18 GiB of objects with little of it in use: 1.6 MiB in each round, of which a list is kept for some rounds, beside values
# of all kinds that are kept from the start to the end

(define rounds 12000)
(define size 1000)
(define-record-type kept (make-kept name octets numbers add) kept? (name name-of) (octets octets-of) (numbers numbers-of) (add adder-of))

(define (range n) (let loop ((i n) (l '())) (if (= i 0) l (loop (- i 1) (cons i l)))))
(define (sum l) (fold + 0 l))
(define (first n l) (if (or (= n 0) (null? l)) '() (cons (car l) (first (- n 1) (cdr l)))))
# the kept values; they are made twice, and compared at the end
(define (make k) (make-kept (str "round " k) (list->bytevector (map (lambda (i) (if (< i 200) i 7)) (range size))) (range 20000) (lambda (x) (+ x k))))
(define (same? a b)
	(and (equal? (name-of a) (name-of b)) (equal? (octets-of a) (octets-of b)) (equal? (numbers-of a) (numbers-of b))
		(= ((adder-of a) 5) ((adder-of b) 5))))

# #t, or the round whose list is not what it was
(define (run)
	(let loop ((r 0) (last '()))
		(cond
			((= r rounds) #t)
			((not (all (lambda (l) (= (car l) 2)) last)) r)
			(else
				(let ((l (map (lambda (x) (+ x 1)) (range size))))
					(if (= (sum l) 501500) (loop (+ r 1) (first 40 (cons l last))) r))))))

(define main
	(let* ((a (make 12)) (r (run)))
		(cond
			((not (eq? r #t)) (fail (str "round " r ": a list is not what it was")))
			((same? a (make 12)) (print "all is what it was"))
			(else (fail "what was kept is not what it was")))))
