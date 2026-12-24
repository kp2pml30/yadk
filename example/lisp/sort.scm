# The lines of stdin in the order of their octets

# the lines of the octets L; what is behind the last line end is a line too, if it is not empty
(define (lines l)
	(let loop ((l l) (line '()) (ls '()))
		(cond
			((null? l) (reverse (if (null? line) ls (cons (reverse line) ls))))
			((= (car l) #\newline) (loop (cdr l) '() (cons (reverse line) ls)))
			(else (loop (cdr l) (cons (car l) line) ls)))))

(define (before? a b)
	(cond ((null? b) #f) ((null? a) #t) ((= (car a) (car b)) (before? (cdr a) (cdr b))) (else (< (car a) (car b)))))
(define (merge a b)
	(let loop ((a a) (b b) (out '()))
		(cond
			((null? a) (append (reverse out) b))
			((null? b) (append (reverse out) a))
			((before? (car b) (car a)) (loop a (cdr b) (cons (car b) out)))
			(else (loop (cdr a) b (cons (car a) out))))))
# neighbours are merged, until 1 list is left
(define (pairs ls) (if (or (null? ls) (null? (cdr ls))) ls (cons (merge (car ls) (cadr ls)) (pairs (cddr ls)))))
(define (sort l)
	(let loop ((ls (map list l))) (cond ((null? ls) '()) ((null? (cdr ls)) (car ls)) (else (loop (pairs ls))))))

(define main
	(do
		(<- input read-all)
		(for-each (lambda (line) (print (bytes->string line))) (sort (lines input)))))
