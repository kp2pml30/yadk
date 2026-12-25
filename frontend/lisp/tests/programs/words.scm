# Counts the lines, words and octets of stdin

(define-record-type counts (make-counts lines words octets) counts? (lines lines-of) (words words-of) (octets octets-of))
(define-syntax while-list
	(syntax-rules ()
		((_ ((x l) (a start)) step) (let loop ((l l) (a start)) (if (null? l) a (let ((x (car l))) (loop (cdr l) step)))))))

(define (space? c) (or (= c #\space) (and (<= #\tab c) (<= c #\return))))
# the counts, and whether a word goes on
(define (count l)
	(car
		(while-list ((c l) (a (cons (make-counts 0 0 0) #f)))
			(let ((n (car a)) (in (not (space? c))))
				(cons
					(make-counts
						(cond ((= c #\newline) (+ (lines-of n) 1)) (else (lines-of n)))
						(if (and in (not (cdr a))) (+ (words-of n) 1) (words-of n))
						(+ (octets-of n) 1))
					in)))))

(define main
	(do
		(display "counting\n")
		(<- l read-all)
		(let ((n (count l)))
			(do
				(print "lines " (lines-of n) ", words " (words-of n) ", octets " (octets-of n))
				(if (= (octets-of n) 0) (fail "nothing to count") (pure n))))))
