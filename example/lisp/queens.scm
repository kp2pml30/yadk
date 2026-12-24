# The ways to put 6 queens on a board of 6 by 6 where none attacks another

(define size 6)
(define (distance a b) (if (< a b) (- b a) (- a b)))
# whether a queen in COLUMN of the next row is safe from QUEENS, the columns of the rows before, the last one first
(define (safe? column queens)
	(let loop ((l queens) (rows 1))
		(or (null? l) (and (not (= (car l) column)) (not (= (distance (car l) column) rows)) (loop (cdr l) (+ rows 1))))))
(define (columns n) (if (= n 0) '() (append (columns (- n 1)) (list n))))
(define (solutions row)
	(if (= row 0) '(())
		(apply-append
			(cons '()
				(map (lambda (queens) (map (lambda (c) (cons c queens)) (filter (lambda (c) (safe? c queens)) (columns size))))
					(solutions (- row 1)))))))

(define (show queens)
	(do
		(for-each (lambda (q) (print (bytes->string (map (lambda (c) (if (= c q) #\Q #\.)) (columns size))))) (reverse queens))
		(print)))

(define main
	(let ((all (solutions size)))
		(do
			(for-each show all)
			(print (length all) " solutions"))))
