# The data of an input file of `ya-prove sx`: numerals, names and lists of them, in linear time, where read-ll takes
# quadratic time on nested lists
(define-library (cmd driver data)
	(import (owl toplevel))
	(export read-data)
	(begin
		(define (white? c) (memv c '(9 10 13 32)))
		(define (digit? c) (<= 48 c 57))
		(define (name-char? c) (or (digit? c) (<= 65 c 90) (<= 97 c 122) (memv c '(33 42 43 45 46 47 60 61 62 63 95))))

		(define (atom cs)
			(let ((s (list->string cs))) (if (all digit? cs) (string->number s 10) (string->symbol s))))

		# the data in string s, or #false when it is not such data
		(define (read-data s)
			# out: the data of the innermost open list, the last first; stack: those of the lists around it
			(let loop ((cs (string->list s)) (out '()) (stack '()))
				(cond
					((null? cs) (and (null? stack) (reverse out)))
					((white? (car cs)) (loop (cdr cs) out stack))
					((eq? (car cs) #\() (loop (cdr cs) '() (cons out stack)))
					((eq? (car cs) #\)) (and (pair? stack) (loop (cdr cs) (cons (reverse out) (car stack)) (cdr stack))))
					((name-char? (car cs))
						(let word ((cs cs) (w '()))
							(if (and (pair? cs) (name-char? (car cs)))
								(word (cdr cs) (cons (car cs) w))
								(loop cs (cons (atom (reverse w)) out) stack))))
					(else #false))))))
