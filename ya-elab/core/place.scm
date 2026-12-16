# The lines of a proof form's items in the text of a proof file, for errors (core main): the forms
# themselves are data without positions

(define-library (core place)
	(import (owl toplevel) (only (owl sexp) sexp-parser))
	(export item-line)
	(begin
		# A place is (BYTES . LINE), BYTES the text from there on

		(define (advance p n)
			(let loop ((bs (car p)) (line (cdr p)) (n n))
				(if (or (= n 0) (null? bs)) (cons bs line) (loop (cdr bs) (if (eq? (car bs) #\newline) (+ line 1) line) (- n 1)))))

		(define (line-end p)
			(if (or (null? (car p)) (eq? (car (car p)) #\newline)) p (line-end (advance p 1))))

		(define (starts? p cs)
			(let loop ((bs (car p)) (cs cs)) (or (null? cs) (and (pair? bs) (eq? (car bs) (car cs)) (loop (cdr bs) (cdr cs))))))

		# past the block comment p is in, depth #| deep
		(define (comment-end p depth)
			(cond
				((or (= depth 0) (null? (car p))) p)
				((starts? p '(#\| #\#)) (comment-end (advance p 2) (- depth 1)))
				((starts? p '(#\# #\|)) (comment-end (advance p 2) (+ depth 1)))
				(else (comment-end (advance p 1) depth))))

		# the next datum or closing parenthesis from p on
		(define (skip p)
			(cond
				((null? (car p)) p)
				((memq (car (car p)) '(#\space #\tab #\newline #\return)) (skip (advance p 1)))
				((starts? p '(#\# #\|)) (skip (comment-end (advance p 2) 1)))
				((any (λ (c) (starts? p (list #\# c))) '(#\space #\newline)) (skip (line-end p)))
				(else p)))

		# the places of the parts of the list at p, or #false when it is none
		(define (parts p)
			(and (starts? p '(#\())
				(let loop ((p (skip (advance p 1))) (out '()))
					(cond
						((starts? p '(#\))) (reverse out))
						((null? (car p)) #f)
						(else
							(let ((n (sexp-parser '() (car p) 0 (λ (l r n v) (and l n)))))
								(and n (loop (skip (advance p n)) (cons p out)))))))))

		# the line of item k of the proof form that ends the form at line in text, or #false
		(define (item-line text line k)
			(lets ((start (let loop ((p (cons (string->bytes text) 1))) (if (or (= (cdr p) line) (null? (car p))) p (loop (advance (line-end p) 1)))))
					(form (parts (skip start)))
					(items (and (pair? form) (parts (last form #f)))))
				(and items (< (+ k 1) (length items)) (cdr (list-ref items (+ k 1))))))))
