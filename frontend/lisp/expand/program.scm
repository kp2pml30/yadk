# Files to 1 program. Each file is a scope inside of those before it, so it sees their definitions and may hide them; the last one has
# `main`, and of the others only what it needs is left
(define-library (frontend lisp expand program)
	(import (owl toplevel) (only (frontend lisp expand read) complain read-datums) (frontend lisp expand scope) (frontend lisp expand forms))
	(export expand-files)
	(begin
		(define (joined ls) (foldr append '() ls))
		(define (at-start name c) (cons (cons name 1) (cdr c)))
		# the definitions `(OUT E)` of the file, and the context behind it
		(define (expand-file name octets c k)
			(scan (read-datums name octets) (at-start name (inside '() c))
				(lambda (xs c ds)
					(if (pair? xs) (wrong (at (car xs) c) "only definitions are at the top level"))
					(k (foldr (lambda (l r) (append (cdr l) r)) '() (layers ds c)) c))))

		(define (variables e)
			(case (car e)
				((var) (list (cadr e)))
				((quote) '())
				((lambda) (variables (caddr e)))
				((letrec) (append (joined (map (lambda (b) (variables (cadr b))) (cadr e))) (variables (caddr e))))
				(else (joined (map variables (cdr e))))))
		# the names that ROOTS need of the definitions DS. A name of a top definition is that of nothing else around its uses
		(define (needed roots ds)
			(let loop ((l roots) (seen '()))
				(if (null? l) seen
					(let ((d (assq (car l) ds))) (if (and d (not (memq (car l) seen))) (loop (append (variables (cadr d)) (cdr l)) (cons (car l) seen)) (loop (cdr l) seen))))))

		# FILES are `(NAME . OCTETS)`
		(define (expand-files files)
			(let loop ((l files) (c (context '("" . 1) 0 (list start))) (before '()))
				(expand-file (car (car l)) (cdr (car l)) c
					(lambda (ds c)
						(if (pair? (cdr l)) (loop (cdr l) c (append before ds))
							(let ((used (needed (joined (map (lambda (d) (variables (cadr d))) ds)) before)))
								(if (not (equal? (meaning 'main c) '(var main)))
									(complain (cons (car (car l)) 1) (if (assq 'main before) "main is defined before the last file" "no definition of main")))
								(append (filter (lambda (d) (memq (car d) used)) before) ds)))))))))
