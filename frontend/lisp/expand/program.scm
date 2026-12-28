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
			(scan (read-datums name octets) (at-start name (inside c))
				(lambda (xs c ds)
					(if (pair? xs) (wrong (at (car xs) c) "only definitions are at the top level"))
					(k (foldr (lambda (l r) (append (cdr l) r)) '() (layers ds c)) c))))

		(define (variables e)
			(case (car e)
				((var) (list (cadr e)))
				((quote) '())
				((lambda) (variables (caddr e)))
				((letrec) (append (joined (map (lambda (b) (variables (cadr b))) (cadr e))) (variables (caddr e))))
				((let) (joined (map variables (cdr (cdr e)))))
				(else (joined (map variables (cdr e))))))
		# the definitions DS that ROOTS need. A name of a top definition is that of nothing else around its uses
		(define (needed roots ds)
			(let ((meant (fold (lambda (t d) (put t (car d) (cadr d))) empty ds)))
				(let loop ((l roots) (seen empty))
					(cond
						((null? l) (filter (lambda (d) (get seen (car d) #f)) ds))
						((get seen (car l) #f) (loop (cdr l) seen))
						(else (let ((e (get meant (car l) #f))) (loop (if e (append (variables e) (cdr l)) (cdr l)) (put seen (car l) #t))))))))

		# FILES are `(NAME . OCTETS)`
		(define (expand-files files)
			(let loop ((l files) (c start) (before '()))
				(expand-file (car (car l)) (cdr (car l)) c
					(lambda (ds c)
						(cond
							((pair? (cdr l)) (loop (cdr l) c (append before ds)))
							((equal? (meaning 'main c) '(var main)) (append (needed (joined (map (lambda (d) (variables (cadr d))) ds)) before) ds))
							(else (complain (cons (car (car l)) 1) (if (assq 'main before) "main is defined before the last file" "no definition of main"))))))))))
