# The text of the compiler: the functions of its passes (print.scm), nat.core, the blocks of runtime.yair as a string, and main.core
# Usage: main.scm OUT
(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (frontend lisp self print) (only (frontend lisp push text) lisp-text)
	(only (frontend lisp lower lower) lisp-lower) (only (backend object lower) sx-object-lower) (only (backend amd64-baseline image) sx-bl-image)
	(only (frontend lisp tests runtime) runtime))

(define (datum d)
	(cond
		((eq? d #t) "#t") ((eq? d #f) "#f") ((null? d) "()")
		((pair? d) (str "(" (datum (car d)) (let loop ((d (cdr d))) (cond ((null? d) ")") ((pair? d) (str " " (datum (car d)) (loop (cdr d)))) (else (str " . " (datum d) ")"))))))
		(else (str d))))
(define (spelled e)
	(define (rest es) (foldr (λ (e l) (str " " (spelled e) l)) "" es))
	(cond
		((null? e) "()")
		((not (pair? e)) (str e))
		((eq? (car e) 'quote) (str "(#quote " (datum (cadr e)) ")"))
		((memq (car e) '(lambda if)) (str "(#" (car e) (rest (cdr e)) ")"))
		(else (str "(" (spelled (car e)) (rest (cdr e)) ")"))))

# as `decoded` in main.core reads it
(define (coded d l)
	(cond ((pair? d) (cons 46 (coded (car d) (coded (cdr d) l)))) ((null? d) (cons 44 l)) (else (append (string->list (str d)) (cons 32 l)))))

(define (main sys)
	(let* ((fs (sys-fs sys)) (file (λ (name) (read-file-string fs (string-append "frontend/lisp/self/" name))))
			(ds (definitions (list lisp-text lisp-lower sx-object-lower sx-bl-image) '(lps-text lz-lower ol-program bl-image)))
			(text (foldr string-append ""
					(append (map (λ (d) (str "(define " (car d) " " (spelled (cadr d)) ")\n")) ds)
						(list (file "nat.core") "(define runtime-text (#quote \"" (list->string (coded ((datum-of sx-object-lower) (runtime fs)) '())) "\"))\n" (file "main.core"))))))
		(if (write-file fs (cadr (command-line sys)) (string->bytes text)) 0 (error "self: cannot write" 0))))
