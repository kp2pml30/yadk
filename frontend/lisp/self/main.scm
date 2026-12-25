# The text of the compiler: the functions of its passes (print.scm), nat.core, the blocks of runtime.yair as a string, and main.core
# Usage: main.scm TARGET OUT, where TARGET is what the compiler makes, `amd64` or `wasm`
(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (frontend lisp self print) (only (frontend lisp push text) lisp-text)
	(only (frontend lisp lower lower) lisp-lower) (only (backend collector lower) sx-collector-lower) (frontend lisp self target)
	(only (frontend lisp tests runtime) runtime))

# the definition of `image` for main.core
(define (image target)
	(list 'image
		(list 'lambda '(bs)
			(list 'after (list 'cg-program (list 'quote ((datum-of sx-collector-lower) (target-room target))) 'bs) (cadr (target-backend target))))))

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

(define (definition d) (str "(define " (car d) " " (spelled (cadr d)) ")\n"))

# as `decoded` in main.core reads it
(define (coded d l)
	(cond ((pair? d) (cons 46 (coded (car d) (coded (cdr d) l)))) ((null? d) (cons 44 l)) (else (append (string->list (str d)) (cons 32 l)))))

(define (main sys)
	(lets ((fs (sys-fs sys)) (args (cdr (command-line sys))) (file (λ (name) (read-file-string fs (string-append "frontend/lisp/self/" name))))
			(target (string->symbol (car args))) (b (target-backend target))
			(ds (definitions (list lisp-text lisp-lower sx-collector-lower (car b)) (list 'lps-text 'lz-lower 'cg-program (cadr b))))
			(blocks ((datum-of sx-collector-lower) (target-runtime target (runtime fs))))
			(text (foldr string-append ""
					(append (map definition ds)
						# what is behind the constant sees what is before it, and not the other way
						(list (file "nat.core") "(define runtime-text (#quote \"" (list->string (coded blocks '())) "\"))\n" (definition (image target))
							(file "main.core"))))))
		(if (write-file fs (cadr args) (string->bytes text)) 0 (error "self: cannot write" (cadr args)))))
