# Core definitions as a text that the reader of today's compiler takes: ASCII, no escapes. A datum that has to have others is made by
# calls of primitives
(define-library (frontend lisp expand print)
	(import (owl toplevel) (only (frontend lisp expand read) inner? word-datum))
	(export print-program)
	(begin
		# -- Pieces: `(WIDTH . X)`, X a text or a list of pieces between parentheses
		(define (word s) (cons (string-length s) s))
		(define (group l) (cons (fold (lambda (n p) (+ n (+ 1 (car p)))) 1 l) l))
		(define (joined strings) (foldr (lambda (s l) (if (equal? l "") s (str s " " l))) "" strings))
		(define (flat p) (if (string? (cdr p)) (cdr p) (str "(" (joined (map flat (cdr p))) ")")))
		(define (newline indent) (if (= indent 0) "\n" (str (newline (- indent 1)) "\t")))
		# the first of a list stays on its line, with those behind it that fit
		(define (layout p indent)
			(if (or (string? (cdr p)) (<= (car p) 100)) (flat p)
				(let loop ((l (cdr (cdr p))) (room (- 40 (car (cadr p)))) (out (str "(" (layout (cadr p) (+ indent 1)))))
					(cond
						((null? l) (str out ")"))
						((<= (car (car l)) room) (loop (cdr l) (- room (car (car l))) (str out " " (flat (car l)))))
						(else (loop (cdr l) 0 (str out (newline (+ indent 1)) (layout (car l) (+ indent 1)))))))))

		# -- Datums
		(define (ascii-word? l) (and (all inner? l) (all (lambda (c) (< c 128)) l)))
		(define (symbol s)
			(let ((l (string->bytes (symbol->string s))))
				(word
					(if (or (and (pair? l) (ascii-word? l) (symbol? (word-datum l))) (member (symbol->string s) '("#quote" "#lambda" "#if" "#letrec" "#seq"))) (symbol->string s)
						(str "|" (list->string (foldr (lambda (c l) (if (or (= c 124) (= c 92)) (cons 92 (cons c l)) (cons c l))) '() (string->list (symbol->string s)))) "|")))))
		(define (plain-text? s) (all (lambda (c) (and (< c 128) (not (= c 34)) (not (= c 92)))) (string->bytes s)))
		(define (plain? d) (cond ((pair? d) (and (plain? (car d)) (plain? (cdr d)))) ((string? d) (plain-text? d)) (else #t)))
		(define (octets d) (str "#u8(" (joined (map str (bytevector->list d))) ")"))
		(define (datum d)
			(cond
				((eq? d #t) (word "#t")) ((eq? d #f) (word "#f")) ((null? d) (word "()"))
				((symbol? d) (symbol d))
				((string? d) (word (str "\"" d "\"")))
				((bytevector? d) (word (octets d)))
				((pair? d)
					(group (let loop ((d d)) (cond ((pair? d) (cons (datum (car d)) (loop (cdr d)))) ((null? d) '()) (else (list (word ".") (datum d)))))))
				(else (word (str d)))))
		(define (quoted p) (group (list (word "#quote") p)))
		(define (constant d)
			(cond
				((plain? d) (quoted (datum d)))
				((pair? d) (group (list (word "cons") (constant (car d)) (constant (cdr d)))))
				(else (group (list (word "typed") (quoted (word "utf8")) (quoted (word (octets (list->bytevector (string->bytes d))))))))))

		# -- Expressions
		(define (parameters ps)
			(if (symbol? ps) (symbol ps)
				(group (let loop ((ps ps)) (cond ((pair? ps) (cons (symbol (car ps)) (loop (cdr ps)))) ((null? ps) '()) (else (list (word ".") (symbol ps))))))))
		(define (expression e)
			(case (car e)
				((var) (symbol (cadr e)))
				((quote) (constant (cadr e)))
				((lambda) (group (list (word "#lambda") (parameters (cadr e)) (expression (caddr e)))))
				((letrec)
					(group
						(list (word "#letrec") (group (map (lambda (b) (group (list (symbol (car b)) (expression (cadr b))))) (cadr e))) (expression (caddr e)))))
				((if) (group (cons (word "#if") (map expression (cdr e)))))
				((seq) (group (cons (word "#seq") (map expression (cdr e)))))
				(else (group (map expression (cdr e))))))
		# the text of the definitions `(OUT E)`
		(define (print-program ds)
			(foldr (lambda (d text) (str (layout (group (list (word "define") (symbol (car d)) (expression (cadr d)))) 0) "\n" text)) "" ds))))
