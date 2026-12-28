# Core definitions as a text that the reader of today's compiler takes: ASCII, no escapes. A datum that has to have others is made by
# calls of primitives
(define-library (frontend lisp expand print)
	(import (owl toplevel) (only (frontend lisp expand read) complain inner? word-datum))
	(export print-program)
	(begin
		# -- Pieces: `(WIDTH . X)`, X a text or a list of pieces between parentheses. They are written before a list of texts
		(define (word s) (cons (string-length s) s))
		(define (group l) (cons (fold (lambda (n p) (+ n (+ 1 (car p)))) 1 l) l))
		(define (together strings) (bytes->string (foldr (lambda (s l) (append (string->bytes s) l)) '() strings)))
		(define (flat p out)
			(if (string? (cdr p)) (cons (cdr p) out)
				(cons "("
					(let loop ((l (cdr p)))
						(cond ((null? l) (cons ")" out)) ((null? (cdr l)) (flat (car l) (loop '()))) (else (flat (car l) (cons " " (loop (cdr l))))))))))
		(define (newline indent) (if (= indent 0) "\n" (str (newline (- indent 1)) "\t")))
		# the first of a list stays on its line, with those behind it that fit
		(define (layout p indent out)
			(if (or (string? (cdr p)) (<= (car p) 100)) (flat p out)
				(cons "("
					(layout (cadr p) (+ indent 1)
						(let loop ((l (cdr (cdr p))) (room (- 40 (car (cadr p)))))
							(cond
								((null? l) (cons ")" out))
								((<= (car (car l)) room) (cons " " (flat (car l) (loop (cdr l) (- room (car (car l)))))))
								(else (cons (newline (+ indent 1)) (layout (car l) (+ indent 1) (loop (cdr l) 0))))))))))

		# -- Datums
		(define (ascii-word? l) (and (all inner? l) (all (lambda (c) (< c 128)) l) (not (equal? l '(46)))))
		(define (symbol s)
			(let ((l (string->bytes (symbol->string s))))
				(word
					(if (or (and (pair? l) (ascii-word? l) (symbol? (word-datum l))) (member (symbol->string s) '("#quote" "#lambda" "#if" "#letrec" "#seq" "#let"))) (symbol->string s)
						(str "|" (list->string (foldr (lambda (c l) (if (or (= c 124) (= c 92)) (cons 92 (cons c l)) (cons c l))) '() (string->list (symbol->string s)))) "|")))))
		(define (plain-text? s) (all (lambda (c) (and (< c 128) (not (= c 34)) (not (= c 92)))) (string->bytes s)))
		(define (plain? d) (cond ((pair? d) (and (plain? (car d)) (plain? (cdr d)))) ((string? d) (plain-text? d)) (else #t)))
		(define (octets d) (together (cons "#u8" (flat (group (map (lambda (b) (word (str b))) (bytevector->list d))) '()))))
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
		(define (expression e called?)
			(define (expressions es) (map (lambda (e) (expression e called?)) es))
			(case (car e)
				((var) (symbol (cadr e)))
				((quote) (if (and called? (= (length e) 3)) (complain (caddr e) "not a datum that the compiler takes: #let") (constant (cadr e))))
				((lambda) (group (list (word "#lambda") (parameters (cadr e)) (expression (caddr e) called?))))
				((letrec)
					(group
						(list (word "#letrec") (group (map (lambda (b) (group (list (symbol (car b)) (expression (cadr b) called?)))) (cadr e))) (expression (caddr e) called?))))
				((if) (group (cons (word "#if") (expressions (cdr e)))))
				((seq) (group (cons (word "#seq") (expressions (cdr e)))))
				((let)
					(if called? (expression (cons 'call (cons (list 'lambda (cadr e) (caddr e)) (cdr (cdr (cdr e))))) called?)
						(let loop ((outs (cadr e)) (es (cdr (cdr (cdr e)))))
							(if (null? outs) (expression (caddr e) called?)
								(group (list (word "#let") (symbol (car outs)) (expression (car es) called?) (loop (cdr outs) (cdr es))))))))
				(else (group (expressions (cdr e))))))
		# the text of the definitions `(OUT E)`, where a `let` is a called lambda if CALLED?, else a `#let` for each name. With CALLED? it is for the pass in
		# SX, which doesn't know the word `#let`, so a datum with it is refused
		(define (print-program ds called?)
			(together (foldr (lambda (d out) (layout (group (list (word "define") (symbol (car d)) (expression (cadr d) called?))) 0 (cons "\n" out))) '() ds)))))
