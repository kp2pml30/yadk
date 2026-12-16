(define-library (core imports)
	(import (owl toplevel) (owl sexp) (only (owl parse) try-parse)
		(only (owl bytevector) bytevector->list) (only (owl unicode) utf8-decode scalar-value?))
	(export source-imports source-forms)
	(begin
		(define (import-base spec)
			(if (and (pair? spec) (memq (car spec) '(only except rename prefix)) (pair? (cdr spec)) (pair? (cadr spec)))
				(import-base (cadr spec)) spec))

		(define (f-only? spec)
			(cond
				((not (pair? spec)) #f)
				((eq? (car spec) 'prefix) (f-only? (cadr spec)))
				(else (and (eq? (car spec) 'only) (equal? (cddr spec) '(F))))))

		(define (word x)
			(let ((s (if (symbol? x) (symbol->string x) (number->string x 10))))
				(if (or (member s '("" "." "..")) (any (λ (c) (or (<= c 32) (eq? c #\/))) (string->list s)))
					(error "not a library path component" s) s)))

		(define (imports form)
			(cond
				((not (pair? form)) '())
				((eq? (car form) 'import) (map (λ (spec) (cons (map word (import-base spec)) (f-only? spec))) (cdr form)))
				((eq? (car form) 'define-library) (foldr append '() (map imports (cddr form))))
				((eq? (car form) 'begin) (foldr append '() (map imports (cdr form))))
				((eq? (car form) 'cond-expand) (foldr append '() (map (λ (clause) (imports (cons 'begin (cdr clause)))) (cdr form))))
				(else '())))

		# the forms of source, a string or UTF-8 bytes, or #false
		(define (source-forms source)
			# The reader takes UTF-8 bytes; do not build a string just to encode it again.
			(let ((forms (if (string? source) (read-ll source)
				(let ((bs (bytevector->list source)))
					(and (or (all (λ (b) (< b 128)) bs)
						(let ((points (utf8-decode bs))) (and points (all scalar-value? points))))
						(try-parse get-padded-sexps bs))))))
				(and forms (force-ll forms))))

		(define (source-imports source)
			(let ((forms (source-forms source)))
				(if forms (foldr append '() (map imports forms)) (error "cannot read library imports"))))))
