# An entry of the result cache, with the sum of its bytes, and the form of the declarations in one.
# The libraries that make entries, (core job), (core model) and (core source) by (core cache), have
# the key of this one in theirs

(define-library (core entry)
	(import (owl toplevel) (ya cache) (only (ya hash) blake3) (only (ya fasl) fasl-encode fasl-decode-or))
	(export read-entry entry-file write-entry cached-step?)
	(begin
		(define (read-entry cache key)
			(let ((v (cache-lookup cache key #f)))
				(and (list? v) (= (length v) 3) (equal? key (car v))
					(list? (caddr v)) (all bytevector? (caddr v))
					(equal? (cadr v) (blake3 (caddr v))) (fasl-decode-or (caddr v) #f))))

		(define (summed key value)
			(let ((blob (fasl-encode value))) (list key (blake3 blob) blob)))

		# what write-entry writes, (PATH BYTEVECTOR ...)
		(define (entry-file cache key value) (cache-file cache key (summed key value)))

		(define (write-entry cache key value) (cache-store cache key (summed key value)))

		# a cached step (VIS DECL), as far as scope-add and add-frozen take it apart
		(define (cached-step? s)
			(define (size? xs n) (and (list? xs) (= (length xs) n)))
			(define (each? p xs) (and (list? xs) (all p xs)))
			(define (expr? x) (or (symbol? x) (and (pair? x) (symbol? (car x)) (each? expr? (cdr x)))))
			(define (binder? b) (and (size? b 4) (memq (car b) '(reg bound)) (symbol? (cadr b)) (symbol? (caddr b)) (each? symbol? (cadddr b))))
			(define (type? t) (and (size? t 2) (symbol? (car t)) (each? symbol? (cadr t))))
			(define (prec? p) (or (eq? p 'max) (and (integer? p) (<= 0 p) (< p 65535))))
			(define (byte? x) (and (integer? x) (<= 0 x) (< x 256)))
			(define (lit? x) (and (pair? x) (case (car x)
				((var) (and (size? x 2) (symbol? (cadr x))))
				((const) (and (size? x 3) (symbol? (cadr x)) (prec? (caddr x)))) (else #f))))
			(and (size? s 2) (let ((d (cadr s)))
				(and (list? d) (pair? d) (pair? (cdr d))
					(memq (car s) (case (car d) ((def) '(pub abstract local)) ((theorem) '(pub local)) (else '(pub))))
					(or (eq? (car d) 'delimiter) (symbol? (cadr d)))
					(case (car d)
						((sort) (and (size? d 3) (each? (λ (m) (memq m '(pure strict provable free))) (caddr d))))
						((term) (and (size? d 4) (each? binder? (caddr d)) (type? (cadddr d))))
						((def) (and (size? d 6) (each? binder? (caddr d)) (type? (cadddr d))
							(each? (λ (b) (and (size? b 2) (all symbol? b))) (list-ref d 4)) (or (not (list-ref d 5)) (expr? (list-ref d 5)))))
						((axiom theorem) (and (size? d 5) (each? binder? (caddr d))
							(each? (λ (h) (and (size? h 2) (symbol? (car h)) (expr? (cadr h)))) (cadddr d)) (expr? (list-ref d 4))))
						((delimiter) (and (size? d 3) (each? byte? (cadr d)) (or (not (caddr d)) (each? byte? (caddr d)))))
						((infixl infixr prefix) (and (size? d 4) (symbol? (caddr d)) (prec? (cadddr d))))
						((coercion) (and (size? d 4) (symbol? (caddr d)) (symbol? (cadddr d))))
						((notation) (and (size? d 5) (each? binder? (caddr d)) (type? (cadddr d))
							(pair? (list-ref d 4)) (each? lit? (list-ref d 4)) (eq? 'const (caar (list-ref d 4)))))
						(else #f))))))))
