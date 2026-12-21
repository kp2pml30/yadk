# Strings taken apart, and messages made

(define-library (core text)
	(import (owl toplevel))
	(export string-prefix? string-suffix? split-char join msg msg*)
	(begin
		(define (msg* parts)
			(fold (λ (acc x) (string-append acc (if (string? x) x (list->string (render x '()))))) "" parts))

		(define (msg . parts) (msg* parts))

		(define (string-prefix? p s) (and (>= (string-length s) (string-length p)) (equal? (substring s 0 (string-length p)) p)))

		(define (string-suffix? p s)
			(let ((n (string-length s)) (m (string-length p)))
				(and (>= n m) (equal? (substring s (- n m) n) p))))

		(define (split-char s c)
			(let loop ((cs (string->list s)) (cur '()) (out '()))
				(cond
					((null? cs) (reverse (cons (list->string (reverse cur)) out)))
					((eq? (car cs) c) (loop (cdr cs) '() (cons (list->string (reverse cur)) out)))
					(else (loop (cdr cs) (cons (car cs) cur) out)))))

		(define (join sep xs)
			(if (null? xs) "" (fold (λ (acc x) (string-append acc sep x)) (car xs) (cdr xs))))))
