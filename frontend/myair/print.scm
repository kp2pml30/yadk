# Blocks as YAIR text: 1 item in a line, the arms of a branch deeper than it
(define-library (frontend myair print)
	(import (owl toplevel) (only (frontend myair expand) block-name block-params block-items strip))
	(export print-blocks)
	(begin
		(define (tabs n) (list->string (map (λ (_) #\tab) (iota 0 1 n))))
		(define (item i depth)
			(define (arm items) (string-append "\n" (tabs (+ depth 1)) "(" (foldr (λ (i r) (string-append (item i (+ depth 2)) (if (equal? r ")") r (string-append "\n" (tabs (+ depth 2)) r)))) ")" items)))
			(if (eq? (car i) 'branch) (string-append "(branch " (str (cadr i)) (arm (caddr i)) (arm (cadddr i)) ")") (str i)))
		(define (print-block b)
			(string-append "\n(block " (str (block-name b)) " " (str (map (λ (p) (list (car p) (cdr p))) (block-params b)))
				(foldr (λ (i r) (string-append "\n\t" (item i 1) r)) ")\n" (map strip (block-items b)))))
		(define (print-blocks bs) (foldr (λ (b r) (string-append (print-block b) r)) "" bs))))
