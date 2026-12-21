# Helpers of the export: names, lists, MM0 S-expressions and refine terms over a context, a left-nested
# conjunction of N facts
(define-library (bootstrap sx export util)
	(import (owl toplevel) (only (bootstrap sx lang sx) sx-mangle))
	(export sym append-map zip-all mapn iota1 prefix? duplicate index-of mm fail reg implies conj disj rconj
		acc curry apply-hyps conj-at inject)
	(begin
		(define (sym . parts)
			(string->symbol
				(string-concatenate
					(map (λ (p) (cond ((string? p) p) ((symbol? p) (symbol->string p)) (else (number->string p 10)))) parts))))

		(define (append-map f l) (foldr (λ (x acc) (append (f x) acc)) '() l))
		# map over lists of 1 length
		(define (zip-all ls) (if (null? (car ls)) '() (cons (map car ls) (zip-all (map cdr ls)))))
		(define (mapn f . ls) (map (λ (xs) (apply f xs)) (zip-all ls)))
		(define (iota1 n) (iota 1 1 (+ n 1)))
		(define (prefix? p s) (let ((a (string->list p)) (b (string->list s))) (and (<= (length a) (length b)) (equal? a (take b (length a))))))
		(define (duplicate xs) (cond ((null? xs) #f) ((memq (car xs) (cdr xs)) (car xs)) (else (duplicate (cdr xs)))))
		(define (index-of x l) (let loop ((l l) (i 1)) (cond ((null? l) #f) ((equal? (car l) x) i) (else (loop (cdr l) (+ i 1))))))
		(define (mm s) (sx-mangle s))
		# calls the continuation NO with the message
		(define (fail no . parts) (no (string-concatenate (cons "sx-export: " (map (λ (p) (if (string? p) p (str p))) parts)))))

		(define (reg x sort) (list 'reg x sort '()))
		(define (implies hyps concl) (foldr (λ (h c) (list 'wi h c)) concl hyps))
		(define (conj fs) (if (null? fs) #t (fold (λ (a b) (list 'wa a b)) (car fs) (cdr fs))))
		(define (disj fs) (fold (λ (a b) (list 'or a b)) (car fs) (cdr fs)))
		# right-nested
		(define (rconj fs) (foldr (λ (a b) (list 'wa a b)) (last fs #f) (take fs (- (length fs) 1))))

		# fact I of N
		(define (acc n i) (if (= n 1) 'Lid (if (= i n) 'anr (list 'anwl (acc (- n 1) i)))))
		(define (curry n pf) (if (<= n 1) pf (list 'exp (curry (- n 1) pf))))
		# G -> F from G -> h1, .., G -> hk and the lemma h1 -> .. -> hk -> F
		(define (apply-hyps lemma pfs) (fold (λ (acc pf) (list 'Lmpd pf acc)) (list 'La1i lemma) pfs))
		# the Jth of a right-nested conjunction of N, from G -> conjunction
		(define (conj-at j n pf)
			(let loop ((k 1) (pf pf))
				(cond ((= k n) pf) ((= k j) (list 'Lsyl 'anl pf)) (else (loop (+ k 1) (list 'Lsyl 'anr pf))))))
		# disjunct D of N, left-nested, from a proof of it
		(define (inject d n pf) (cond ((= n 1) pf) ((= d n) (list 'Lsyl 'orr pf)) (else (list 'Lsyl 'orl (inject d (- n 1) pf)))))))
