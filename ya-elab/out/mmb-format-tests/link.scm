(import (out mmb) (out link) (only (ya fasl) fasl-encode fasl-decode))

(define (name c i) (string->symbol (string-append c (number->string i 10))))

(define (stop m . at) (error "unexpected failure:" m))

# what the declarations here cite: s a sort, t and p terms without arguments, a an axiom (p)
(define (lookup kind x)
	(case kind
		((sort) #t)
		((term) (and (memq x '(t p)) '(0 #f)))
		(else (and (eq? x 'a) (mmb-info lookup stop '(axiom a () () (p)))))))

# an object as the cache gives it back
(define (compile d pf)
	(lets ((o _ (mmb-compile lookup stop d 'pub pf))) (fasl-decode (fasl-encode o))))

(define sort-s (compile '(sort s (provable)) #f))
(define term-p (compile '(term p () (s ())) #f))
(define term-t (compile '(term t () (s ())) #f))
(define axiom-a (compile '(axiom a () () (p)) #f))
(define def-d (compile '(def d () (s ()) () (t)) #f))
(define thm-z (compile '(theorem z () () (p) () (a ())) '(() (a ()))))
# a dummy of sort s
(define def-x (compile '(def x () (s ()) ((v s)) v) #f))

(define (fillers c n of) (map (λ (i) (compile (of (name c i)) #f)) (iota 0 1 n)))
(define (sorts n) (fillers "s" n (λ (x) (list 'sort x '()))))
(define (terms n) (fillers "t" n (λ (x) (list 'term x '() '(s ())))))
(define (axioms n) (fillers "a" n (λ (x) (list 'axiom x '() '() '(p)))))

# the last statement of a stripped file is what precedes its end byte and the 4 bytes of no index
(define (ends? objects . bytes)
	(lets ((bv (bytevector-concatenate (mmb-link objects #t stop))) (bytes (append bytes '(0 0 0 0 0)))
			(n (bytevector-length bv)))
		(if (not (equal? (bytevector-copy bv (- n (length bytes)) n) (list->bytevector bytes)))
			(error "wrong bytes linked:" (bytevector-copy bv (- n (length bytes)) n)))))

(define (message objects) (call/cc (λ (k) (mmb-link objects #t (λ (m name) (k m))) #f)))

(define (main sys)
	(define (with-term n) (append (list sort-s) (terms n) (list term-t def-d)))
	(define (with-axiom n) (append (list sort-s term-p) (axioms n) (list axiom-a thm-z)))
	# the same object after 0, 255, 256 and 65536 others: no data, then 1, 2 and 4 bytes
	(ends? (with-term 0) #x45 4 #x10 0)
	(ends? (with-term 255) #x45 5 #x50 255 0)
	(ends? (with-term 256) #x45 6 #x90 0 1 0)
	(ends? (with-term 65536) #x45 8 #xd0 0 0 1 0 0)
	(ends? (with-axiom 0) #x46 5 #x11 #x14 0)
	(ends? (with-axiom 255) #x46 6 #x11 #x54 255 0)
	(ends? (with-axiom 256) #x46 7 #x11 #x94 0 1 0)
	(ends? (append (sorts 127) (list sort-s def-x)) #x45 5 #x53 127 0)
	# the table data of d after 256 terms: its type, then its unify stream
	(lets ((bv (bytevector-concatenate (mmb-link (with-term 256) #t stop)))
			(u32 (λ (i) (fold (λ (n k) (+ (<< n 8) (bytevector-u8-ref bv (+ i k)))) 0 '(3 2 1 0))))
			(p (u32 (+ (u32 16) (* 8 257) 4))))
		(if (not (equal? (bytevector-copy bv p (+ p 12)) (bytevector 0 0 0 0 0 0 0 0 #xb0 0 1 0))) (error "wrong table data")))
	(lets ((case-of (λ (want objects) (if (not (equal? (message objects) want)) (error "expected the message" want)))))
		(case-of "d: not a term: t" (list sort-s def-d))
		(case-of "d: not a term: t" (list sort-s def-d term-t))
		(case-of "z: not a theorem: a" (list sort-s term-p thm-z))
		(case-of "p: not a sort: s" (list term-p))
		(case-of "p: declaration name already used" (list sort-s term-p term-p))
		(case-of "s: sort redeclared" (list sort-s (compile '(sort s ()) #f)))
		(case-of "s128: more than 128 sorts" (sorts 129))
		(case-of #f (cons sort-s (cons sort-s (sorts 127)))))
	# a stream over several blocks, a reference on each side of every edge
	(lets ((n (* 3 block-size)) (xs (map (λ (i) (if (= (band i 1) 0) (bytevector (band i 255)) '(op . x))) (iota 0 1 n)))
			(blocks refs (pack (reverse xs) refs-empty))
			(out (bytevector-concatenate (fill blocks (list->tuple (list (bytevector 1 2)))))))
		(if (not (= (length blocks) 3)) (error "expected 3 blocks:" (length blocks)))
		(if (not (equal? out (bytevector-concatenate (map (λ (x) (if (pair? x) (bytevector 1 2) x)) xs)))) (error "wrong bytes over blocks")))
	0)
