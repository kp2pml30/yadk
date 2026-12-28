# A program of the Lisp's dialect (../../../frontend/lisp/push/datum.scm) as records of rank 2, behind the runtime's blocks as those of rank 1.
# It may also have the op `(loBind G X)`, which the dialect in SX has not: the environment G with the value X around it
(define-library (backend baseline tests dialect)
	(import (owl toplevel) (bootstrap sx lang sx) (only (frontend sx source eval) from-list) (backend baseline tests records))
	(export dialect-records-of flat)
	(begin
		(define num nat->number)
		(define (index-of x l) (let loop ((l l) (i 0)) (cond ((null? l) #false) ((equal? (car l) x) i) (else (loop (cdr l) (+ i 1))))))
		# L without what it has twice, each in its first place
		(define (once l) (reverse (fold (λ (r x) (if (index-of x r) r (cons x r))) '() l)))
		(define (zeros n) (map (λ (_) 0) (iota 0 1 n)))

		# -- Constants, the parts before the whole

		(define (bytes s) (foldr (λ (c r) (list 'Cons (number->nat c) r)) 'Nil (string->bytes s)))
		(define (datum d) (list 'lvDatum d))
		(define (parts d)
			(case (if (pair? d) (car d) d)
				((ldPair) (append (parts (cadr d)) (append (parts (caddr d)) (list (datum d)))))
				((ldTyped) (cons (datum (list 'ldSym (cadr d))) (append (parts (caddr d)) (list (datum d)))))
				(else (list (datum d)))))
		(define (constants t)
			(case (car t)
				((ltLet)
					(append
						(let ((o (caddr t)))
							(if (eq? (car o) 'loConst) (if (eq? (car (cadr o)) 'lvDatum) (parts (cadr (cadr o))) (list (cadr o))) '()))
						(constants (cadddr t))))
				((ltBranch) (append (constants (caddr t)) (constants (cadddr t))))
				(else '())))
		(define (two a b) (list 'ldPair a (list 'ldPair b 'ldNil)))
		(define (sym s) (list 'ldSym (bytes s)))
		(define known (append (parts (two (sym "Ok") 'ldNil)) (append (parts (two (sym "Err") (sym "io"))) (append (parts 'ldTrue) (parts 'ldFalse)))))
		(define first-symbols (map bytes '("utf8" "pure" "bind" "op" "write" "read" "fail" "put" "exit" "get" "open" "seek" "close" "none" "exists" "denied" "kind" "full"
				"closed" "memory" "io" "sync")))
		(define (symbols cs)
			(once (append first-symbols (foldr (λ (c r) (if (and (eq? (car c) 'lvDatum) (pair? (cadr c)) (eq? (car (cadr c)) 'ldSym)) (cons (cadr (cadr c)) r) r)) '() cs))))
		# 8 octets in a word, the last one not full
		(define (octet-words l)
			(let loop ((l l) (w 0) (k 0) (done '()))
				(cond
					((= k 8) (loop l 0 0 (cons w done)))
					((null? l) (reverse (cons w done)))
					(else (loop (cdr l) (+ w (* (car l) (expt 256 k))) (+ k 1) done)))))
		(define (digits n) (if (= n 0) '() (cons (remainder n (expt 2 32)) (digits (quotient n (expt 2 32))))))
		# the record of the constant C, number I of CS
		(define (constant c i cs names r)
			(define (at d) (index-of (datum d) cs))
			(define (small w) (record 86 0 0 0 i 0 w '() r))
			(define (pair kind a b) (record 87 0 0 (at a) i (at b) kind '() r))
			# N, or -1 - N where KIND is 10
			(define (integer kind n)
				(if (< n (expt 2 29)) (small (* 2 (if (= kind 2) n (- #x3fffffff n)))) (record 101 0 0 0 i 0 kind (digits n) r)))
			(if (eq? (car c) 'lvPrim) (small (+ 3 (* 8 (num (cadr c)))))
				(let ((d (cadr c)))
					(case (if (pair? d) (car d) d)
						((ldNil) (small 5)) ((ldFalse) (small 13)) ((ldTrue) (small 21))
						((ldInt) (integer 2 (num (cadr d)))) ((ldNeg) (integer 10 (num (cadr d))))
						((ldSym) (small (+ 1 (* 8 (index-of (cadr d) names)))))
						((ldPair) (pair 1 (cadr d) (caddr d)))
						((ldTyped) (pair 7 (list 'ldSym (cadr d)) (caddr d)))
						(else (let ((l (map num (from-list (cadr d))))) (record 88 0 0 0 i 0 (length l) (octet-words l) r)))))))

		# -- Terms with N names; PLACE gives the number of a block

		(define (takes c) (+ (* 2 (num (caddr c))) (if (eq? (cadr c) 'True) 1 0)))
		(define (term t n place cs r)
			(define (at i) (num (list-ref t i)))
			(case (car t)
				((ltLet)
					(lets ((o (caddr t)) (z (at 1)) (k (term (cadddr t) (+ n 1) place cs r)) (of (λ (i) (num (list-ref o i)))))
						(case (car o)
							((loConst) (record 90 0 z (index-of (cadr o) cs) 0 0 0 '() k))
							((loVar) (record 91 0 z (of 1) (of 3) 0 0 (zeros (of 2)) k))
							((loIsFalse) (record 92 0 z (of 1) 0 0 0 '() k))
							((loClosure) (record 93 0 z (place (of 2)) (of 3) 0 (takes (cadr o)) (zeros n) k))
							((loBind) (record 100 0 z (of 1) (of 2) 0 0 (zeros n) k))
							((loRec)
								(let ((ls (from-list (cadr o))))
									(record 94 0 z (of 2) 0 0 (length ls) (zeros n)
										(foldr (λ (l r) (record 95 0 0 (place (num (caddr (cdr l)))) z (car l) (takes (cadr (cdr l))) (zeros (+ n 1)) r)) k (zip cons (iota 1 1 (+ (length ls) 1)) ls)))))
							(else (let ((as (map num (from-list (caddr o))))) (record 96 0 z (place (of 1)) 0 0 (length as) (append as (zeros n)) k))))))
				((ltBranch) (record 97 0 0 (at 1) 0 0 0 '() (term (caddr t) n place cs (term (cadddr t) n place cs r))))
				((ltReturn) (record 98 0 0 (at 1) (at 2) 0 0 '() r))
				(else (let ((as (map num (from-list (caddr t))))) (record 99 0 0 (at 1) (at 3) 0 (length as) (append as (zeros n)) r)))))

		# RUN are the blocks of runtime.yair, of which the last one is left out, Q those of the dialect
		(define (dialect-records-of run q)
			(lets ((kept (reverse (cdr (reverse (from-list run))))) (bs (from-list q)) (l (length kept))
					(cs (once (append known (foldr (λ (b r) (append (constants (list-ref b (- (length b) 1))) r)) '() bs)))) (names (symbols cs))
					(ids (map (λ (b) (num (cadr b))) bs)) (place (λ (i) (+ l 1 (index-of i ids))))
					(count (λ (l) (iota 0 1 (length l)))))
				(define (block b r)
					(let ((i (place (num (cadr b)))))
						(if (eq? (car b) 'lbBody) (record 84 0 0 i 0 0 0 '() (term (caddr b) 2 place cs r))
							(let ((e (length (from-list (caddr b))))) (record 85 0 0 i 0 0 0 (zeros e) (term (cadddr b) (+ 3 e) place cs r))))))
				(header (+ l 1 (length bs)) 2
					(foldr (λ (c r) (object-block (car c) (cdr c) r))
						(record 83 0 0 l 0 0 (length cs) '()
							(foldr (λ (c r) (constant (cdr c) (car c) cs names r)) (record 89 0 0 (place 0) 0 0 0 '() (foldr block '() bs)) (zip cons (count cs) cs)))
						(zip cons (count kept) kept)))))

		# -- Records whose blocks may stand in an open arm, to those with 1 block behind the other, numbered in their order

		(define (flat l)
			(define ws (numbers l))
			(define rs (split-records (list-tail ws 8)))
			(define (one-of r ops) (memv (car r) ops))
			(let loop ((rs rs) (new '()) (bodies empty) (i -1) (open '()) (body? #false))
				(cond
					((null? rs)
						(lets ((ids (reverse new)) (to (λ (b) (index-of b ids))) (put-at (λ (r k) (append (take r k) (cons (to (list-ref r k)) (list-tail r (+ k 1)))))))
							(define (renumbered r)
								(cond ((one-of r '(0 37 2 39 20 57)) (put-at r 4)) ((one-of r '(79)) (put-at (put-at r 5) 6)) (else r)))
							(words (append (list (car ws) (length ids)) (list-tail (take ws 8) 2))
								(foldr (λ (i r) (foldr words r (map renumbered (reverse (get bodies i '()))))) '() (iota 0 1 (length ids))))))
					((one-of (car rs) '(0 37))
						(if body? (error "flat: a block in a body" (car rs)))
						(let ((i (length new))) (loop (cdr rs) (cons (list-ref (car rs) 4) new) (put bodies i (list (car rs))) i open #true)))
					(else
						(lets ((r (car rs)) (i (if body? i (car open))) (open (if body? open (cdr open))) (bodies (put bodies i (cons r (get bodies i '())))))
							(cond
								((one-of r '(19 56)) (loop (cdr rs) new bodies i (cons i open) #true))
								((one-of r '(20 21 22 57 58 59 79)) (loop (cdr rs) new bodies i open #false))
								(else (loop (cdr rs) new bodies i open #true))))))))))
