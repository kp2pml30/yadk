# A program of the Lisp's dialect (../../../frontend/lisp/push/datum.scm) as records of rank 2, behind the runtime's blocks as those of rank 1.
# Its integers are small ones as in the dialect `smallint` if the runtime has these.
# It may also have the op `(loBind G X)`, which the dialect in SX has not: the environment G with the value X around it
(define-library (backend baseline tests dialect)
	(import (owl toplevel) (bootstrap sx lang sx) (only (frontend sx source eval) from-list) (backend baseline tests records))
	(export dialect-records-of flat)
	(begin
		(define num nat->number)
		(define (zeros n) (map (λ (_) 0) (iota 0 1 n)))

		# -- Tables: a trie, `(VALUE . TRIES)` or #false, whose keys are lists of small numbers

		(define (find t key)
			(cond ((not t) #false) ((null? key) (car t)) (else (find (get (cdr t) (car key) #false) (cdr key)))))
		(define (with t key x)
			(let ((t (or t (cons #false empty))))
				(if (null? key) (cons x (cdr t))
					(cons (car t) (put (cdr t) (car key) (with (get (cdr t) (car key) #false) (cdr key) x))))))
		# a number as a key
		(define (key-of n) (if (= n 0) '() (cons (remainder n 65536) (key-of (quotient n 65536)))))
		# from a number to its first place in L, counted from I, or #false
		(define (places l i)
			(let ((t (foldr (λ (x t) (with t (key-of (car x)) (cdr x))) #false (zip cons l (iota i 1 (+ i (length l)))))))
				(λ (n) (find t (key-of n)))))

		# -- Constants, the parts before the whole: `(COUNT SLOTS MAKERS)`, where a maker puts the record of a constant in front of others, the last one first

		# 8 octets in a word, the last one not full
		(define (octet-words l)
			(let loop ((l l) (w 0) (k 0) (done '()))
				(cond
					((= k 8) (loop l 0 0 (cons w done)))
					((null? l) (reverse (cons w done)))
					(else (loop (cdr l) (+ w (* (car l) (expt 256 k))) (+ k 1) done)))))
		(define (digits n) (if (= n 0) '() (cons (remainder n (expt 2 32)) (digits (quotient n (expt 2 32))))))
		# the slot of the constant with KEY, and CS with it; MAKE gives its record, given the slot, in front of others
		(define (known-by key make cs)
			(let ((i (find (cadr cs) key)))
				(if i (values i cs)
					(let ((i (+ (car cs) 1))) (values i (list i (with (cadr cs) key i) (cons (λ (r) (make i r)) (caddr cs))))))))
		(define (small w) (λ (i r) (record 86 0 0 0 i 0 w '() r)))
		(define (octets w cs)
			(let ((l (map num (from-list w)))) (known-by (cons 0 l) (λ (i r) (record 88 0 0 0 i 0 (length l) (octet-words l) r)) cs)))
		(define (symbol w cs)
			(lets ((o cs (octets w cs))) (known-by (cons 1 (key-of o)) (λ (i r) (record 102 0 0 o i 0 0 '() r)) cs)))
		# the slot of a datum, and CS with it and its parts
		(define (datum d cs)
			(define (pair kind a b cs)
				(known-by (cons (+ kind 1) (cons (length (key-of a)) (append (key-of a) (key-of b)))) (λ (i r) (record 87 0 0 a i b kind '() r)) cs))
			# N, or -1 - N where KIND is 10
			(define (integer kind n)
				(known-by (cons (+ kind 1) (key-of n))
					(if (< n (expt 2 29)) (small (* 2 (if (= kind 2) n (- #x3fffffff n)))) (λ (i r) (record 101 0 0 0 i 0 kind (digits n) r))) cs))
			(case (if (pair? d) (car d) d)
				((ldNil) (known-by '(4) (small 5) cs)) ((ldFalse) (known-by '(5) (small 13) cs)) ((ldTrue) (known-by '(6) (small 21) cs))
				((ldInt) (integer 2 (num (cadr d)))) ((ldNeg) (integer 10 (num (cadr d))))
				((ldSym) (symbol (cadr d) cs))
				((ldPair) (lets ((a cs (datum (cadr d) cs)) (b cs (datum (caddr d) cs))) (pair 1 a b cs)))
				((ldTyped) (lets ((a cs (symbol (cadr d) cs)) (b cs (datum (caddr d) cs))) (pair 7 a b cs)))
				(else (octets (cadr d) cs))))
		(define (constant c cs)
			(if (eq? (car c) 'lvPrim) (let ((n (num (cadr c)))) (known-by (cons 9 (key-of n)) (small (+ 3 (* 8 n))) cs)) (datum (cadr c) cs)))
		(define (slot c cs) (lets ((i _ (constant c cs))) i))
		(define (constants t cs)
			(case (car t)
				((ltLet)
					(constants (cadddr t) (if (eq? (car (caddr t)) 'loConst) (lets ((_ cs (constant (cadr (caddr t)) cs))) cs) cs)))
				((ltBranch) (constants (cadddr t) (constants (caddr t) cs)))
				(else cs)))
		(define (bytes s) (foldr (λ (c r) (list 'Cons (number->nat c) r)) 'Nil (string->bytes s)))
		(define (two a b) (list 'ldPair a (list 'ldPair b 'ldNil)))
		(define (sym s) (list 'ldSym (bytes s)))
		(define known
			(fold (λ (cs d) (lets ((_ cs (datum d cs))) cs)) (list 0 #false '())
				(ilist (two (sym "Ok") 'ldNil) (two (sym "Err") (sym "io")) 'ldTrue 'ldFalse
					(map sym '("utf8" "pure" "bind" "op" "write" "read" "fail" "put" "exit" "get" "open" "seek" "close" "none" "exists" "denied" "kind" "full" "closed" "memory" "sync")))))

		# -- Terms with N names; PLACE gives the number of a block

		(define (takes c) (+ (* 2 (num (caddr c))) (if (eq? (cadr c) 'True) 1 0)))
		(define (term t n place cs r)
			(define (at i) (num (list-ref t i)))
			(case (car t)
				((ltLet)
					(lets ((o (caddr t)) (z (at 1)) (k (term (cadddr t) (+ n 1) place cs r)) (of (λ (i) (num (list-ref o i)))))
						(case (car o)
							((loConst) (record 90 0 z (slot (cadr o) cs) 0 0 0 '() k))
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
					(cs (fold (λ (cs b) (constants (list-ref b (- (length b) 1)) cs)) known bs))
					(place (places (map (λ (b) (num (cadr b))) bs) (+ l 1)))
					(ids (iota 0 1 l)))
				(define (block b r)
					(let ((i (place (num (cadr b)))))
						(if (eq? (car b) 'lbBody) (record 84 0 0 i 0 0 0 '() (term (caddr b) 2 place cs r))
							(let ((e (length (from-list (caddr b))))) (record 85 0 0 i 0 0 0 (zeros e) (term (cadddr b) (+ 3 e) place cs r))))))
				((if (has-small? run) with-small self) (header (+ l 1 (length bs)) 2
					(foldr (λ (c r) (object-block (car c) (cdr c) r))
						(record 83 0 0 l 0 0 (car cs) '()
							(fold (λ (r make) (make r)) (record 89 0 0 (place 0) 0 0 0 '() (foldr block '() bs)) (caddr cs)))
						(zip cons ids kept))))))

		# -- Records whose blocks may stand in an open arm, to those with 1 block behind the other, numbered in their order

		(define (flat l)
			(define ws (numbers l))
			(define rs (split-records (list-tail ws 8)))
			(define (one-of r ops) (memv (car r) ops))
			(let loop ((rs rs) (new '()) (bodies empty) (i -1) (open '()) (body? #false))
				(cond
					((null? rs)
						(lets ((ids (reverse new)) (to (places ids 0)) (put-at (λ (r k) (append (take r k) (cons (to (list-ref r k)) (list-tail r (+ k 1)))))))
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
