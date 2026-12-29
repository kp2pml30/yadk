# Programs of the dialect made without the reader and the pushing, for tests of ../lower/runtime.yair, and what they are to give
(define-library (frontend lisp tests by-hand)
	(import (owl toplevel) (only (bootstrap sx lang sx) nat->number number->nat) (only (backend object lower) ol-program)
		(only (backend amd64-baseline image) bl-image) (only (frontend lisp lower lower) lz-lower) (only (frontend sx baseline run) yo-run)
		(only (frontend lisp tests runtime) nats))
	(export octets octets? typed typed? prim? numbers small? values-of-each-kind program built probes said say starts? replaced plenty lowered ends elf)
	(begin
		# -- Values: integers, symbols, (), #true, #false, pairs of these, `#(octets LIST)`, `#(typed NAME VALUE)`, `#(prim N)`

		(define (kind? k) (λ (x) (and (vector? x) (eq? (vector-ref x 0) k))))
		(define octets? (kind? 'octets))
		(define typed? (kind? 'typed))
		(define prim? (kind? 'prim))
		(define (octets l) (vector 'octets l))
		(define (typed n x) (vector 'typed n x))
		(define numbers
			'((cons . 0) (car . 1) (cdr . 2) (null? . 3) (pair? . 4) (eq? . 5) (+ . 6) (- . 7) (* . 8) (quotient . 9) (remainder . 10) (= . 11) (< . 12)
				(integer? . 13) (symbol? . 14) (boolean? . 15) (procedure? . 16) (bytes? . 17) (of-list . 18) (length . 19) (at . 20) (typed? . 21) (type . 22)
				(type-name . 23) (inner . 24) (error . 25) (<< . 26) (>> . 27) (band . 28) (bior . 29) (bxor . 30) (name-of . 31) (symbol-of . 32)))
		(define (small? x) (or (and (integer? x) (<= -536870912 x 536870911)) (symbol? x) (null? x) (boolean? x)))
		(define values-of-each-kind
			(list 0 1 -1 2 536870911 -536870912 536870912 -536870913 18446744073709551616 -340282366920938463463374607431768211456 '() #true #false 'a 'utf8 '(1 . a) '(65 66) '(65 . 66) '(65 256) '(-1) '(65 a) (vector 'prim 1)
				(octets '()) (octets '(0 255 7)) (octets '(1 2 3 4 5 6 7 8)) (typed 'a 5) (typed 'utf8 (octets '(65 206 187))) (typed 'utf8 '(65))
				(typed 'a (octets '(65))) (typed 'utf8 (vector 'prim 2))))

		# -- Programs: `(NAME E ...)` calls a primitive, `(call F E ...)` the value of F; `(if E A B)`, `(lambda (X ... . REST) E)`, a symbol is
		# a variable, `(quote D)` and all other atoms are constants

		(define (sx l) (foldr (λ (x r) (list 'Cons x r)) 'Nil l))
		(define (nat-list l) (sx (map number->nat l)))
		(define (code-points s) (nats (string->list (symbol->string s))))
		(define (datum d)
			(cond
				((pair? d) (list 'ldPair (datum (car d)) (datum (cdr d)))) ((null? d) 'ldNil) ((eq? d #true) 'ldTrue) ((eq? d #false) 'ldFalse)
				((symbol? d) (list 'ldSym (code-points d)))
				((octets? d) (list 'ldBytes (nat-list (vector-ref d 1))))
				((typed? d) (list 'ldTyped (code-points (vector-ref d 1)) (datum (vector-ref d 2))))
				((< d 0) (list 'ldNeg (number->nat (- -1 d)))) (else (list 'ldInt (number->nat d)))))
		(define (const c) (list 'loConst (if (prim? c) (list 'lvPrim (number->nat (vector-ref c 1))) (list 'lvDatum (datum c)))))
		(define (index x l) (let loop ((l l) (i 0)) (cond ((null? l) #false) ((eq? x (car l)) i) (else (loop (cdr l) (+ i 1))))))
		# the names of `(X ... . REST)`, and how many are before REST
		(define (parameters l) (cond ((null? l) '()) ((pair? l) (cons (car l) (parameters (cdr l)))) (else (list l))))
		(define (count-pairs l) (if (pair? l) (+ 1 (count-pairs (cdr l))) 0))
		# X in the environment named G, a list of the parameters of each lambda around
		(define (variable x r g)
			(let loop ((r r) (i 0))
				(if (null? r) (error "by-hand: no variable" x)
					(let ((j (index x (car r)))) (if j (list 'loVar (number->nat g) (number->nat i) (number->nat j)) (loop (cdr r) (+ i 1)))))))
		# `(TERM BLOCKS . J)`, J the next free block
		(define (let-term n op x) (cons (list 'ltLet (number->nat n) op (car x)) (cdr x)))
		(define (give-back v s n j) (cons (list 'ltReturn (number->nat (cadr s)) (number->nat v)) (cons '() j)))
		# (K V S N J) gives that for what follows E, whose value is the name V. R are the variables; S the names that are still needed,
		# the first 2 the environment and the continuation; N is the next name, J the next block
		(define (compile e r s n j k)
			(define (value op) (let-term n op (k n s (+ n 1) j)))
			(cond
				((symbol? e) (value (variable e r (car s))))
				((not (pair? e)) (value (const e)))
				((eq? (car e) 'quote) (value (const (cadr e))))
				((eq? (car e) 'lambda)
					(lets ((all (parameters (cadr e))) (rest (= (length all) (count-pairs (cadr e))))
							(body (compile (caddr e) (cons all r) '(0 1) 2 (+ j 1) give-back)) (next (k n s (+ n 1) (cddr body))))
						(let-term n (list 'loClosure (list 'lCount (if rest 'False 'True) (number->nat (count-pairs (cadr e)))) (number->nat j) (number->nat (car s)))
							(cons (car next)
								(cons (cons (list 'lbBody (number->nat j) (car body)) (append (cadr body) (cadr next))) (cddr next))))))
				((eq? (car e) 'if)
					(compile (cadr e) r s n j
						(λ (v s n j)
							(lets ((no (compile (cadddr e) r s (+ n 1) j k)) (yes (compile (caddr e) r s (+ n 1) (cddr no) k)))
								(let-term n (list 'loIsFalse (number->nat v))
									(cons (list 'ltBranch (number->nat n) (car no) (car yes)) (cons (append (cadr no) (cadr yes)) (cddr yes))))))))
				(else
					(let ((base (length s)) (called (eq? (car e) 'call)))
						(let loop ((es (cdr e)) (s s) (n n) (j j))
							(if (pair? es)
								(compile (car es) r s n j (λ (v s n j) (loop (cdr es) (append s (list v)) n j)))
								(lets ((next (k 0 (iota 1 1 (+ base 1)) (+ base 1) (+ j 1))) (vs (drop s base)) (m (if called n (+ n 1)))
										(rest
											(let-term m (list 'loFrame (number->nat j) (nat-list (take s base)))
												(cons (list 'ltApply (number->nat (if called (car vs) n)) (nat-list (if called (cdr vs) vs)) (number->nat m))
													(cons (cons (list 'lbRest (number->nat j) (nat-list (iota 3 1 (+ base 1))) (car next)) (cadr next)) (cddr next))))))
									(if called rest (let-term n (const (vector 'prim (cdr (assq (car e) numbers)))) rest)))))))))
		(define (program e)
			(let ((x (compile e '() '(0 1) 2 1 give-back)))
				(sx (cons (list 'lbBody (number->nat 0) (car x)) (cadr x)))))

		# an expression for a value
		(define (built x)
			(cond
				((octets? x) (list 'of-list (list 'quote (vector-ref x 1))))
				((typed? x) (list 'type (built (vector-ref x 1)) (built (vector-ref x 2))))
				((prim? x) x)
				((and (pair? x) (not (small? (car x)))) (list 'cons (built (car x)) (built (cdr x))))
				(else (list 'quote x))))
		# expressions that all are true if and only if E has the value X
		(define (probes e x)
			(cond
				((pair? x) (append (probes (list 'car e) (car x)) (probes (list 'cdr e) (cdr x))))
				((typed? x) (append (probes (list 'type-name e) (vector-ref x 1)) (probes (list 'inner e) (vector-ref x 2))))
				((octets? x)
					(let ((l (vector-ref x 1)))
						(cons (list '= (list 'length e) (length l)) (zip (λ (i b) (list '= (list 'at e i) b)) (iota 0 1 (length l)) l))))
				((prim? x) (list (list 'procedure? e)))
				(else (list (list (if (small? x) 'eq? '=) e (list 'quote x))))))
		(define (said l) (append (string->bytes "error: ") (append l '(10))))
		(define (say e) (list 'error (list 'type ''utf8 e)))
		(define (starts? a b) (or (null? a) (and (pair? b) (= (car a) (car b)) (starts? (cdr a) (cdr b)))))

		# -- Runs

		(define plenty (expt 2 40))
		(define (replaced from to x)
			(cond
				((not (pair? x)) x)
				((and (eq? (car x) 'bConst) (= (nat->number (caddr x)) from)) (list 'bConst (cadr x) (number->nat to)))
				(else (cons (replaced from to (car x)) (replaced from to (cdr x))))))
		(define (lowered run e) (let ((x (lz-lower run (program e)))) (if (eq? x 'None) (error "by-hand: refused:" e) (cadr x))))
		# (STATUS OUT ERR OBJECTS), with the arguments of `yo-run`
		(define (ends p in chunk room fail)
			(let ((x (yo-run p in chunk room fail))) (list (car x) (cadr x) (get (caddr x) 'err '()) (get (caddr x) 'new 0))))
		(define (elf p)
			(let loop ((l (cadr (bl-image (cadr (ol-program p)))))) (if (eq? l 'Nil) '() (cons (nat->number (cadr l)) (loop (caddr l))))))))
