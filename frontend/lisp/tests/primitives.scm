# The primitives of ../lower/runtime.yair on the machine of YAIR with objects, against the table `lp_table` as `model` here has it:
# each one on values of every kind, without the reader and the pushing. A program is an expression, which is cut into blocks here
# Usage: primitives.scm DIR, where DIR/text.elf becomes a program that ends with the error `λ on Linux`
(import (owl toplevel) (ya sys) (only (backend object lower) ol-program) (only (backend amd64-bootstrap image) ab-image) (only (bootstrap sx lang sx) nat->number number->nat) (only (frontend lisp lower lower) lz-lower)
	(only (frontend sx baseline run) yo-run) (only (frontend lisp tests runtime) nats runtime))

# -- Values: integers, symbols, (), #true, #false, pairs of these, `#(octets LIST)`, `#(typed NAME VALUE)`, `#(prim N)`

(define (kind? k) (λ (x) (and (vector? x) (eq? (vector-ref x 0) k))))
(define octets? (kind? 'octets))
(define typed? (kind? 'typed))
(define prim? (kind? 'prim))
(define (octets l) (vector 'octets l))
(define numbers
	'((cons . 0) (car . 1) (cdr . 2) (null? . 3) (pair? . 4) (eq? . 5) (+ . 6) (- . 7) (* . 8) (quotient . 9) (remainder . 10) (= . 11) (< . 12)
		(integer? . 13) (symbol? . 14) (boolean? . 15) (procedure? . 16) (bytes? . 17) (of-list . 18) (length . 19) (at . 20) (typed? . 21) (type . 22)
		(type-name . 23) (inner . 24) (error . 25)))
(define (small? x) (or (integer? x) (symbol? x) (null? x) (boolean? x)))
(define (octet-list? l) (if (pair? l) (and (integer? (car l)) (<= 0 (car l) 255) (octet-list? (cdr l))) (null? l)))
(define (fits x) (if (<= -536870912 x 536870911) x 'gives-up))
# `(gives . VALUE)`, `(says . LIST)`, `error` or `gives-up`
(define (model p as)
	(define (gives x) (cons 'gives x))
	(define (sum x) (let ((y (fits x))) (if (eq? y 'gives-up) y (gives y))))
	(define (one f) (if (= (length as) 1) (f (car as)) 'error))
	(define (two f) (if (= (length as) 2) (f (car as) (cadr as)) 'error))
	(define (part ok get) (one (λ (x) (if (ok x) (gives (get x)) 'error))))
	(define (test ok) (one (λ (x) (gives (ok x)))))
	(define (arith f) (two (λ (x y) (if (and (integer? x) (integer? y)) (f x y) 'error))))
	(define (divided) (arith (λ (_ y) (if (= y 0) 'error 'gives-up))))
	(case p
		((cons) (two (λ (x y) (gives (cons x y)))))
		((car) (part pair? car))
		((cdr) (part pair? cdr))
		((null?) (test null?))
		((pair?) (test pair?))
		((eq?) (two (λ (x y) (gives (and (small? x) (small? y) (equal? x y))))))
		((+) (arith (λ (x y) (sum (+ x y)))))
		((-) (arith (λ (x y) (sum (- x y)))))
		((*) (arith (λ (x y) 'gives-up)))
		((quotient remainder) (divided))
		((=) (arith (λ (x y) (gives (= x y)))))
		# `<` of ya-lisp holds of a negative integer below -2^24 and itself
		((<) (arith (λ (x y) (gives (and (not (= x y)) (< x y))))))
		((integer?) (test integer?))
		((symbol?) (test symbol?))
		((boolean?) (test boolean?))
		((procedure?) (test prim?))
		((bytes?) (test octets?))
		((of-list) (part octet-list? octets))
		((length) (part octets? (λ (x) (length (vector-ref x 1)))))
		((at)
			(two (λ (x y)
				(if (and (octets? x) (integer? y) (<= 0 y) (< y (length (vector-ref x 1)))) (gives (list-ref (vector-ref x 1) y)) 'error))))
		((typed?) (test typed?))
		((type) (two (λ (x y) (if (symbol? x) (gives (vector 'typed x y)) 'error))))
		((type-name) (part typed? (λ (x) (vector-ref x 1))))
		((inner) (part typed? (λ (x) (vector-ref x 2))))
		((error)
			(one (λ (x) (if (and (typed? x) (eq? (vector-ref x 1) 'utf8) (octets? (vector-ref x 2))) (cons 'says (vector-ref (vector-ref x 2) 1)) 'error))))
		(else (error "primitives: no model of" p))))

# -- Programs: `(NAME E ...)` calls a primitive, `(if E A B)` gives 1 of the constants A and B, `(quote D)` or an integer is a constant

(define (sx l) (foldr (λ (x r) (list 'Cons x r)) 'Nil l))
(define (datum d)
	(cond
		((pair? d) (list 'ldPair (datum (car d)) (datum (cdr d)))) ((null? d) 'ldNil) ((eq? d #true) 'ldTrue) ((eq? d #false) 'ldFalse)
		((symbol? d) (list 'ldSym (nats (string->list (symbol->string d))))) ((< d 0) (list 'ldNeg (number->nat (- -1 d)))) (else (list 'ldInt (number->nat d)))))
(define (nat-list l) (sx (map number->nat l)))
(define (const c) (list 'loConst (if (prim? c) (list 'lvPrim (number->nat (vector-ref c 1))) (list 'lvDatum (datum c)))))
(define (let-term n op r) (cons (list 'ltLet (number->nat n) op (car r)) (cdr r)))
# (K V S N J) gives `(TERM BLOCKS . J2)` for what follows E, whose value is the name V. S are the names that are still needed, the
# first 2 the environment and the continuation; N is the next name, J the next block
(define (compile e s n j k)
	(cond
		((not (pair? e)) (let-term n (const e) (k n s (+ n 1) j)))
		((eq? (car e) 'quote) (let-term n (const (cadr e)) (k n s (+ n 1) j)))
		((eq? (car e) 'if)
			(compile (cadr e) s n j
				(λ (v s n j)
					(lets ((m (+ n 1)) (no (let-term m (const (cadddr e)) (k m s (+ m 1) j))) (yes (let-term m (const (caddr e)) (k m s (+ m 1) (cddr no)))))
						(let-term n (list 'loIsFalse (number->nat v))
							(cons (list 'ltBranch (number->nat n) (car no) (car yes)) (cons (append (cadr no) (cadr yes)) (cddr yes))))))))
		(else
			(let ((base (length s)))
				(let loop ((es (cdr e)) (s s) (n n) (j j))
					(if (pair? es)
						(compile (car es) s n j (λ (v s n j) (loop (cdr es) (append s (list v)) n j)))
						(let ((r (k 0 (iota 1 1 (+ base 1)) (+ base 1) (+ j 1))))
							(let-term n (const (vector 'prim (cdr (assq (car e) numbers))))
								(let-term (+ n 1) (list 'loFrame (number->nat j) (nat-list (take s base)))
									(cons (list 'ltApply (number->nat n) (nat-list (drop s base)) (number->nat (+ n 1)))
										(cons (cons (list 'lbRest (number->nat j) (nat-list (iota 3 1 (+ base 1))) (car r)) (cadr r)) (cddr r))))))))))))
(define (program e)
	(let ((r (compile e '(0 1) 2 1 (λ (v s n j) (cons (list 'ltReturn (number->nat (cadr s)) (number->nat v)) (cons '() j))))))
		(sx (cons (list 'lbBody (number->nat 0) (car r)) (cadr r)))))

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
		(else (list (list 'eq? e (list 'quote x))))))
(define (said l) (append (string->bytes "error: ") (append l '(10))))
(define (say e) (list 'error (list 'type ''utf8 e)))
(define (built-error l) (say (built (octets l))))

(define plenty (expt 2 40))
(define (replaced from to x)
	(cond
		((not (pair? x)) x)
		((and (eq? (car x) 'bConst) (= (nat->number (caddr x)) from)) (list 'bConst (cadr x) (number->nat to)))
		(else (cons (replaced from to (car x)) (replaced from to (cdr x))))))

(define values-of-each-kind
	(list 0 1 -1 2 536870911 -536870912 '() #true #false 'a 'utf8 '(1 . a) '(65 66) '(65 . 66) '(65 256) '(-1) '(65 a) (vector 'prim 1)
		(octets '()) (octets '(0 255 7)) (octets '(1 2 3 4 5 6 7 8)) (vector 'typed 'a 5) (vector 'typed 'utf8 (octets '(65 206 187))) (vector 'typed 'utf8 '(65))
		(vector 'typed 'a (octets '(65))) (vector 'typed 'utf8 (vector 'prim 2))))
# for all pairs of them
(define few (list 0 2 -1 536870911 -536870912 '() #false 'a '(1 . a) (vector 'prim 1) (octets '(0 255 7)) (vector 'typed 'a 5)))

(define (main sys)
	(let ((run (runtime (sys-fs sys))))
		(define (lowered e) (let ((r (lz-lower run (program e)))) (if (eq? r 'None) (error "primitives: refused:" e) (cadr r))))
		(define (end p chunk room) (let ((r (yo-run p '() chunk room 0))) (list (car r) (get (caddr r) 'err '()) (cadr r) (get (caddr r) 'new 0))))
		(define (wrong e want got) (error "primitives: differs:" (list e 'wants want 'gets (list (car got) (bytes->string (cadr got))))))
		(define (must e want ok) (let ((got (end (lowered e) 4096 plenty))) (if (not (ok got)) (wrong e want got))))
		(define (says l) (λ (got) (and (= (car got) 1) (equal? (cadr got) (said l)) (null? (caddr got)))))
		(define (starts? a b) (or (null? a) (and (pair? b) (= (car a) (car b)) (starts? (cdr a) (cdr b)))))
		(define fails (λ (got) (and (= (car got) 1) (starts? (string->bytes "error: ") (cadr got)))))
		# E ends as WANT says, where 1 program looks at each part of the value
		(define (check e want)
			(cond
				((eq? want 'error) (must e want fails))
				((eq? want 'gives-up) (must e want (λ (got) (and (= (car got) 2) (null? (cadr got))))))
				((eq? (car want) 'says) (must e want (says (cdr want))))
				(else (for-each (λ (p) (must (say (list 'of-list (list 'cons (list 'if p 84 70) ''()))) want (says '(84)))) (probes e (cdr want))))))
		(define (call p as) (check (cons p (map built as)) (model p as)))
		(define names (map car numbers))
		(for-each (λ (p) (call p '()) (call p '((1) 2)) (call p '(1 2 3))(for-each (λ (x) (call p (list x))) values-of-each-kind)) names)
		(for-each
			(λ (p) (for-each (λ (x) (for-each (λ (y) (call p (list x y))) few)) few))
			'(cons eq? + - * quotient remainder = < at type))
		# lengths around the 8 octets of a word
		(for-each
			(λ (n) (let ((l (map (λ (i) (modulo (+ 250 i) 256)) (iota 0 1 n)))) (call 'of-list (list l)) (call 'error (list (vector 'typed 'utf8 (octets l))))))
			'(1 7 8 9 15 16 17 40))
		# short writes, and a buffer of 24 octets
		(let* ((l (map (λ (i) (+ 65 (modulo i 26))) (iota 0 1 100))) (p (lowered (built-error l))))
			(for-each
				(λ (c) (let ((got (end (car c) (cdr c) plenty))) (if (not ((says l) got)) (wrong 'long l got))))
				(list (cons p 1) (cons p 7) (cons (replaced 65536 24 p) 4096) (cons (replaced 65536 24 p) 5))))
		# more octets than a word can count, with 3 for 2^27 - 1
		(for-each
			(λ (c) (let ((got (end (replaced #x7ffffff 3 (lowered (built-error (car c)))) 4096 plenty))) (if (not (= (car got) (cdr c))) (wrong 'count c got))))
			'(((65 66 67) . 1) ((65 66 67 68) . 2)))
		# no memory for each object in turn
		(let* ((p (lowered (built-error '(65 66)))) (new (cadddr (end p 4096 plenty))))
			(for-each
				(λ (room) (let ((got (end p 4096 room))) (if (not (= (car got) (if (< room new) 2 1))) (wrong 'room room got))))
				(iota 0 1 (+ new 1))))
		(let ((elf (ab-image (cadr (ol-program (lowered (built-error (string->bytes "λ on Linux"))))))))
			(write-file (sys-fs sys) (str (cadr (command-line sys)) "/text.elf")
				(let loop ((l (cadr elf))) (if (eq? l 'Nil) '() (cons (nat->number (cadr l)) (loop (caddr l)))))))
		(debug-print "primitives: " (length numbers) " on " (length values-of-each-kind) " values: OK")
		0))
