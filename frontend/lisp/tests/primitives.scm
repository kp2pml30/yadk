# The primitives of ../lower/runtime.yair on the machine of YAIR with objects, against the table `lp_table` as `model` here has it:
# each one on values of every kind
# Usage: primitives.scm DIR PART PARTS, where DIR/text.elf becomes a program that ends with the error `λ on Linux`. PART, from 0, has its
# share of the primitives, as 1 process with all of them needs more than 4 GB
(import (owl toplevel) (ya sys) (only (frontend lisp tests runtime) runtime) (frontend lisp tests by-hand))

(define (octet-list? l) (if (pair? l) (and (integer? (car l)) (<= 0 (car l) 255) (octet-list? (cdr l))) (null? l)))
# `(gives . VALUE)`, `(says . LIST)` or `error`
(define (model p as)
	(define (gives x) (cons 'gives x))
	(define (one f) (if (= (length as) 1) (f (car as)) 'error))
	(define (two f) (if (= (length as) 2) (f (car as) (cadr as)) 'error))
	(define (part ok get) (one (λ (x) (if (ok x) (gives (get x)) 'error))))
	(define (test ok) (one (λ (x) (gives (ok x)))))
	(define (arith f) (two (λ (x y) (if (and (integer? x) (integer? y)) (f x y) 'error))))
	# F of each pair of bits of 2 integers
	(define (bitwise f)
		(arith (λ (x y) (let loop ((x x) (y y) (bits '()))
				(let ((b (f (modulo x 2) (modulo y 2))))
					(if (and (<= -1 x 0) (<= -1 y 0)) (gives (fold (λ (sum b) (+ (* 2 sum) b)) (- 0 b) bits))
						(loop (floor-half x) (floor-half y) (cons b bits))))))))
	(define (floor-half x) (quotient (- x (modulo x 2)) 2))
	(define (shifted-down x n) (if (or (= n 0) (= x 0) (= x -1)) x (shifted-down (floor-half x) (- n 1))))
	(define (shift f) (arith (λ (x n) (if (< n 0) 'error (f x n)))))
	(define (divided f) (arith (λ (x y) (if (= y 0) 'error (gives (f x y))))))
	(case p
		((cons) (two (λ (x y) (gives (cons x y)))))
		((car) (part pair? car))
		((cdr) (part pair? cdr))
		((null?) (test null?))
		((pair?) (test pair?))
		((eq?) (two (λ (x y) (gives (and (small? x) (small? y) (equal? x y))))))
		((+) (arith (λ (x y) (gives (+ x y)))))
		((-) (arith (λ (x y) (gives (- x y)))))
		((*) (arith (λ (x y) (gives (* x y)))))
		((quotient) (divided quotient))
		((remainder) (divided remainder))
		((=) (arith (λ (x y) (gives (= x y)))))
		# `<` of ya-lisp holds of a negative integer below -2^24 and itself
		((<) (arith (λ (x y) (gives (and (not (= x y)) (< x y))))))
		((<<) (shift (λ (x n) (cond ((= x 0) (gives 0)) ((< n 1000) (gives (* x (expt 2 n)))) (else 'gives-up)))))
		((>>) (shift (λ (x n) (gives (shifted-down x n)))))
		((band) (bitwise *))
		((bior) (bitwise max))
		((bxor) (bitwise (λ (a b) (if (= a b) 0 1))))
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
		((type) (two (λ (x y) (if (symbol? x) (gives (typed x y)) 'error))))
		((type-name) (part typed? (λ (x) (vector-ref x 1))))
		((inner) (part typed? (λ (x) (vector-ref x 2))))
		((error)
			(one (λ (x) (if (and (typed? x) (eq? (vector-ref x 1) 'utf8) (octets? (vector-ref x 2))) (cons 'says (vector-ref (vector-ref x 2) 1)) 'error))))
		(else (error "primitives: no model of" p))))

# for all pairs of them
(define few (list 0 2 -1 536870911 -536870912 536870912 -536870913 -18446744073709551616 '() #false 'a '(1 . a) (vector 'prim 1) (octets '(0 255 7)) (typed 'a 5)))
(define fewer '(0 -1 536870912 -18446744073709551616 a))
(define large
	(list 4294967295 18446744073709551615 18446744073709551616 (- (expt 2 95) 1) (- (expt 2 96) (expt 2 32)) (- (expt 2 160) 1)))
(define (built-error l) (say (built (octets l))))

(define (main sys)
	(let ((run (runtime (sys-fs sys))))
		(define (end p chunk room) (ends p '() chunk room 0))
		(define (wrong e want got) (error "primitives: differs:" (list e 'wants want 'gets (list (car got) (bytes->string (caddr got))))))
		(define (must e want ok) (let ((got (end (lowered run e) 4096 plenty))) (if (not (ok got)) (wrong e want got))))
		(define (says l) (λ (got) (and (= (car got) 1) (equal? (caddr got) (said l)) (null? (cadr got)))))
		(define fails (λ (got) (and (= (car got) 1) (starts? (string->bytes "error: ") (caddr got)))))
		# E ends as WANT says, where 1 program looks at each part of the value
		(define (check e want)
			(cond
				((eq? want 'error) (must e want fails))
				# `<<` by so much has a result of up to 2^30 octets, so there is only room for what is before it, as with 2^65, which gives up without
				# a result. A small count is no object, and equal constants are 1
				((eq? want 'gives-up)
					(let*
						((all (cadddr (end (lowered run (list (car e) (cadr e) (built (expt 2 65)))) 4096 plenty)))
							(got (end (lowered run e) 4096 (if (or (small? (cadr (caddr e))) (equal? (cadr e) (caddr e))) (- all 1) all))))
						(if (not (and (= (car got) 2) (null? (caddr got)))) (wrong e want got))))
				((eq? (car want) 'says) (must e want (says (cdr want))))
				(else (for-each (λ (p) (must (say (list 'of-list (list 'cons (list 'if p 84 70) ''()))) want (says '(84)))) (probes e (cdr want))))))
		(define (call p as) (check (cons p (map built as)) (model p as)))
		(define number-at (λ (n) (string->number (list-ref (command-line sys) n) 10)))
		(define (mine ps)
			(let loop ((l (map car numbers)) (i 0))
				(cond ((null? l) '()) ((and (= (modulo i (number-at 3)) (number-at 2)) (memq (car l) ps)) (cons (car l) (loop (cdr l) (+ i 1)))) (else (loop (cdr l) (+ i 1))))))
		(define names (mine (map car numbers)))
		(for-each (λ (p) (call p '()) (call p '((1) 2)) (call p '(1 2 3)) (for-each (λ (x) (call p (list x))) values-of-each-kind)) names)
		(for-each
			(λ (p) (for-each (λ (x) (for-each (λ (y) (call p (list x y))) few)) few))
			(mine '(cons eq? + - * quotient remainder = < at type)))
		(for-each
			(λ (p) (for-each (λ (x) (for-each (λ (y) (call p (list x y))) fewer)) fewer))
			(mine '(<< >> band bior bxor)))
		(for-each
			(λ (p) (for-each (λ (x) (for-each (λ (n) (call p (list x n))) '(1 2 28 29 30 31 32 63 64 536870911 -536870912)))
				'(1 5 -6 65535 268435456 -268435457 536870911 -536870912)))
			(mine '(<< >>)))
		(for-each
			(λ (p) (for-each (λ (x) (for-each (λ (y) (call p (list x y))) '(1 -6 255 -357913942 536870910 -536870912))) '(3 -3 178956970 -178956971 536870911 -536870912)))
			(mine '(band bior bxor)))
		(for-each
			(λ (p) (for-each (λ (x) (for-each (λ (y) (call p (list x y))) '(2 -2 1 -1 3 -7 255 -256 16384 -32768 23170 23171 536870911 -536870911 -536870912)))
				'(0 1 2 3 255 256 12345 32767 32768 23170 23171 -23171 536870910 536870911 -1 -2 -16384 -16385 -536870911 -536870912)))
			(mine '(* quotient remainder)))
		# integers of 2 to 5 digits, where an estimate of the quotient is too small, and a carry or a borrow goes through all digits
		(for-each
			(λ (p) (for-each (λ (x) (for-each (λ (y) (call p (list x y)) (call p (list (- 0 x) y)) (call p (list x (- -1 y)))) large)) large))
			(mine '(+ - * quotient remainder = <)))
		# the ops of each bit, where bits.sh tries many more
		(define digits (list 4294967295 18446744073709551616 (- (expt 2 96) (expt 2 32))))
		(for-each
			(λ (p) (for-each (λ (x) (for-each (λ (y) (call p (list x y)) (call p (list (- 0 x) y)) (call p (list x (- -1 y)))) digits)) digits))
			(mine '(band bior bxor)))
		(for-each
			(λ (p) (for-each (λ (x) (for-each (λ (n) (call p (list x n)) (call p (list (- -1 x) n))) '(0 1 31 32 33 64 95 96 97 4294967296))) digits))
			(mine '(<< >>)))
		# lengths around the 8 octets of a word
		(for-each
			(λ (n) (let ((l (map (λ (i) (modulo (+ 250 i) 256)) (iota 0 1 n)))) (call 'of-list (list l)) (call 'error (list (typed 'utf8 (octets l))))))
			'(1 7 8 9 15 16 17 40))
		# short writes, and a buffer of 24 octets
		(let* ((l (map (λ (i) (+ 65 (modulo i 26))) (iota 0 1 100))) (p (lowered run (built-error l))))
			(for-each
				(λ (c) (let ((got (end (car c) (cdr c) plenty))) (if (not ((says l) got)) (wrong 'long l got))))
				(list (cons p 1) (cons p 7) (cons (replaced 65536 24 p) 4096) (cons (replaced 65536 24 p) 5))))
		# more octets than a word can count, with 3 for 2^27 - 1
		(for-each
			(λ (c) (let ((got (end (replaced #x7ffffff 3 (lowered run (built-error (car c)))) 4096 plenty))) (if (not (= (car got) (cdr c))) (wrong 'count c got))))
			'(((65 66 67) . 1) ((65 66 67 68) . 2)))
		# no memory for each object in turn
		(define (each-room e)
			(let* ((p (lowered run e)) (all (end p 4096 plenty)) (new (cadddr all)))
				(for-each
					(λ (room)
						(let ((got (end p 4096 room)))
							(if (not (if (< room new) (and (= (car got) 2) (null? (caddr got))) (equal? got all))) (wrong (list 'room e) room got))))
					(iota 0 1 (+ new 1)))))
		(each-room (built-error '(65 66)))
		(let ((a (- -1 (expt 2 95))) (b (- 5 (expt 2 64))))
			(for-each
				(λ (e) (each-room (say (list 'of-list (list 'cons (list 'if (list '= (cons (car e) (map built (cdr e))) (built (cdr (model (car e) (cdr e))))) 84 70) ''())))))
				(append (map (λ (p) (list p a b)) (mine '(+ - * quotient remainder band bior bxor))) (map (λ (p) (list p a 33)) (mine '(<< >>))))))
		(write-file (sys-fs sys) (str (cadr (command-line sys)) "/text.elf") (elf (lowered run (built-error (string->bytes "λ on Linux")))))
		(debug-print "primitives: " (length names) " on " (length values-of-each-kind) " values: OK")
		0))
