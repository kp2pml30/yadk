# The rows of primitives.mm0, as (frontend lisp source eval) has them, against ya-lisp: each primitive on all values and pairs of
# values of a pool and on random integers, where both have the same meaning, then by hand what ya-lisp has not. The calls without a
# row go to DIR/N.scm, for calls.sh to see that each is an error of ya-lisp too
#   calls.scm DIR SEED COUNT
(import (owl toplevel) (frontend lisp source eval))

(define numbers
	(list 0 1 -1 2 3 -3 7 -7 10 255 256 16777215 16777216 -16777216 536870911 536870912 -536870912 -536870913 4294967296 -4294967297
		18446744073709551616 340282366920938463463374607431768211455 -340282366920938463463374607431768211456))
(define others
	(list '() #true #false 'a 'b 'abc '(1 . 2) '(1 2 3) '(1 2 . 3) '(0 255) '(256) '(-1) '(a) '((1) 2) '(#true) (bytevector) (bytevector 0)
		(bytevector 1 2 255) (list->bytevector (map (λ (i) (modulo i 256)) (iota 0 1 300))) car cons))
(define pool (append numbers others))

# the value of machine.mm0 that V is, a primitive of `table` for a procedure
(define (value v)
	(cond
		((null? v) '(0 . 0))
		((eq? v #true) '(7 . 0))
		((eq? v #false) '(1 . 0))
		((integer? v) (if (< v 0) (cons 9 (- -1 v)) (cons 8 v)))
		((pair? v) (ilist 2 (value (car v)) (value (cdr v))))
		((symbol? v) (name (symbol->string v)))
		((bytevector? v) (ilist 4 'seq (bytevector->list v)))
		((eq? v car) '(6 . 1))
		((eq? v cons) '(6 . 0))
		(else (error "no value of the language:" v))))
# the arguments of `put`
(define (part f p s) (list (value f) (value p) s))
(define (list-value l)(foldr (λ (v l) (ilist 2 v l)) '(0 . 0) l))

# (NUMBER NAME F AGREE?): on the arguments for which AGREE? says so ya-lisp's F has to give what the row gives
(define (always . _) #true)
# `eq?` of ya-lisp compares places, so that small numbers and what is shared are left to `eqv?`; of others the row says #f
(define (compared x y) (if (integer? x) (<= -536870912 x 536870911) (not (or (pair? x) (bytevector? x) (procedure? x)))))
# the ops of bits of ya-lisp have no negative operands, and there `>>` rounds to 0
(define (natural? x y) (and (<= 0 x) (<= 0 y)))
(define unary
	(list
		(list 1 "car" car always) (list 2 "cdr" cdr always) (list 3 "null?" null? always) (list 4 "pair?" pair? always)
		(list 13 "integer?" integer? always) (list 14 "symbol?" symbol? always) (list 15 "boolean?" boolean? always)
		(list 16 "procedure?" procedure? always) (list 17 "bytevector?" bytevector? always) (list 18 "list->bytevector" list->bytevector always)
		(list 19 "bytevector-length" bytevector-length always)))
(define binary
	(list
		(list 0 "cons" cons always) (list 5 "eqv?" eqv? compared) (list 6 "+" + always) (list 7 "-" - always) (list 8 "*" * always)
		(list 9 "quotient" quotient always) (list 10 "remainder" remainder always) (list 11 "=" = always) (list 12 "<" < always)
		(list 20 "bytevector-u8-ref" bytevector-u8-ref always) (list 28 "band" band natural?) (list 29 "bior" bior natural?) (list 30 "bxor" bxor natural?)))
# on a pool of its own, as `<<` by a large count has no room for its value
(define shifts (list (list 26 "<<" << always) (list 27 ">>" >> natural?)))
(define counts '(0 1 2 23 24 25 29 30 32 48 100 -1 a ()))

(define (check row as)
	(let ((r (primitive (car row) (map value as))))
		(cond
			((not r) 'none)
			((not (apply (cadddr row) as)) 'left)
			(else
				(let ((want (cons 0 (one (value (apply (caddr row) as))))))
					(if (equal? r want) 'same (error "ya-lisp gives another value:" (list (cadr row) as 'row r 'ya-lisp want))))))))

# -- By hand: what the rows and the operations give, and programs of the machine
(define utf8 (name "utf8"))
(define (text s) (ilist 11 utf8 4 'seq (string->list s)))
(define (typed n x) (ilist 11 n x))
(define abc (value (bytevector 97 98 99)))
(define (gives-value v) (cons 0 (one v)))
(define yes '(7 . 0))
(define no '(1 . 0))
(define (ok v) (one (list-value (list (name "Ok") v))))
(define err-io (one (list-value (list (name "Err") (name "io")))))
(define rows
	(list
		(list (primitive 21 (list (typed 'n 1))) (gives-value yes))
		(list (primitive 21 (list abc)) (gives-value no))
		(list (primitive 22 (list (name "a") abc)) (gives-value (typed (name "a") abc)))
		(list (primitive 22 (list abc (name "a"))) #false)
		(list (primitive 23 (list (typed (name "a") abc))) (gives-value (name "a")))
		(list (primitive 24 (list (typed (name "a") abc))) (gives-value abc))
		(list (primitive 23 (list abc)) #false)
		(list (primitive 24 (list '(0 . 0))) #false)
		(list (primitive 25 (list (text "abc"))) '((1 seq 97 98 99) . 0))
		(list (primitive 25 (list abc)) #false)
		(list (primitive 25 (list (typed (name "a") abc))) #false)
		# a text is no octets, and nothing else either
		(list (primitive 17 (list (text "abc"))) (gives-value no))
		(list (primitive 19 (list (text "abc"))) #false)
		# `eq?` says #f of all but the small values, also of a value and itself
		(list (primitive 5 (list abc abc)) (gives-value no))
		(list (primitive 5 (list (value '(1)) (value '(1)))) (gives-value no))
		(list (primitive 5 (list '(6 . 1) '(6 . 1))) (gives-value no))
		(list (primitive 5 (list (value 536870911) (value 536870911))) (gives-value yes))
		(list (primitive 5 (list (value 536870912) (value 536870912))) (gives-value no))
		(list (primitive 5 (list (value -536870912) (value -536870912))) (gives-value yes))
		(list (primitive 5 (list (value -536870913) (value -536870913))) (gives-value no))
		# a wrong number of arguments, a list that has another end, a primitive that is not there
		(list (primitive 1 '()) #false) (list (primitive 1 (list yes yes)) #false) (list (primitive 0 (list yes)) #false)
		(list (primitive 6 (list (value 1) (value 2) (value 3))) #false) (list (primitive 1 #false) #false) (list (primitive 31 (list yes)) #false)
		# a shift rounds down and has a count from 0 on; each negative integer has 1 bits without end
		(list (primitive 26 (list (value -3) (value 2))) (gives-value (value -12))) (list (primitive 26 (list (value 1) (value -1))) #false)
		(list (primitive 27 (list (value -7) (value 1))) (gives-value (value -4))) (list (primitive 27 (list (value 1) (value -1))) #false)
		(list (primitive 28 (list (value -3) (value 6))) (gives-value (value 4))) (list (primitive 29 (list (value -3) (value 6))) (gives-value (value -1)))
		(list (primitive 30 (list (value -3) (value 6))) (gives-value (value -5))) (list (primitive 28 (list yes (value 1))) #false)
		(list (operation (name "write") (list abc) calm) (cons '(2 (seq 97 98 99) seq 97 98 99) (ok '(0 . 0))))
		(list (operation (name "write") (list abc) '(() 1)) (cons '(2 (seq 97 98 99) seq 97) err-io))
		(list (operation (name "write") (list (text "abc")) calm) #false)
		(list (operation (name "read") (list (value 2)) '(((97 98 99)))) (cons '(3 seq 97 98) (ok (value (bytevector 97 98)))))
		(list (operation (name "read") (list (value 2)) calm) (cons '(3 seq) (ok (value (bytevector)))))
		(list (operation (name "read") (list (value 2)) '((failed))) (cons '(5 . 0) err-io))
		(list (operation (name "read") (list (value 0)) calm) #false)
		(list (operation (name "fail") (list (text "abc")) calm) '((1 seq 97 98 99) . 0))
		(list (operation (name "stop") (list abc) calm) #false)
		(list (cdr (operation (name "put") (part 2 1 abc) calm)) (ok (value 2)))
		(list (cdr (operation (name "put") (part 1 0 abc) '(() 1))) (ok (value 1)))
		(list (cdr (operation (name "put") (part 0 2 abc) '(() 0))) err-io)
		(list (put-of (car (operation (name "put") (part 2 1 abc) '(() 1)))) '(2 98))
		(list (operation (name "put") (part 3 0 abc) calm) #false)
		(list (operation (name "put") (part 1 3 abc) calm) #false)
		(list (operation (name "put") (part 1 0 (text "abc")) calm) #false)
		(list (operation (name "put") (list abc) calm) #false)
		(list (operation (name "put") (append (part 1 0 abc) (list abc)) calm) #false)
		(list (operation (name "exit") (list (value 0)) calm) '((7 . 0) . 0))
		(list (operation (name "exit") (list (value 125)) calm) '((7 . 125) . 0))
		(list (operation (name "exit") (list (value 126)) calm) #false)
		(list (operation (name "exit") (list (value 2)) calm) #false)
		(list (operation (name "exit") (list (value -1)) calm) #false)))

# Core expressions of what is written here: `(#quote VALUE)`, VALUE as in machine.mm0, a symbol for a name, a number for a primitive
(define (core e)
	(cond
		((number? e) (ilist 1 6 e))
		((symbol? e) (cons 0 e))
		((eq? (car e) 'val) (cons 1 (cadr e)))
		((eq? (car e) 'seq) (ilist 8 (core (cadr e)) (core (caddr e))))
		((eq? (car e) 'fn) (ilist 2 (foldr (λ (x q) (ilist 2 x q)) '(0 . 0) (cadr e)) (core (caddr e))))
		(else (cons 5 (foldr (λ (a l) (ilist 7 (core a) l)) '(6 . 0) e)))))
(define (pure e) (list 22 (list 'val (name "pure")) e))
(define (bind m f) (list 22 (list 'val (name "bind")) (list 0 m f)))
(define (op n . as) (list 22 (list 'val (name "op")) (list 0 (list 'val (name n)) (list 'val (list-value as)))))
(define (runs e world) (run (start (core e)) world 1000))
(define done '((ended) ((0 . 0))))
(define programs
	(list
		(list (runs (pure (list 'val abc)) calm) done)
		(list (runs (bind (op "write" abc) (list 'fn '(x) (pure 'x))) calm) '((ended) ((0 . 0) (2 (seq 97 98 99) seq 97 98 99))))
		# reads up to 2 octets, then writes what came
		(list (runs (bind (op "read" (value 2)) (list 'fn '(x) (list 22 (list 'val (name "op")) (list 0 (list 'val (name "write")) (list 2 'x))))) '(((97 98 99))))
			'((ended) ((0 . 0) (2 (seq 97 98) seq 97 98) (3 seq 97 98))))
		# the 1st action of a `bind` within a `bind` comes first
		(list (runs (bind (bind (op "write" (value (bytevector 1))) (list 'fn '(x) (op "write" (value (bytevector 2))))) (list 'fn '(x) (op "write" (value (bytevector 3))))) calm)
			'((ended) ((0 . 0) (2 (seq 3) seq 3) (2 (seq 2) seq 2) (2 (seq 1) seq 1))))
		(list (runs (bind (op "fail" (text "no")) (list 'fn '(x) (pure 'x))) calm) '((ended) ((1 seq 110 111))))
		# an action that nothing runs does nothing
		(list (runs (list 'seq (op "write" abc) (pure (list 'val abc))) calm) done)
		(list (runs (list 'seq (list 25 (list 'val (text "no"))) (pure (list 'val abc))) calm) '((ended) ((1 seq 110 111))))
		(list (caar (runs (list 'val abc) calm)) 'error)
		(list (caar (runs (op "stop" abc) calm)) 'error)
		(list (caar (runs (bind (pure (list 'val abc)) (list 'val abc)) calm)) 'error)
		(list (gives (core (list 'seq (list 'val yes) (list 6 (list 'val (value 1)) (list 'val (value 2))))) 100) (value 3))
		(list (gives (core (list (list 'fn '(x x) 'x) (list 'val yes) (list 'val no))) 100) no)
		(list (gives (core (list 1 (list 'val yes))) 100) #false)))

(define (mix s k) (modulo (+ (* (+ s k 1) 6364136223846793005) 1442695040888963407) 18446744073709551616))
# an integer of up to 128 bits with a sign
(define (random-integer s)
	(let ((n (quotient (* (mix s 1) (mix s 2)) (expt 2 (modulo (quotient (mix s 3) 65536) 129))))) (if (= 0 (modulo (quotient (mix s 4) 65536) 2)) n (- 0 n))))

(define (count x l) (length (filter (λ (y) (eq? x y)) l)))
(define (quoted v)
	(cond ((procedure? v) (if (eq? v car) "car" "cons")) ((bytevector? v) (str "(bytevector" (foldr (λ (b t) (str " " b t)) ")" (bytevector->list v)))) (else (str "'" v))))
# ya-lisp has a value for these calls without a row: `=` and `<` of what is no integer, 0 times anything, an integer + a pair that
# starts with an integer, the length of what is no bytevector, an octet of a bytevector at what is no index of it
(define (lenient? n as)
	(let ((integer-first? (λ (x) (and (pair? x) (integer? (car x))))))
		(case n
			((6) (or (and (integer? (car as)) (integer-first? (cadr as))) (and (integer-first? (car as)) (integer? (cadr as)))))
			((8) (memv 0 as))
			((11 12 19) #true)
			((20) (bytevector? (car as)))
			((26) (eqv? 0 (car as)))
			(else #false))))
(define (each-pair rows xs ys) (foldr append '() (map (λ (row) (foldr append '() (map (λ (x) (map (λ (y) (cons row (list x y))) ys)) xs))) rows)))
(define (main sys)
	(lets
		# `mix` adds its arguments, so that seeds side by side would have the same integers
		((args (cdr (command-line sys))) (dir (car args)) (seed (mix (string->number (cadr args) 10) 0)) (n (string->number (caddr args) 10)) (fs (sys-fs sys))
			(wrong (remove (λ (c) (equal? (car c) (cadr c))) (append rows programs)))
			(calls
				(append (foldr append '() (map (λ (row) (map (λ (x) (cons row (list x))) pool)) unary))
					(each-pair binary pool pool) (each-pair shifts pool counts)
					(foldr append '()
						(map (λ (i) (let ((as (list (random-integer (mix seed (* 2 i))) (random-integer (mix seed (+ 1 (* 2 i))))))) (map (λ (row) (cons row as)) binary)))
							(iota 0 1 n)))))
			(results (map (λ (c) (check (car c) (cdr c))) calls))
			# of the calls without a row those of a few values, 1 of each kind
			(few (list 0 7 340282366920938463463374607431768211455 '() 'a #false '(1 2 . 3) '(256) (bytevector 1 2 255) car))
			(none (filter (λ (c) (and (all (λ (x) (or (memq x few) (memv x '(-1)))) (cdr c)) (eq? 'none (check (car c) (cdr c))) (not (lenient? (car (car c)) (cdr c)))))
					(append (foldr append '() (map (λ (row) (map (λ (x) (cons row (list x))) few)) unary))
						(each-pair binary few few) (each-pair shifts few '(7 -1 a ()))))))
		(if (pair? wrong) (error "not as by hand:" (car wrong)))
		(fold
			(λ (i c)
				(let ((text (str "(define (main sys) (" (cadr (car c)) (foldr (λ (x t) (str " " (quoted x) t)) ")" (cdr c)) " 0)\n")))
					(if (not (write-file-string fs (str dir "/" i ".scm") text)) (error "cannot write" dir)))
				(+ i 1))
			0 none)
		(debug-print (str (count 'same results) " calls give what ya-lisp gives, " (count 'left results) " have no counterpart in it, " (count 'none results)
				" have no row, " (length none) " of them for ya-lisp; " (length rows) " rows and " (length programs) " programs by hand"))
		0))
