# What the pushing makes of a text does what the text means, by push.scm on 1 side and (frontend lisp source eval) on the other: texts
# by hand and random ones. A text that is no program has to be refused, and a program may be refused only where it is said so
#   pushed.scm SEED COUNT
(import (owl toplevel) (ya sys) (frontend lisp source eval) (only (frontend lisp source reader) program) (frontend lisp tests push))

(define fuel 5000)
(define reads '((65 66 67) failed (0 255)))
(define (main-is e) (str "(define main " e ")"))

# texts that the pushing takes
(define taken
	(list
		(main-is "(typed (#quote pure) (#quote 1))") (main-is "(#quote 1)") (main-is "(typed (#quote pure))") (main-is "(typed (#quote op) (#quote 1))")
		(main-is "(typed (#quote op) (cons (#quote write) (cons (#quote #u8(65 66)) (#quote ()))))")
		(main-is "(typed (#quote op) (cons (#quote read) (cons (#quote 2) (#quote ()))))") (main-is "(typed (#quote op) (cons (#quote read) (cons (#quote 0) (#quote ()))))")
		(main-is "(typed (#quote op) (cons (#quote fail) (cons (#quote \"no\") (#quote ()))))") (main-is "(typed (#quote op) (cons (#quote other) (cons (#quote 2) (#quote ()))))")
		(main-is "(error (#quote \"abc\"))") (main-is "(error (#quote abc))") (main-is "car") (main-is "(#lambda (x) x)")
		# what is read is written, and the end is that of both
		(str "(define bind (#lambda (m f) (typed (#quote bind) (cons m f)))) (define op (#lambda (n x) (typed (#quote op) (cons n (cons x (#quote ()))))))"
			(main-is "(bind (op (#quote read) (#quote 9)) (#lambda (r) (#seq (car r) (op (#quote write) (car (cdr r))))))"))
		(str "(define bind (#lambda (m f) (typed (#quote bind) (cons m f)))) (define op (#lambda (n x) (typed (#quote op) (cons n (cons x (#quote ()))))))"
			(main-is "(bind (op (#quote read) (#quote 2)) (#lambda (a) (bind (op (#quote read) (#quote 2)) (#lambda (b) (bind (op (#quote read) (#quote 2)) (#lambda (c) (typed (#quote pure) (cons a (cons b c)))))))))"))
		# 2 groups, with a value between them that is made once; a group in the place of the value of `main`
		(str "(define even (#lambda (n) (#if (= n (#quote 0)) (#quote #t) (odd (- n (#quote 1)))))) (define odd (#lambda (n) (#if (= n (#quote 0)) (#quote #f) (even (- n (#quote 1))))))"
			"(define a (even (#quote 10))) (define b a) (define f (#lambda (x) (g (cons x a)))) (define g (#lambda (y) (cons b y)))"
			(main-is "(#letrec ((h (#lambda () (f (odd (#quote 3)))))) (typed (#quote pure) (h)))"))
		(main-is "(#letrec () (#quote 5))") (str "(define f (#lambda () main))" (main-is "(#lambda (f) (f))"))
		# `define` and the names of the language are names in an expression
		(str "(define f (#lambda (define values) (define values)))" (main-is "(f (#lambda (car) (cons car car)) (#quote 3))"))
		# all other arguments
		(main-is "(#lambda x x)") (str "(define list (#lambda x x))" (main-is "(list)")) (str "(define list (#lambda x x))" (main-is "(list (list) (#quote 1) list)"))
		(main-is "(#letrec ((f (#lambda x (#if (null? x) f (cdr x))))) (f (f (#quote 1) (#quote 2)) f))")
		(str "(define f (#lambda x (g x x)))(define g (#lambda (x y) (#if (null? (cdr y)) x (f y))))" (main-is "(f (#quote 1) (#quote 2))"))
		(str "(define f (#lambda (x y . r) (cons r (cons x y))))" (main-is "(cons (f (#quote 1) (#quote 2)) (f (#quote 1) (#quote 2) (#quote 3) (#quote 4)))"))
		(str "(define f (#lambda (x y . r) r))" (main-is "(f (#quote 1))"))
		(main-is "(#letrec ((f (#lambda (x . r) (#if (null? r) x (f r))))) (f (#quote 1) (#quote 2)))")
		(main-is "(#quote (1 . 2))") (main-is "((#lambda (x . (y)) (cons y x)) (#quote (1 2 . 3)) . ((#quote #t)))") "(define main . (car))"
		(main-is "(eqv?(#quote a) (#quote a))") (main-is "(#seq (#quote 1) (#seq (cons (#quote 1) (#quote 2)) (#quote 3)))")))
# programs that the pushing doesn't take
(define refused
	(list
		(main-is "values") (main-is "(values (#quote 1))") (main-is "(apply car (#quote ((1))))") (main-is "(call-with-values car cdr)")))
# no programs
(define none
	(list
		"" "main" "(define main 1)" "(define main \"a\")" "(define main (#quote))" "(define main (#quote 1 2))" "(define main)" "(define main main)" "#quote x"
		"(#quote 1)" "(#seq)" "(define f car)" "(define main ())" (main-is "(#foo 1)") (main-is "#if") (main-is "(#seq car)") (main-is "(#if car car)") (main-is "(#lambda (x x) x)")
		(main-is "(#lambda (x . x) x)") (main-is "(#lambda (x . #if) x)") (main-is "(#lambda (x . 1) x)") (main-is "(car . cdr)") (main-is "(#if car car . car)")
		(main-is "(#lambda (#if) car)") (main-is "(#lambda #if car)") (main-is "(#lambda 1 car)") (main-is "(#letrec x car)") (main-is "(#letrec ((f car)) f)") (main-is "(#letrec ((f (#lambda () f)) (f (#lambda () f))) f)") (main-is "(car . cdr)")
		(str (main-is "car") (main-is "cdr")) (str (main-is "car") "(define car cdr)") (str "(define car cdr)" (main-is "car")) (str "(define values cdr)" (main-is "car"))
		(str "(define eqv? (#lambda () car))" (main-is "car")) (str "(define f (#lambda () car)) (define f (#lambda () car))" (main-is "car")) (str "(define #f car)" (main-is "car"))
		(str "(define 5 (#lambda () car))" (main-is "car")) (str "(define (f) (#lambda () car))" (main-is "car"))
		(str "(define f (#lambda () car)) (define 5 (#lambda () car))" (main-is "car")) (str "(define #if (#lambda () car))" (main-is "car"))
		(str "(define #if car)" (main-is "car")) (str "(define a b) (define b car)" (main-is "car")) (str "(define a a)" (main-is "car")) (str (main-is "car") "car")
		(str "(define a (#lambda () b)) (define c car) (define b (#lambda () a))" (main-is "car")) (str "((define a car))" (main-is "car"))))

# -- Random texts, all closed, from an environment of names
(define (mix s k) (modulo (+ (* (+ s k 1) 6364136223846793005) 1442695040888963407) 18446744073709551616))
(define (joined l) (foldr (λ (a b) (if (equal? b "") a (str a " " b))) "" l))
(define (call . l) (str "(" (joined l) ")"))
# the 1st letter of a name says of which type its value should be: `fun` is from integers to integers, `list` a list of anything
(define pool '("i" "j" "k" "b" "l" "m" "f" "g" "x" "define" "car" "octets"))
(define (type-of x)
	(case (string-ref x 0) ((#\i #\j #\k) 'int) ((#\b) 'bool) ((#\l #\m) 'list) ((#\f #\g #\h) 'fun) ((#\o) 'bytes) (else 'any)))
(define (quoted . l) (map (λ (d) (call "#quote" d)) l))
(define leaves
	(list
		(cons 'int (quoted "0" "1" "-1" "2" "3" "10" "536870911" "536870912" "-536870912" "-340282366920938463463374607431768211457"))
		(cons 'bool (quoted "#t" "#f"))
		(cons 'list (quoted "()" "(1 2)" "(3)" "(0 (1) a #t)" "((#if x) \"s\")"))
		(cons 'fun '("(#lambda (i) i)" "(#lambda (j) (+ j (#quote 1)))" "bytevector-length"))
		(cons 'bytes (quoted "#u8()" "#u8(1 255)"))
		(cons 'typed (quoted "\"s\"" "\"\""))
		# always a constant, as no value has room for a shift by a large one
		(cons 'count (quoted "0" "1" "2" "5" "29" "30" "31" "32" "64" "70" "-1"))
		(cons 'name (quoted "a" "pure" "op")) (cons 'octet (quoted "0" "1" "255")) (cons 'octets (quoted "()" "(0 255)" "(1 2 3)"))
		(cons 'any (cons "car" (quoted "a" "write" "(1 a (2))")))))
# (NAME RESULT ARGUMENT ...)
(define primitives
	'(("cons" list any list) ("cons" any any any) ("cdr" list list) ("car" any list) ("null?" bool list) ("pair?" bool any) ("eq?" bool any any)
		("eqv?" bool int int) ("+" int int int) ("-" int int int) ("*" int int int) ("quotient" int int int) ("remainder" int int int) ("=" bool int int)
		("<" bool int int) ("integer?" bool any) ("symbol?" bool any) ("boolean?" bool any) ("procedure?" bool any) ("bytevector?" bool any)
		("list->bytevector" bytes octets) ("cons" octets octet octets) ("bytevector-length" int bytes) ("bytevector-u8-ref" int bytes octet)
		("typed?" bool any) ("typed" typed name any)
		("type-name" any typed) ("inner" any typed)
		("<<" int int count) (">>" int int count) ("band" int int int) ("bior" int int int) ("bxor" int int int)))
(define (random s d env want)
	(define (r k n) (modulo (quotient (mix s k) 4294967296) n))
	(define (sub k env want) (random (mix s (+ 100 k)) (- d 1) env want))
	(define (subs env wants) (zip (λ (i want) (sub i env want)) (iota 1 1 (+ 1 (length wants))) wants))
	(define (names k n from)
		(let loop ((n n) (i 0) (l '()))
			(if (= n 0) l (let ((x (list-ref from (r (+ k i) (length from))))) (if (member x l) (loop n (+ i 1) l) (loop (- n 1) (+ i 1) (cons x l)))))))
	(define (bound xs env) (append xs (filter (λ (x) (not (member x xs))) env)))
	(define vars (filter (λ (x) (eq? (type-of x) want)) env))
	(cond
		((eq? want 'count) (let ((l (cdr (assq want leaves)))) (list-ref l (r 2 (length l)))))
		# now and then another type than asked for
		((and (not (eq? want 'any)) (= (r 0 60) 0)) (random (mix s 99) d env 'any))
		((and (eq? want 'any) (< (r 1 4) 3)) (random (mix s 98) d env (list-ref '(int bool list fun bytes typed) (r 2 6))))
		((or (= d 0) (= (r 3 8) 0))
			(if (and (pair? vars) (< 0 (r 1 4))) (list-ref vars (r 2 (length vars)))
				(let ((l (cdr (assq want leaves)))) (list-ref l (r 2 (length l))))))
		(else
			(case (r 4 10)
				((0) (call "#if" (sub 0 env 'bool) (sub 1 env want) (sub 2 env want)))
				((1) (call "#seq" (sub 0 env 'any) (sub 1 env want)))
				((2 3)
					(let ((xs (names 10 (r 5 4) pool)))
						(apply call
							(cons (call "#lambda" (call (joined xs)) (sub 0 (bound xs env) want))
								(subs env (append (map type-of xs) (if (= (r 6 40) 0) '(any) '())))))))
				# the functions see each other, and few of them end when they call
				((4)
					(lets ((fs (names 10 (r 5 4) '("f" "g" "h"))) (in (bound fs env)))
						(call "#letrec"
							(call (joined (zip (λ (i f) (let ((x (car (names (+ 30 (* 10 i)) 1 '("i" "j"))))) (call f (call "#lambda" (call x) (sub (+ i 20) (bound (list x) in) 'int))))) (iota 0 1 (length fs)) fs)))
							(sub 1 in want))))
				(else
					(cond
						((and (eq? want 'fun) (< 0 (r 5 6))) (let ((x (car (names 10 1 '("i" "j"))))) (call "#lambda" (call x) (sub 0 (bound (list x) env) 'int))))
						((and (eq? want 'int) (< (r 5 4) 1)) (call (sub 0 env 'fun) (sub 1 env 'int)))
						(else
							(let ((l (filter (λ (p) (eq? (cadr p) want)) primitives)))
								(if (null? l) (sub 0 env want)
									(let ((p (list-ref l (r 6 (length l))))) (apply call (cons (car p) (subs env (cddr p))))))))))))))
# main writes the octets that `show` makes of a value
(define show
	(str "(define num (#lambda (n l) (#if (= n (#quote 0)) (cons (#quote 10) l) (num (quotient n (#quote 256)) (cons (remainder n (#quote 256)) l)))))"
		"(define show (#lambda (x l) (#if (integer? x) (#if (< x (#quote 0)) (cons (#quote 45) (num (- (#quote 0) x) l)) (cons (#quote 43) (num x l)))"
		" (#if (pair? x) (cons (#quote 40) (show (car x) (show (cdr x) l))) (#if (null? x) (cons (#quote 41) l) (#if (eq? x (#quote #t)) (cons (#quote 116) l)"
		" (#if (eq? x (#quote #f)) (cons (#quote 102) l) (#if (eq? x (#quote a)) (cons (#quote 97) l) (#if (symbol? x) (cons (#quote 39) l)"
		" (#if (bytevector? x) (cons (#quote 35) (num (bytevector-length x) l)) (#if (typed? x) (cons (#quote 58) (show (type-name x) (show (inner x) l)))"
		" (#if (procedure? x) (cons (#quote 112) l) (error (#quote \"what is it\"))))))))))))))"))
(define (random-text s)
	(let loop ((names '("f" "g" "i" "h" "l" "x")) (k 0) (env '()) (t show))
		(lets ((q (mix s (+ 1000 k))) (r (modulo (quotient q 4294967296) 5)) (d (+ 1 (modulo (quotient q 1099511627776) 5))))
			(define (lam x s env) (str "(#lambda (" x ") " (random s d (cons x (remove (λ (y) (equal? x y)) env)) 'int) ")"))
			(if (null? names)
				(str t (main-is (str "(typed (#quote op) (cons (#quote write) (cons (list->bytevector (show " (random q 5 env 'any) " (#quote ()))) (#quote ()))))")))
				(let ((x (car names)))
					(cond
						((= r 0) (loop (cdr names) (+ k 1) env t))
						# 2 that see each other
						((and (= r 1) (equal? x "f"))
							(let ((e (append '("f" "g") env))) (loop (cddr names) (+ k 1) e (str t "(define f " (lam "i" q e) ")(define g " (lam "j" (mix q 1) e) ")"))))
						((and (< r 4) (eq? (type-of x) 'fun)) (let ((e (cons x env))) (loop (cdr names) (+ k 1) e (str t "(define " x " " (lam "i" q e) ")"))))
						(else (loop (cdr names) (+ k 1) (cons x env) (str t "(define " x " " (random q d env (type-of x)) ")")))))))))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (seed (string->number (car args) 10)) (count (string->number (cadr args) 10)) (pushed (pusher (sys-fs sys))))
		(define (octets t) (string->bytes t))
		# how both end: an error's place is a state of 1 machine
		(define (end r) (list (caar r) (cadr r)))
		(define (check t)
			(lets ((e (program (octets t))) (blocks (pushed (octets t))))
				(cond
					((eq? (car e) 'no) (if blocks (error "pushed, but no program:" t) 'none))
					((not blocks) 'refused)
					(else
						(lets ((world (cons reads '(3 1))) (a (run (start e) world fuel)) (b (run-pushed blocks world fuel)))
							(cond
								((or (eq? (caar a) 'fuel) (eq? (caar b) 'fuel)) 'fuel)
								((equal? (end a) (end b)) (caar a))
								(else (error "differs:" (list t 'machine a 'pushed b)))))))))
		(define (must l . ks) (for-each (λ (t) (let ((k (check t))) (if (not (memq k ks)) (error "not as said:" (list t k))))) l))
		(must taken 'ended 'error)
		(must refused 'refused)
		(must none 'none)
		# `mix` adds its arguments, so that seeds side by side would have the same programs
		(let ((ends (map (λ (i) (lets ((t (random-text (mix (mix seed 0) i))) (k (check t))) (if (memq k '(none refused)) (error "refused:" t) k))) (iota 0 1 count))))
			(write-stdout sys
				(str "pushed: " (length taken) " + " count " texts do what they mean, of the random ones "
					(foldr (λ (k s) (str (length (filter (λ (e) (eq? e k)) ends)) " " k (if (equal? s "") "" ", ") s)) "" '(ended error fuel)) "; "
					(length refused) " refused, " (length none) " no programs\n")))
		0))
