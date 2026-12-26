# Random texts of the language, all closed, whose main writes the octets that `show` makes of a value
(define-library (frontend lisp tests random)
	(import (owl toplevel))
	(export mix random-texts)
	(begin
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
		# the text of a seed: SHOW are the definitions with `show`, INTEGERS the constants to take
		(define (random-texts show integers)
			(define constants (cons (cons 'int (apply quoted integers)) leaves))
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
					((eq? want 'count) (let ((l (cdr (assq want constants)))) (list-ref l (r 2 (length l)))))
					# now and then another type than asked for
					((and (not (eq? want 'any)) (= (r 0 60) 0)) (random (mix s 99) d env 'any))
					((and (eq? want 'any) (< (r 1 4) 3)) (random (mix s 98) d env (list-ref '(int bool list fun bytes typed) (r 2 6))))
					((or (= d 0) (= (r 3 8) 0))
						(if (and (pair? vars) (< 0 (r 1 4))) (list-ref vars (r 2 (length vars)))
							(let ((l (cdr (assq want constants)))) (list-ref l (r 2 (length l))))))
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
			(λ (s)
				(let loop ((names '("f" "g" "i" "h" "l" "x")) (k 0) (env '()) (t show))
					(lets ((q (mix s (+ 1000 k))) (r (modulo (quotient q 4294967296) 5)) (d (+ 1 (modulo (quotient q 1099511627776) 5))))
						(define (lam x s env) (str "(#lambda (" x ") " (random s d (cons x (remove (λ (y) (equal? x y)) env)) 'int) ")"))
						(if (null? names)
							(str t "(define main (typed (#quote op) (cons (#quote write) (cons (list->bytevector (show " (random q 5 env 'any) " (#quote ()))) (#quote ())))))")
							(let ((x (car names)))
								(cond
									((= r 0) (loop (cdr names) (+ k 1) env t))
									# 2 that see each other
									((and (= r 1) (equal? x "f"))
										(let ((e (append '("f" "g") env))) (loop (cddr names) (+ k 1) e (str t "(define f " (lam "i" q e) ")(define g " (lam "j" (mix q 1) e) ")"))))
									((and (< r 4) (eq? (type-of x) 'fun)) (let ((e (cons x env))) (loop (cdr names) (+ k 1) e (str t "(define " x " " (lam "i" q e) ")"))))
									(else (loop (cdr names) (+ k 1) (cons x env) (str t "(define " x " " (random q d env (type-of x)) ")"))))))))))))
