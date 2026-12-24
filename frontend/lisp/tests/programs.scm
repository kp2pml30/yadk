# Programs for lower.scm: every primitive, every error and every way to give up; and random ones
(define-library (frontend lisp tests programs)
	(import (owl toplevel) (only (frontend lisp source eval) calm) (frontend lisp tests cases))
	(export sources ends outside swept refusals elves random-program)
	(begin
		# the forms of diff.scm around an expression, whose `show` has no primitive that always gives up
		(define prelude
			(str
				"(define append (lambda (a b) (if (null? a) b (cons (car a) (append (cdr a) b)))))\n"
				# how often P goes into X, of the sign of S, and what is left
				"(define divide (letrec ((go (lambda (x p s q) (if (if s (< (- 0 p) x) (< x p)) (cons q x) (go (if s (+ x p) (- x p)) p s (+ q 1)))))) go))\n"
				"(define digits (lambda (x s ps begun) (if (null? ps) '() ((lambda (d) ((lambda (r) (if (if begun #f (if (= (car d) 0) (pair? (cdr ps)) #f)) r (cons (+ 48 (car d)) r)))"
				" (digits (cdr d) s (cdr ps) (if begun #t (< 0 (car d)))))) (divide x (car ps) s 0)))))\n"
				"(define number (lambda (x s) (digits x s '(100000000 10000000 1000000 100000 10000 1000 100 10 1) #f)))\n"
				"(define show (letrec ((show (lambda (x) (if (integer? x) (if (< x 0) (cons 45 (number x #t)) (number x #f))"
				" (if (null? x) '(40 41) (if (pair? x) (cons 40 (append (show (car x)) (tail (cdr x))))"
				" (if (symbol? x) '(39) (if (boolean? x) (if x '(35 116) '(35 102)) '(112))))))))"
				" (tail (lambda (x) (if (null? x) '(41) (if (pair? x) (cons 32 (append (show (car x)) (tail (cdr x))))"
				" (append '(32 46 32) (append (show x) '(41)))))))) show))\n"))
		(define (shown e)
			(str prelude "(define main (lambda (sys) ((lambda (t) ((lambda (x) ((lambda (u) 0) (write-stdout sys (show x)))) " e
				")) (lambda (v) ((lambda (u) v) (write-stdout sys (show v)))))))\n"))
		(define (body e) (str "(define main (lambda (sys) " e "))\n"))
		(define (forms l) (foldr (λ (d t) (str (text d) "\n" t)) "" l))
		(define (outer d) (if (and (pair? d) (eq? (car d) 'out)) `(define main (lambda (sys) (if (write sys (cons (add 48 ,(cadr d)) '())) 0 1))) d))

		(define (sources)
			(append (map (λ (c) (shown (text (cadr c)))) (append expressions failures))
				(map (λ (c) (forms (map outer (cddr c)))) programs)
				(map (λ (c) (shown (cadr c))) texts)))

		# (END TEXT): it ends as on the machine, or gives up
		(define least "(- (- 0 536870911) 1)")
		(define ends
			(append
				(map (λ (e) (list 'ended (shown e)))
					(list
						# the ends of the small integers
						"(+ 536870910 1)" least "(- 536870911 0)" (str "(+ " least " 536870911)") "(- 0 536870911)" (str "(eq? " least " " least ")") (str "(< " least " 536870911)")
						(str "(< 536870911 " least ")") "(eq? 536870911 536870911)" "(eq? 536870911 (- 0 1))" "-536870912" "536870911" (str "(= -536870912 " least ")") "(cons (- 0 1) (+ (- 0 1) 1))"
						# eq? on all kinds
						"(eq? 'a 'a)" "(eq? 'a 'b)" "(eq? '() '())" "(eq? #f #f)" "(eq? #t #f)" "(eqv? sys sys)" "(eq? 0 #f)" "(eq? '() #f)" "(eq? 1 'a)" "(eq? 0 car)"
						# predicates on all kinds
						"(cons (null? '()) (cons (null? 0) (cons (null? '(1)) (null? #f))))" "(cons (pair? '(1)) (cons (pair? car) (cons (pair? (lambda () 1)) (pair? \"a\"))))"
						"(cons (integer? -5) (cons (integer? '(1)) (cons (integer? car) (cons (integer? (lambda () 1)) (integer? \"a\")))))"
						"(cons (symbol? 'a) (cons (symbol? 0) (cons (symbol? '(a)) (cons (symbol? car) (symbol? sys)))))"
						"(cons (boolean? #t) (cons (boolean? #f) (cons (boolean? '()) (boolean? sys))))"
						"(cons (procedure? car) (cons (procedure? (lambda (x) x)) (cons (procedure? 'car) (cons (procedure? '(1)) (procedure? \"a\")))))"
						# variables behind groups and arguments, each closure of a group
						"((lambda (a b) (letrec ((f (lambda (x) (cons a (cons x b)))) (g (lambda (y) (f (cons y a))))) ((lambda (c) (cons (g c) (f b))) 3))) 1 2)"
						"(letrec ((f (lambda (n) (if (= n 0) '(f) (g (- n 1))))) (g (lambda (n) (if (= n 0) '(g) (h (- n 1))))) (h (lambda (n) (if (= n 0) '(h) (f (- n 1)))))) (cons (f 7) (g 7)))"
						"(((lambda (x) (lambda (y) (lambda () (cons x y)))) 1) 2)" "((((lambda (x) (lambda (y) (lambda () (cons x y)))) 1) 2))"
						"((lambda (a b c d e f g h) (cons h (cons a (cons g b)))) 1 2 3 4 5 6 7 8)" "(letrec () 5)"))
				(map (λ (e) (list 'ended (body e)))
					'(
						# every error: no procedure, a wrong count, wrong values, the text of `error`
						"(5 1)" "('a)" "(#f)" "('(1) 2)" "(\"a\")" "(sys)" "((lambda (x) x))" "((lambda () 0) 1)" "((lambda (x) x) 1 2)" "(car)" "(car '(1) 2)" "(cons 1)" "(cons 1 2 3)" "(eq? 1)"
						"(+ 1)" "(null?)" "(error)" "(error \"a\" 1)" "(exit sys)" "(exit 0)" "(write-stdout sys)" "(read-stdin sys)" "(null? 1 2)" "(+ 1 2 3)"
						"(car 5)" "(car '())" "(cdr 'a)" "(cdr car)" "(+ 1 'a)" "(+ 'a 1)" "(- '(1) 1)" "(< 1 #f)" "(= 'a 'a)" "(* 'a 1)" "(quotient 1 0)" "(remainder 1 0)" "(quotient 1 'a)"
						"(error 5)" "(error 'a)" "(error '(65))" "(error \"\")" "(error \"no such thing\")" "(exit sys 256)" "(exit sys (- 0 1))" "(exit sys 'a)" "(exit 5 0)" "(exit sys 255)" "(exit sys 1)" "(exit sys 0)"
						"(write-stdout 5 '(65))" "(write-stdout sys 5)" "(write-stdout sys (cons 65 66))" "(write-stdout sys '(256))" "(write-stdout sys '(65 -1))" "(write-stdout sys '(65 a))" "(write-stdout sys '((65)))"
						"(read-stdin 5 1)" "(read-stdin sys 0)" "(read-stdin sys (- 0 1))" "(read-stdin sys 'a)" "0" "1" "'a" "(if (write-stdout sys '(65 66 67)) 0 1)" "(if (write-stdout sys '()) 0 1)"))
				(map (λ (e) (list 'gave-up (body e)))
					'(
						"(+ 536870911 1)" "(+ 536870911 536870911)" "(- (- 0 536870911) 2)" "(- 0 -536870912)" "(* 2 3)" "(quotient 7 2)" "(remainder 7 2)"
						"((lambda (x) (+ 536870911 1)) (write-stdout sys '(65 66)))"))))

		# (END WORLD IN CHUNK FAIL TEXT): the world of eval.scm, and the same for yo-run
		(define (copies n l) (foldr (λ (_ r) (append l r)) '() (iota 0 1 n)))
		(define grow "(define grow (lambda (n l) (if (= n 0) l (grow (- n 1) (cons 65 l)))))\n")
		(define outside
			(list
				(list 'ended '(((65 66 67))) '(65 66 67) 4096 0 (body "(if (write-stdout sys (read-stdin sys 2)) 0 1)"))
				(list 'ended '(((65 66 67))) '(65 66 67) 4096 0 (body "((lambda (a b c) (if (null? c) 0 1)) (write-stdout sys (read-stdin sys 2)) (write-stdout sys (read-stdin sys 9)) (read-stdin sys 1))"))
				(list 'ended '(((0 255 10))) '(0 255 10) 4096 0 (body "(if (write-stdout sys (read-stdin sys 536870911)) 0 1)"))
				(list 'ended '(()) '() 4096 0 (body "(if (null? (read-stdin sys 5)) 0 1)"))
				(list 'ended '((failed)) '(65) 4096 2 (body "(if (read-stdin sys 5) 1 0)"))
				(list 'ended '((failed)) '(65) 4096 2 (body "(car (read-stdin sys 5))"))
				(list 'ended '(() 0) '() 4096 2 (body "(if (write-stdout sys '(65 66)) 1 0)"))
				(list 'ended '(() 1) '() 1 3 (body "(if (write-stdout sys '(65 66)) 1 0)"))
				# short writes, and an error that can't be told
				(list 'ended calm '() 1 0 (body "((lambda (u) (error \"this\")) (write-stdout sys '(65 66 67)))"))
				(list 'ended calm '() 3 0 (body "(error \"this and that\")"))
				# for a buffer of 24 octets: 16, 17 and 18 with the 7 before them, and more
				(list 'ended calm '() 4096 0 (body "(error \"0123456789abcdef\")")) (list 'ended calm '() 4096 0 (body "(error \"0123456789abcdefg\")"))
				(list 'ended calm '() 4096 0 (body "(error \"0123456789abcdefgh\")")) (list 'ended calm '() 4096 0 (body (str "(error \"" (list->string (copies 100 '(66 67))) "\")")))
				(list 'ended calm '() 4096 0 (str grow (body "(if (write-stdout sys (grow 24 '())) 0 1)"))) (list 'ended calm '() 4096 0 (str grow (body "(if (write-stdout sys (grow 25 '(66))) 0 1)")))
				(list 'ended calm '() 7 0 (str grow (body "(if (write-stdout sys (grow 100 '())) 0 1)")))
				(list 'ended (list '() 24) '() 24 3 (str grow (body "(if (write-stdout sys (grow 30 '())) 1 0)")))))

		(define swept
			(list (body "(if (write-stdout sys (cons 65 '(66))) 0 1)") (body "(car 1)")
				(body "(letrec ((f (lambda (x) (if (null? x) (exit sys 0) (g x)))) (g (lambda (y) (f (cdr y))))) (f '(1 \"ab\" a)))")
				(body "((lambda (k) (k (k 5))) (lambda (x) (+ x 1)))")))
		(define refusals (list (body "536870912") (body "-536870913") (body "'(1 (536870912))") (body "340282366920938463463374607431768211456")))

		# as ELFs, in the order of lower.sh: cat, an error with its message, a loop, a give up; as much output as the buffer of the runtime
		# holds, 1 octet more, and several times as much
		(define elves
			(list
				(str "(define cat (lambda (sys l) (if l (if (null? l) 0 (if (write-stdout sys l) (cat sys (read-stdin sys 65536)) 1)) 1)))\n" (body "(cat sys (read-stdin sys 65536))"))
				(body "((lambda (u) (error \"no such thing\")) (write-stdout sys '(65 10)))")
				(shown "((lambda (f) (cons (f 300000 0) (f 5 -5))) (letrec ((go (lambda (n a) (if (= n 0) a (go (- n 1) (+ a 1)))))) go))")
				(body "(+ 536870911 1)")
				(str grow (body "(if (write-stdout sys (grow 65536 '())) 0 1)")) (str grow (body "(if (write-stdout sys (grow 65537 '())) 0 1)"))
				(str grow (body "(if (write-stdout sys (grow 200000 '())) 0 1)"))))

		# -- Random expressions of the kinds that the pushing takes, from integers that stay small
		(define (mix s k) (modulo (+ (* (+ s k 1) 6364136223846793005) 1442695040888963407) 18446744073709551616))
		(define (random s d env)
			(define (r k n) (modulo (quotient (mix s k) 4294967296) n))
			(define (sub k env) (random (mix s (+ 100 k)) (- d 1) env))
			(define (name k) (list-ref '("x" "y" "z" "u" "v") (r k 5)))
			(define (joined l) (foldr (λ (a b) (str a (if (equal? b "") "" " ") b)) "" l))
			(define (call . l) (str "(" (joined l) ")"))
			(define (names k n) (let loop ((n n) (i 0) (l '())) (if (= n 0) l (let ((x (name (+ k i)))) (if (member x l) (loop n (+ i 1) l) (loop (- n 1) (+ i 1) (cons x l)))))))
			(define (lambda-of xs b) (call "lambda" (str "(" (joined xs) ")") b))
			(if (= d 0)
				(if (and (pair? env) (< 0 (r 1 3))) (list-ref env (r 2 (length env))) (list-ref '("0" "1" "-3" "536870911" "#t" "#f" "'()" "'a" "'(1 a (2))" "\"s\"" "car" "(lambda (x) x)") (r 2 12)))
				(case (r 3 11)
					((0 1) (call "if" (sub 0 env) (sub 1 env) (sub 2 env)))
					((2 3) (let ((xs (names 10 (r 4 4)))) (apply call (cons (lambda-of xs (sub 0 (append xs env))) (map (λ (i) (sub i env)) (iota 1 1 (+ 1 (length xs) (if (= (r 5 30) 0) 1 0))))))))
					((4)
						(lets ((l (names 10 3)) (f (car l)) (g (cadr l)) (n (caddr l)) (in (append (list f g) env)) (inner (cons n (filter (λ (x) (not (equal? x n))) in))))
							(call "letrec"
								(call (call f (lambda-of (list n) (call "if" (call "integer?" n) (call "if" (call "<" n "1") (sub 0 inner) (call g (call "-" n "1"))) n)))
									(call g (lambda-of (list n) (call "if" (call "integer?" n) (call "if" (call "<" n "1") (sub 1 inner) (call f (call "-" n "1"))) n))))
								(call f (number->string (r 6 5) 10)))))
					((5) (call "t" (sub 0 env)))
					((6 7) (call (list-ref '("+" "-" "=" "<" "eq?" "eqv?" "cons" "cons" "cons") (r 4 9)) (sub 0 env) (sub 1 env)))
					((8) (call (sub 0 env) (sub 1 env)))
					(else (call (list-ref '("car" "cdr" "null?" "pair?" "integer?" "symbol?" "boolean?" "procedure?") (r 4 8)) (sub 0 env))))))
		(define (random-program seed i) (shown (random (mix seed i) (+ 2 (modulo i 4)) '())))))
