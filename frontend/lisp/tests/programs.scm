# Texts for lower.scm: what a program is made of, every error and every way to give up; and random ones
(define-library (frontend lisp tests programs)
	(import (owl toplevel) (only (frontend lisp source eval) calm) (only (frontend lisp tests random) mix random-texts))
	(export ends outside swept elves random-program)
	(begin
		# -- The texts are written as data: `lambda` is `#lambda`, a constant other than a symbol needs no quote, and `#(N ...)` are octets

		(define (joined l) (foldr (λ (a b) (if (equal? b "") a (str a " " b))) "" l))
		(define (datum d)
			(cond
				((eq? d #true) "#t") ((eq? d #false) "#f") ((null? d) "()") ((symbol? d) (str d))
				((vector? d) (str "#u8(" (joined (map str (vector->list d))) ")"))
				((pair? d)
					(let loop ((l (cdr d)) (t (str "(" (datum (car d)))))
						(if (null? l) (str t ")") (loop (cdr l) (str t " " (datum (car l)))))))
				(else (str* d))))
		(define (text e)
			(cond
				((symbol? e) (str e))
				((not (pair? e)) (str "(#quote " (datum e) ")"))
				(else
					(case (car e)
						((quote) (str "(#quote " (datum (cadr e)) ")"))
						((lambda) (str "(#lambda " (datum (cadr e)) " " (text (caddr e)) ")"))
						((letrec) (str "(#letrec (" (joined (map (λ (b) (str "(" (car b) " " (text (cadr b)) ")")) (cadr e))) ") " (text (caddr e)) ")"))
						((if) (str "(#if " (joined (map text (cdr e))) ")"))
						((seq) (str "(#seq " (joined (map text (cdr e))) ")"))
						(else (str "(" (joined (map text e)) ")"))))))
		(define (forms l) (foldr (λ (d t) (str "(define " (car d) " " (text (cadr d)) ")\n" t)) "" l))

		(define actions
			'((pure (lambda (x) (typed 'pure x)))
				(bind (lambda (m f) (typed 'bind (cons m f))))
				(op (lambda (n x) (typed 'op (cons n (cons x '())))))
				(put (lambda (f p s) (typed 'op (cons 'put (cons f (cons p (cons s '())))))))
				(then (lambda (m next) (bind m (lambda (r) next))))
				(send (lambda (l) (op 'write (list->bytevector l))))
				(grow (lambda (n l) (if (= n 0) l (grow (- n 1) (cons 65 l)))))))
		(define (program e) (forms (append actions (list (list 'main e)))))
		# `show` writes a value as octets, an integer with 9 digits: how often each power of 10 goes into it
		(define shows
			'((powers '(100000000 10000000 1000000 100000 10000 1000 100 10 1))
				(divide (lambda (x p s q) (if (if s (< (- 0 p) x) (< x p)) (cons q x) (divide (if s (+ x p) (- x p)) p s (+ q 1)))))
				(digits (lambda (x ps s l) (if (null? ps) l ((lambda (d) (cons (+ 48 (car d)) (digits (cdr d) (cdr ps) s l))) (divide x (car ps) s 0)))))
				(show
					(lambda (x l)
						(if (integer? x) (if (< x 0) (cons 45 (digits x powers #t l)) (digits x powers #f l))
							(if (pair? x) (cons 40 (show (car x) (show (cdr x) l)))
								(if (null? x) (cons 41 l)
									(if (eq? x #t) (cons 116 l)
										(if (eq? x #f) (cons 102 l)
											(if (eq? x 'a) (cons 97 l)
												(if (symbol? x) (cons 39 l)
													(if (bytevector? x) (cons 35 (show-octets x 0 l))
														(if (typed? x) (cons 58 (show (type-name x) (show (inner x) l)))
															(if (procedure? x) (cons 112 l) (error "what is it")))))))))))))
				(show-octets (lambda (x i l) (if (= i (bytevector-length x)) l (show (bytevector-u8-ref x i) (show-octets x (+ i 1) l)))))))
		(define (shown e) (forms (append shows (append actions `((main (send (show ,e '()))))))))

		# (END TEXT): it ends as on the machine, or gives up
		(define least '(- (- 0 536870911) 1))
		(define ends
			(append
				(map (λ (e) (list 'ended (shown e)))
					(append
						`((+ 536870910 1) ,least (- 536870911 0) (+ ,least 536870911) (- 0 536870911) (eq? ,least ,least) (< ,least 536870911)
							(< 536870911 ,least) (eq? 536870911 536870911) (eq? 536870911 (- 0 1)) (= -536870912 ,least) (cons (- 0 1) (+ (- 0 1) 1)))
						'(5 0 -1 -536870912 536870911 () #t #f 'a 'b "a b" "" #() #(0 255 1 2 3 4 5 6 7) (cons 1 (cons 2 3)) '(1 (2 b) "s" #(7)) '(quote a) car (lambda () 1)
							(cons (quotient 7 2) (cons (remainder 7 2) (cons (quotient 6 2) (remainder 6 2)))) (cons (quotient 536870911 2) (remainder 536870911 2))
							(cons (quotient 12345 256) (cons (remainder 12345 256) (cons (quotient 255 256) (remainder 256 256)))) (cons (quotient 536870911 256) (remainder 536870911 256))
							(cons (* 2 3) (cons (* -32768 16384) (* -3 -5))) (cons (quotient -7 2) (cons (remainder -7 2) (cons (quotient 7 -2) (remainder 7 -2)))) (cons (quotient -7 -2) (remainder -7 -2))
							(cons (<< 67108863 3) (cons (<< -1 29) (<< 0 536870911))) (cons (>> 536870911 28) (cons (>> -536870912 29) (>> 536870911 30))) (cons (>> -7 1) (>> -5 536870911))
							(cons (band -3 6) (cons (bior -536870912 536870911) (bxor -1 536870911))) (cons (band -536870912 -1) (cons (bior 5 -8) (bxor -7 -9)))
							# only false is false
							(if 0 1 2) (if '() 1 2) (if #f 1 2) (if 'false 1 2) (if car 1 2) (if "" 1 2) (if #() 1 2) (seq 1 2) (seq (cons 1 2) (seq car 3))
							# eq? is true of small integers, symbols, () and the 2 truths
							(eq? 'a 'a) (eq? 'a 'b) (eq? '() '()) (eq? #f #f) (eq? #t #f) (eq? 0 #f) (eq? '() #f) (eq? 1 'a) (eq? 0 car) (eq? car car) (eq? "a" "a") (eq? #() #())
							((lambda (x) (eq? x x)) (cons 1 2)) ((lambda (x) (eq? x x)) (lambda () 1)) ((lambda (x) (eq? x x)) #(1)) (eqv? 5 5) (eqv? 5 'a)
							# predicates
							(cons (null? '()) (cons (null? 0) (cons (null? '(1)) (cons (null? #f) (null? #())))))
							(cons (pair? '(1)) (cons (pair? car) (cons (pair? (lambda () 1)) (cons (pair? "a") (pair? #(1))))))
							(cons (integer? -5) (cons (integer? '(1)) (cons (integer? car) (cons (integer? (lambda () 1)) (integer? "a")))))
							(cons (symbol? 'a) (cons (symbol? 0) (cons (symbol? '(a)) (cons (symbol? car) (symbol? "a")))))
							(cons (boolean? #t) (cons (boolean? #f) (cons (boolean? '()) (boolean? 1))))
							(cons (procedure? car) (cons (procedure? (lambda (x) x)) (cons (procedure? 'car) (cons (procedure? '(1)) (procedure? "a")))))
							(cons (bytevector? #()) (cons (bytevector? "a") (bytevector? '(1)))) (cons (typed? "a") (cons (typed? (pure 1)) (typed? #(1))))
							# octets and typed values
							(list->bytevector '()) (list->bytevector '(0 255 7)) (bytevector-length "") (bytevector-length (inner "abcdefghi")) (bytevector-u8-ref #(1 2 3) 2)
							(type-name "a") (inner "ab") (typed 'a (typed 'b car)) (inner (typed 'a 5))
							# variables behind groups and arguments, each closure of a group
							((lambda (a b) (letrec ((f (lambda (x) (cons a (cons x b)))) (g (lambda (y) (f (cons y a))))) ((lambda (c) (cons (g c) (f b))) 3))) 1 2)
							(letrec ((f (lambda (n) (if (= n 0) '(f) (g (- n 1))))) (g (lambda (n) (if (= n 0) '(g) (h (- n 1))))) (h (lambda (n) (if (= n 0) '(h) (f (- n 1)))))) (cons (f 7) (g 7)))
							(((lambda (x) (lambda (y) (lambda () (cons x y)))) 1) 2) ((((lambda (x) (lambda (y) (lambda () (cons x y)))) 1) 2))
							((lambda r r)) ((lambda r r) 1) ((lambda r (cons r (cdr r))) 1 2 3) ((lambda (x) ((lambda r (cons x r)) x x)) 7) (procedure? (lambda r r))
							(letrec ((all (lambda r (if (null? r) '(end) (some (cdr r) r)))) (some (lambda (l r) (if (null? l) (all) (cons r (some (cdr l) l)))))) (all 5 6 7))
							((lambda (a b c d e f g h) (cons h (cons a (cons g b)))) 1 2 3 4 5 6 7 8) (letrec () 5) ((lambda (car) (car 1)) (lambda (x) 7)))))
				(map (λ (e) (list 'ended (program e)))
					'(
						# no procedure, a wrong count, wrong values, the text of `error`
						(5 1) ('a) (#f) ('(1) 2) ("a") (#(1) 0) ((lambda (x) x)) ((lambda () 0) 1) ((lambda (x) x) 1 2) ((lambda (x y) x) 1) (car) (car '(1) 2) (cons 1) (cons 1 2 3) (eq? 1)
						(+ 1) (null?) (error) (error "a" 1) (typed 'a) (inner) (null? 1 2) (+ 1 2 3)
						(car 5) (car '()) (cdr 'a) (cdr car) (car "a") (+ 1 'a) (+ 'a 1) (- '(1) 1) (< 1 #f) (= 'a 'a) (* 'a 1) (quotient 1 0) (remainder 1 0) (quotient 1 'a)
						(<< 0 -1) (>> 1 -536870912) (<< 1 'a) (>> 'a 1) (band 1 #f) (bior '() 1) (bxor "a" 1) (<< 1) (bxor 1 2 3)
						(list->bytevector 5) (list->bytevector '(256)) (list->bytevector '(-1)) (list->bytevector (cons 1 2)) (list->bytevector '(a)) (bytevector-length "a") (bytevector-u8-ref #(1) 1)
						(bytevector-u8-ref #(1) -1) (bytevector-u8-ref #() 0) (typed 5 1) (typed "a" 1) (type-name 5) (inner #(1)) (inner '(1))
						(error 5) (error 'a) (error '(65)) (error #(65)) (error "") (error "no such thing") (error (typed 'utf8 '(65))) (error (typed 'a #(65)))
						(seq (car 5) (pure 1)) (seq (pure 1) (car 5)) (if (car 5) (pure 1) (pure 2)) (cons (error "1") (error "2")) ((error "1") (error "2"))
						# the runner: main is no action, or one that ends well
						5 'a () "a" #() (cons 1 2) car (lambda () (pure 1)) (typed 'other 5) (typed 'op 5) (typed 'op '()) (typed 'bind 5) (pure 1) (pure (error "no"))
						(bind (pure 1) (lambda (x) (pure x))) (bind (pure 1) (lambda (x) x)) (bind (pure 1) (lambda () (pure 1))) (bind (pure 1) 5) (bind 5 (lambda (x) x))
						(bind (bind (pure 1) (lambda (x) (pure (+ x 1)))) (lambda (y) (send (cons (+ y 48) '())))) (then (then (send '(65)) (send '(66))) (then (send '(67)) (send '(68))))
						((lambda (a) (then a a)) (send '(65 66))) ((lambda (a) (pure 1)) (send '(65 66))) (then (send '(65)) (car 5)) (bind (send '(65)) (lambda (r) (car 5)))
						(then (send '(65)) 5) (bind (send '(65)) (lambda (r) (if (eq? (car r) 'Ok) (send '(66)) (send '(67)))))
						# operations
						(op 'write 5) (op 'write "a") (op 'write #()) (op 'write #(65 66)) (op 'other 5) (op 5 5) (typed 'op '(write)) (typed 'op '(write #(65) 2)) (typed 'op (cons 'write #(65)))
						(op 'read 0) (op 'read -1) (op 'read 'a) (op 'fail 5) (op 'fail "no such thing") (op 'fail "") (then (op 'fail "out") (send '(65))) (then (send '(65)) (op 'fail (typed 'utf8 #(206 187 10 0 255))))))
				# what stands before main is evaluated in its order
				(map (λ (l) (list 'ended (forms (append actions l))))
					'(((a (cons 1 2)) (b a) (main (send (cons (+ 64 (car b)) '())))) ((a (car 5)) (b (error "b")) (main (pure 1))) ((a (error "a")) (main (error "main")))
						((even (lambda (n) (if (= n 0) 69 (odd (- n 1))))) (odd (lambda (n) (if (= n 0) 79 (even (- n 1))))) (a (even 9)) (f (lambda (x) (cons a (cons x '())))) (main (send (f (odd 9)))))))
				# integers that aren't small; `show` gives the first of 9 digits as another octet where 9 are too few
				(map (λ (e) (list 'ended (shown e)))
					'((+ 536870911 1) (+ 536870911 536870911) (- (- 0 536870911) 2) (- 0 -536870912) (* 32768 16384) (* -536870912 -1) (quotient -536870912 -1)
						(<< 1 29) (<< -1 30) (= (<< 1 64) 18446744073709551616) (>> (<< 5 100) 99) (= (band (<< -1 70) (<< 1 71)) 2361183241434822606848)
						(= (bxor -1 (<< 1 40)) -1099511627777) (= (+ (<< 1 64) 5) 18446744073709551621) (= (- -6 (<< 1 64)) -18446744073709551622)
						(- (+ 536870911 1) 1) 536870912 -536870913 (quotient (* 123456789 987654321) 987654321) (remainder (* 123456789 987654321) 10000)
						(integer? 536870912) (eq? 536870912 536870912) (= 536870912 536870912) (< -536870913 -536870912) (cons 4294967296 (cons 1000000007 -1000000007))))
				(map (λ (e) (list 'ended (program e))) '('(1 (536870912)) 340282366920938463463374607431768211456 (bytevector-u8-ref #(1 2) 4294967296) (list->bytevector '(4294967296)) (car 536870912) (536870912)))))

		# (END WORLD IN CHUNK FAIL TEXT): the world of eval.scm, and the same for yo-run. The 1st system call maps the buffer
		(define (letters n) (map (λ (i) (+ 97 (modulo i 26))) (iota 0 1 n)))
		(define (tell-all n) (program `(bind (op 'write ,(list->vector (letters n))) (lambda (r) (if (eq? (car r) 'Ok) (send '(48)) (send (cons 49 '())))))))
		(define outside
			(append
				# from (READS IN CHUNK FAIL E)
				(map (λ (c) (append (ilist 'ended (list (car c)) (take (cdr c) 3)) (list (program (cadr (cdddr c))))))
					'((((65 66 67)) (65 66 67) 4096 0 (bind (op 'read 2) (lambda (r) (op 'write (car (cdr r))))))
						(((65 66 67)) (65 66 67) 4096 0
							(bind (op 'read 2) (lambda (a) (bind (op 'read 9) (lambda (b) (bind (op 'read 1) (lambda (c)
								(then (op 'write (car (cdr b))) (then (op 'write (car (cdr a))) (if (= (bytevector-length (car (cdr c))) 0) (pure 1) (error "more")))))))))))
						# 18 octets are read at once also into a buffer of 24
						(((0 255 10 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15)) (0 255 10 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15) 4096 0 (bind (op 'read 536870911) (lambda (r) (op 'write (car (cdr r))))))
						(() () 4096 0 (bind (op 'read 5) (lambda (r) (send (cons (+ 48 (bytevector-length (car (cdr r)))) '())))))
						((failed) (65) 4096 2 (bind (op 'read 5) (lambda (r) (if (eq? (car r) 'Err) (if (eq? (car (cdr r)) 'io) (send '(69)) (pure 1)) (pure 2)))))
						((failed) (65) 4096 2 (bind (op 'read 5) (lambda (r) (op 'write (car (cdr r))))))))
				# 1 write of a `put`, to both streams, short, failed, and of more octets than the buffer has; `exit`
				(map (λ (c) (append (cons 'ended (car c)) (list (program (cadr c)))))
					'((((() 1) () 1 0) (bind (put 1 0 (list->bytevector '(65 66 67))) (lambda (r) (then (send (cons (+ 48 (car (cdr r))) '())) (op 'exit 3)))))
						(((()) () 4096 0) (bind (put 2 1 (list->bytevector '(65 66 67))) (lambda (r) (send (cons (+ 48 (car (cdr r))) '())))))
						(((() 0) () 4096 2) (bind (put 2 1 (list->bytevector '(65 66 67))) (lambda (r) (if (eq? (car (cdr r)) 'io) (op 'exit 125) (pure 1)))))
						(((()) () 4096 0) (then (put 2 2 (list->bytevector '(65 66 67))) (op 'fail "this")))
						(((()) () 4096 0) (op 'exit 0)) (((()) () 4096 0) (then (send '(65)) (op 'exit 1)))))
				(map (λ (c) (append (cons 'ended c) (list (program '(bind (send '(65 66)) (lambda (r) (if (eq? (car r) 'Ok) (pure 1) (if (eq? (car (cdr r)) 'io) (send '(69)) (error "other")))))))))
					'(((() 0) () 4096 2) ((() 1) () 1 3) ((() 2) () 4096 0)))
				# short writes, and texts of errors around the 24 octets with the 7 before them
				(list (list 'ended calm '() 1 0 (program '(then (send '(65 66 67)) (op 'fail "this")))) (list 'ended calm '() 3 0 (program '(error "this and that"))))
				(map (λ (n) (list 'ended calm '() 4096 0 (program `(error ,(list->string (letters n)))))) '(16 17 18 100))
				(map (λ (n) (list 'ended calm '() 7 0 (tell-all n))) '(23 24 25 48 100))
				(list (list 'ended calm '() 7 0 (program '(send (grow 100 '())))))))
		(define swept
			(map program
				'((then (send (cons 65 '(66))) (op 'write (inner "bc"))) (car 1) (letrec ((f (lambda (x) (if (null? x) (pure x) (g x)))) (g (lambda (y) (f (cdr y))))) (f '(1 "ab" a)))
					((lambda (k) (k (k 5))) (lambda (x) (+ x 1))) (bind (op 'read 5) (lambda (r) (op 'write (car (cdr r))))))))

		# as ELFs, in the order of lower.sh: cat, an error with its message, a loop, a large product; as much output as the buffer of the runtime
		# holds, 1 octet more, and several times as much
		(define elves
			(append
				(list
					(forms
						(append actions
							'((cat (lambda (r) (if (eq? (car r) 'Ok) (if (= (bytevector-length (car (cdr r))) 0) (pure '()) (then (op 'write (car (cdr r))) (bind (op 'read 65536) cat))) (op 'fail "read"))))
								(main (bind (op 'read 65536) cat)))))
					(program '(then (send '(65 10)) (op 'fail "no such thing")))
					(shown '((lambda (f) (cons (f 300000 0) (f 5 -5))) (letrec ((go (lambda (n a) (if (= n 0) a (go (- n 1) (+ a 1)))))) go)))
					(shown '(* 32768 -65536)))
				(map (λ (n) (program `(send (grow ,n '())))) '(65536 65537 200000))))

		(define text-of (random-texts (forms shows) '("0" "1" "-1" "2" "3" "10" "536870911" "-536870912")))
		# `mix` adds its arguments, so that seeds side by side would have the same programs
		(define (random-program seed i) (text-of (mix (mix seed 0) i)))))
