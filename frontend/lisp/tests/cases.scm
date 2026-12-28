# Programs with what they write, by hand, in the forms that ya-lisp and the compiled Lisp share. A program is an expression and the
# definitions before it; `show` of diff.scm writes its value: a is the symbol a and ' any other, p a procedure, o(1 2) octets and
# <a 5> a typed value
(define-library (frontend lisp tests cases)
	(import (owl toplevel))
	(export written expressions failures worlds differences)
	(begin
		# X as the reader takes it: `str*` puts a mark before a list
		(define (written x) (let ((s (str* x))) (if (pair? x) (substring s 1 (string-length s)) s)))

		# (OUTPUT E DEFINITION ...)
		(define expressions
			'(
				# constants, `if`: only false is false
				("5" 5) ("0" 0) ("123456789012345678901234567890" 123456789012345678901234567890) ("()" '()) ("(1 2 . 3)" (cons 1 (cons 2 3)))
				("(1 (2 3) a ')" '(1 (2 3) a b)) ("#t" #t) ("#f" #f) ("1" (if 0 1 2)) ("1" (if '() 1 2)) ("2" (if #f 1 2)) ("1" (if 'false 1 2)) ("1" (if car 1 2))
				("(-5 97 10)" '(-5 #\a #\newline)) ("3" (begin 1 2 3)) ("(2 . 5)" (cons (begin (car '(1)) 2) (begin (cons 1 1) 5)))
				# scope and hiding
				("2" ((lambda (x) ((lambda (x) x) 2)) 1)) ("(2 . 1)" ((lambda (x) (cons ((lambda (x) x) 2) x)) 1))
				("7" ((lambda (car) (car 1)) (lambda (x) 7))) ("(1 . 2)" ((lambda (x f) ((lambda (x) (cons (f 0) x)) 2)) 1 ((lambda (x) (lambda (y) x)) 1)))
				("2" ((lambda (+) (+ 1 2)) (lambda (a b) b))) ("(4 . 3)" (letrec ((f (lambda (x) (if (null? x) 3 4)))) (cons (f 1) (f '()))))
				("9" ((lambda (f) (letrec ((f (lambda (x) 9))) (f 0))) (lambda (x) 1))) ("1" (letrec ((f (lambda (f) f))) (f 1)))
				("6" (car 0) (define car (lambda (x) 6))) ("(3 . 1)" (cons (f) x) (define x 1) (define f (lambda () (+ x 2))))
				("1" (g '(1)) (define g car)) ("1" (car y) (define y (cons 1 2)))
				# parameters: none, some, all others
				("6" ((lambda () 6))) ("()" ((lambda r r))) ("(1 2 3)" ((lambda r r) 1 2 3)) ("(1)" ((lambda (a b . r) r) 7 8 1)) ("()" ((lambda (a b . r) r) 7 8))
				("((3 4) 1 . 2)" ((lambda (a b . r) (cons r (cons a b))) 1 2 3 4)) ("(1 2)" ((lambda (list) (list 1 2)) (lambda r r)))
				# values and apply
				("1" (values 1)) ("3" (call-with-values (lambda () (values 1 2)) (lambda (a b) (+ a b)))) ("9" (call-with-values (lambda () (values)) (lambda () 9)))
				("5" (call-with-values (lambda () 5) (lambda (x) x))) ("6" (call-with-values (lambda () (values 1 2 3)) (lambda (a b c) (+ a (+ b c)))))
				("(3 . 1)" (call-with-values (lambda () (if #t (values 1 3) 0)) (lambda (a b) (cons b a))))
				("8" (call-with-values (lambda () (call-with-values (lambda () (values 3 5)) (lambda (a b) (values b a)))) (lambda (a b) (+ a b))))
				("3" (apply + '(1 2))) ("(1 2 3)" (apply (lambda r r) '(1 2 3))) ("7" (apply (lambda () 7) '())) ("(2)" (apply (lambda (a . r) r) '(1 2)))
				("3" (apply apply (cons + (cons '(1 2) '())))) ("1" (apply car '((1 2))))
				# primitives
				("-1" (- 1 2)) ("-15" (* -3 5)) ("15" (* -3 -5)) ("0" (* 0 -5)) ("0" (+ 5 -5)) ("-3" (quotient -7 2)) ("-1" (remainder -7 2)) ("-3" (quotient 7 -2)) ("1" (remainder 7 -2))
				("3" (quotient -7 -2)) ("-1" (remainder -7 -2)) ("0" (quotient 1 2)) ("0" (remainder 6 3)) ("15241578750190522111111101" (* 123456789 123456789000000009))
				("123456789000000009" (quotient 15241578750190522111111101 123456789)) ("(#t #f #f)" (list (< 1 2) (< 2 1) (< 1 1))) ("(#t . #f)" (cons (< -2 -1) (< 0 -1)))
				("(#t . #f)" (cons (= 2 2) (= 2 3))) ("(#t #f #t #t #f #f)" (list (eq? 'a 'a) (eq? 'a 'b) (eq? '() '()) (eq? #f #f) (eq? #f '()) (eq? 0 #f)))
				("(#t #t #f #f #t #f)" (list (eq? 16777215 16777215) (eqv? -536870911 (+ 1 -536870912)) (eqv? 1 2) (eqv? '(1) '(2)) (eqv? 536870912 536870912) (eqv? 536870912 -536870913)))
				("(#t #f #f)" (map pair? '((1) () 1))) ("(#t #f #f)" (map integer? '(1 a ()))) ("(#t #t #f)" (map boolean? '(#t #f 0))) ("(#t #f #f)" (map symbol? '(a () 0)))
				("(#t #t #f)" (list (procedure? car) (procedure? (lambda () 0)) (procedure? 'car))) ("p" (lambda (x) x))
				("(12 -12 0 5)" (list (<< 3 2) (<< -3 2) (<< 0 9) (<< 5 0))) ("1180591620717411303424" (<< 1 70)) ("(3 0 5)" (list (>> 7 1) (>> 7 3) (>> 5 0)))
				("3" (>> 3541774862152233910272 70)) ("(2 7 5)" (list (band 6 3) (bior 6 3) (bxor 6 3))) ("1180591620717411303425" (bxor 1180591620717411303424 1))
				# octets and typed values
				("o(1 0 255)" #u8(1 0 255)) ("o()" (list->bytevector '())) ("(3 5 9)" (let ((b (list->bytevector '(5 7 9)))) (list (bytevector-length b) (bytevector-u8-ref b 0) (bytevector-u8-ref b 2))))
				("(#t #f #f #f #f #f)" (map bytevector? (list #u8() '() '(1) 1 car (typed 'a #u8())))) ("(#f #f #f #f #f)" (map (lambda (ok?) (ok? #u8(1))) (list pair? integer? symbol? procedure? typed?)))
				("<a 5>" (typed 'a 5)) ("(a (1 2))" (let ((v (typed 'a '(1 2)))) (list (type-name v) (inner v)))) ("<' <a o(1)>>" (typed 'b (typed 'a #u8(1))))
				("(#t #f #f #f)" (map typed? (list (typed 'a 1) 'a '(a . 1) #u8(1)))) ("(#f #f #f #f #f #f)" (map (lambda (ok?) (ok? (typed 'a 1))) (list pair? integer? symbol? procedure? bytevector? boolean?)))
				# deep and long
				("0" (letrec ((loop (lambda (n) (if (= n 0) n (loop (- n 1)))))) (loop 30000)))
				("#f" (letrec ((even (lambda (n) (if (= n 0) #t (odd (- n 1))))) (odd (lambda (n) (if (= n 0) #f (even (- n 1)))))) (even 9999)))
				("5000" (letrec ((up (lambda (n) (if (= n 0) 0 (+ 1 (up (- n 1))))))) (up 5000)))
				("0" (letrec ((loop (lambda (n) (if (= n 0) 0 (apply loop (cons (- n 1) '())))))) (loop 9000)))
				("0" (letrec ((loop (lambda (n) (if (= n 0) 0 (call-with-values (lambda () (values (- n 1) 2)) (lambda (a b) (loop a))))))) (loop 9000)))
				("120" (letrec ((f (lambda (n) (if (< n 1) 1 (* n (f (- n 1))))))) (f 5)))))

		# (MESSAGE E DEFINITION ...): what `error` says, which shows the order too, or #f for an error of the language
		(define failures
			'(
				# the operator, then the operands from left to right; the test before 1 branch; the 1st part of a `begin`
				("f" ((error "f") (error "a"))) ("a" (5 (error "a") (error "b"))) ("b" (+ 1 (error "b"))) ("a" (cons (error "a") (error "b"))) (#f (cons (car 5) (error "b"))) ("t" (if (error "t") (error "a") (error "b")))
				("a" (if #t (error "a") (error "b"))) ("b" (if #f (error "a") (error "b"))) ("a" (begin (error "a") 1)) ("b" (begin 1 (error "b"))) (#f (begin (car 5) (error "b"))) ("b" ((lambda (x) (error "b")) 1)) ("a" ((lambda (x) 1) (error "a")))
				("a" (typed (error "a") (error "b"))) ("x" 1 (define x (error "x")) (define y (error "y"))) ("" (error "")) ("two words" (error "two words"))
				# operators and arguments
				(#f (5 1)) (#f ('a)) (#f ('())) (#f (#u8(1) 0)) (#f ((typed 'a car) '(1))) (#f (car '())) (#f (cdr '())) (#f (car #u8(1))) (#f (let ((f (lambda (x) x))) (f))) (#f (let ((f (lambda (x) x))) (f 1 2))) (#f (let ((f (lambda () 1))) (f 2)))
				(#f (let ((f (lambda (a b . r) r))) (f 1))) (#f (car '(1) 2)) (#f (car)) (#f (cons 1)) (#f (cons 1 2 3)) (#f (null?))
				# types
				(#f (+ 1 'a)) (#f (+ '() 1)) (#f (- 'a 'a)) (#f (* car 2)) (#f (quotient 1 0)) (#f (remainder 1 0)) (#f (quotient 0 0)) (#f (quotient 'a 1)) (#f (= 'a 'a)) (#f (+ #u8(1) 1))
				(#f (<< 1 -1)) (#f (>> 1 -1)) (#f (<< 1 'a)) (#f (>> 'a 1)) (#f (band 'a 1)) (#f (bior 1 '())) (#f (bxor #u8(1) 1))
				(#f (list->bytevector '(256))) (#f (list->bytevector '(-1))) (#f (list->bytevector '(a))) (#f (list->bytevector '(1 . 2)))
				(#f (bytevector-u8-ref '(1) 0)) (#f (typed 5 1)) (#f (type-name 'a)) (#f (inner '(a . 1))) (#f (inner #u8(1)))
				# numbers of values
				(#f (+ (values 1 2) 3)) (#f (+ (values) 3)) (#f (values)) (#f (values 1 2)) (#f ((lambda (u) 1) (values 1 2))) (#f (if (values) 1 2)) (#f (call-with-values (lambda () (values 1 2)) (lambda (x) x)))
				(#f (call-with-values (lambda () (values)) (lambda (x) x))) (#f (call-with-values 5 (lambda (x) x)))
				# apply
				(#f (apply + '(1))) (#f (apply + 5)) (#f (apply + (cons 1 2))) (#f (apply + (cons 1 (cons 2 3)))) (#f (apply 5 '()))))

		# (READS WRITES OUTPUT MESSAGE ACTION): `main` in the world (READS . WRITES) of eval.scm. MESSAGE is "" where the program ends
		# well, else as in `failures`
		(define worlds
			'(
				(((65 66 67)) () "AB" "" (do (<- r (read 2)) (write (cadr r)))) (((65 66 67)) () "ABC" "" (do (<- r (read 3)) (write (cadr r))))
				(((65 66 67)) () "ABC" "" (do (<- a (read 2)) (write (cadr a)) (<- b (read 9)) (write (cadr b)))) (((65) (66)) () "A" "" (do (<- r (read 9)) (write (cadr r))))
				# the end, and that it may not be the last word
				(() () "0" "" (do (<- r (read 5)) (display (bytevector-length (cadr r))))) (((65)) () "10" "" (do (<- a (read 5)) (<- b (read 5)) (display (bytevector-length (cadr a)) (bytevector-length (cadr b)))))
				((() (65)) () "01" "" (do (<- a (read 5)) (<- b (read 5)) (display (bytevector-length (cadr a)) (bytevector-length (cadr b)))))
				# a failed read or write is a result, and the next may work
				((failed) () "" "cannot read" read-all) (((65) failed (66)) () "AB" "" (do (<- a (read 5)) (<- b (read 5)) (<- c (read 5)) (when-do (equal? b '(Err io)) (write (cadr a)) (write (cadr c)))))
				(() (0) "" "cannot write" (print "AB")) (() (1) "A" "cannot write" (print "AB")) (() (1) "AC" "" (do (<- r (write #u8(65 66))) (when-do (equal? r '(Err io)) (write #u8(67))))) (() (0) "" "" (write #u8()))
				# the end with a message, and errors
				(() () "A" "no" (do (write #u8(65)) (fail "no") (write #u8(66)))) (() () "A" "e" (do (write #u8(65)) (error "e"))) (() () "A" #f (do (write #u8(65)) (car 5))) (() () "A" #f (do (write #u8(65)) (car '(5))))
				(((65)) () "" #f (read 0)) (((65)) () "" #f (read -1)) (((65)) () "" #f (read 'a)) (() () "" #f (write '(65))) (() () "" #f (fail 'a)) (() () "" #f (op 'other 1)) (() () "" #f 5) (() () "" "" (pure 5))))

		# (OUTPUT END OUTPUT2 END2 E DEFINITION ...): where ya-lisp differs, how the program ends by the machine and how with ya-lisp today.
		# An END is `quiet`, `error`, `load` for a program that is not loaded, or `compiler` for one at which the compiler of ya-lisp fails
		(define differences
			'(
				# a comparison of anything with an integer, and a list taken for one
				("" error "#f" quiet (< 1 'a)) ("" error "#f" quiet (= 1 '())) ("" error "1" quiet ((lambda (x) 1) (+ 0 '(1)))) ("" error "0" quiet (* 0 '(1)))
				# more than 2 arguments
				("" error "6" quiet (+ 1 2 3)) ("" error "#t" quiet (< 1 2 3))
				# bits of negative integers, and a negative count
				("(-4 -1)" quiet "(-3 0)" quiet (list (>> -7 1) (>> -1 1))) ("4" quiet "" error (band -3 6)) ("-1" quiet "" error (bior -3 6)) ("-5" quiet "" error (bxor -3 6))
				("" error "0" quiet (<< 0 -1))
				# octets that are not there
				("" error "#f" quiet (bytevector-u8-ref #u8(1) 1)) ("" error "#f" quiet (bytevector-u8-ref #u8(1) -1)) ("" error "#f" quiet (bytevector-length '(1)))
				# what `eq?` does not compare: there integers of more than 24 bits, here what is no small integer
				("#t" quiet "#f" quiet (eq? 16777216 16777216)) ("#f" quiet "#t" quiet (let ((l '(1))) (eq? l l))) ("#f" quiet "#t" quiet (let ((f (lambda () 1))) (eq? f f)))
				# the name of a named `let` is seen by its first values there
				("1" quiet "p" quiet (let ((l 1)) (let l ((x l)) x)))
				# a text is a typed value
				("(#t o(97))" quiet "(#f p)" quiet (list (typed? "a") (if (typed? "a") (inner "a") "a")))
				# a call of a lambda written there: a wrong number of arguments fails at once, or for no parameters is let pass
				("" error "" error ((lambda (x) x) 1 2)) ("" error "1" quiet ((lambda () 1) 2))
				# a lambda with a rest parameter in an operand for a letrec procedure; an operator that is a call-with-values
				("p" quiet "" compiler (letrec ((f (lambda (n a) (if (< n 1) a (f (- n 1) a))))) (f 1 (lambda r r))))
				("3" quiet "" compiler ((call-with-values (lambda () (values 1 2)) (lambda (a b) (lambda (x) (+ a b)))) 0))
				("" error "0" quiet 0 (define x (values 1 2)))
				# call-with-values is syntax there, for a lambda with a fixed number of parameters, and values no procedure
				("3" quiet "" load (call-with-values (lambda () (values 1 2)) +)) ("(1 2 3)" quiet "" load (call-with-values (lambda () (values 1 2 3)) (lambda r r)))
				("" error "" load (call-with-values (lambda () 1) 5)) ("4" quiet "" load (apply values '(4)))
				# at most 64 arguments there
				("1" quiet "" error (car (apply (lambda r r) (long 65 '()))) (define long (lambda (n l) (if (< n 1) l (long (- n 1) (cons n l))))))))))
