# Programs with what they write, by hand. In an expression `(t E)` writes the value of E and gives it, and `sys` is what main got;
# at the end its value is written. A symbol is written as ', a procedure and any other value as p
(define-library (frontend lisp tests cases)
	(import (owl toplevel))
	(export text expressions failures programs texts unreadable worlds full refused differences)
	(begin
		# the text of a pair, by that of its parts
		(define (listed text d)
			(let loop ((d (cdr d)) (t (str "(" (text (car d)))))
				(cond ((null? d) (str t ")")) ((pair? d) (loop (cdr d) (str t " " (text (car d))))) (else (str t " . " (text d) ")")))))
		(define (datum d) (cond ((null? d) "()") ((pair? d) (listed datum d)) ((symbol? d) (str d)) (else (str* d))))
		# The cases are written with short names, and `(lambda (a) r E)` for `(lambda (a . r) E)`. The text of a datum with them
		(define names
			'((true . "#t") (false . "#f") (callcc . "call/cc") (cwv . "call-with-values") (rec . "letrec") (add . "+") (sub . "-") (mul . "*")
				(equal . "=") (less . "<") (write . "write-stdout") (read . "read-stdin")))
		(define (text d)
			(cond
				((symbol? d) (cond ((assq d names) => cdr) (else (str d))))
				((null? d) "()")
				((not (pair? d)) (str* d))
				((and (eq? (car d) 'quote) (= (length d) 2)) (str "'" (datum (cadr d))))
				((and (eq? (car d) 'lambda) (= (length d) 4)) (str "(lambda " (datum (append (cadr d) (caddr d))) " " (text (cadddr d)) ")"))
				(else (listed text d))))

		# (OUTPUT E)
		(define expressions
			'(
				# constants, `if`: only false is false
				("5" 5) ("0" 0) ("123456789012345678901234567890" 123456789012345678901234567890) ("()" '()) ("(1 2 . 3)" (cons 1 (cons 2 3)))
				("(1 (2 3) ')" '(1 (2 3) a)) ("#t" true) ("#f" false) ("'" 'x)
				("1" (if 0 1 2)) ("1" (if '() 1 2)) ("2" (if false 1 2)) ("1" (if 'false 1 2)) ("1" (if car 1 2)) ("711" (if (t 7) (t 1) (t 2)))
				# order: the operator, then the operands from left to right
				("1236" ((lambda (a b c) (add a (add b c))) (t 1) (t 2) (t 3))) ("12344" ((if (t 1) (lambda (x y) (t 4)) 0) (t 2) (t 3)))
				("p12(1 . 2)" ((t cons) (t 1) (t 2))) ("1212123" (add (add (t 1) (t 2)) (mul (t 12) 10)))
				("123(1 2 3)" (cons (t 1) (cons (t 2) (cons (t 3) '()))))
				# scope and shadowing
				("2" ((lambda (x) ((lambda (x) x) 2)) 1)) ("(2 . 1)" ((lambda (x) (cons ((lambda (x) x) 2) x)) 1))
				("7" ((lambda (car) (car 1)) (lambda (x) 7))) ("(1 . 2)" ((lambda (x f) ((lambda (x) (cons (f 0) x)) 2)) 1 ((lambda (x) (lambda (y) x)) 1)))
				("2" ((lambda (add) (add 1 2)) (lambda (a b) b)))
				("(4 . 3)" (rec ((f (lambda (x) (if (null? x) 3 4)))) (cons (f 1) (f '()))))
				("9" ((lambda (f) (rec ((f (lambda (x) 9))) (f 0))) (lambda (x) 1))) ("1" (rec ((f (lambda (f) f))) (f 1)))
				# parameters: none, some, all others
				("6" ((lambda () 6))) ("()" ((lambda () r r))) ("(1 2 3)" ((lambda () r r) 1 2 3)) ("(1)" ((lambda () r r) 1))
				("(1)" ((lambda (a b) r r) 7 8 1)) ("()" ((lambda (a b) r r) 7 8)) ("((3 4) 1 . 2)" ((lambda (a b) r (cons r (cons a b))) 1 2 3 4))
				("(1 2)" ((lambda (list) (list 1 2)) (lambda () r r)))
				("45()" ((lambda (a) r r) (t 45)))
				# values
				("1" (values 1)) ("3" (cwv (lambda () (values 1 2)) (lambda (a b) (add a b)))) ("9" (cwv (lambda () (values)) (lambda () 9)))
				("5" (cwv (lambda () 5) (lambda (x) x))) ("6" (cwv (lambda () (values 1 2 3)) (lambda (a b c) (add a (add b c)))))
				("1122" (cwv (lambda () ((lambda (u) (values (t 1) (t 2))) (t 1))) (lambda (a b) b)))
				("(3 . 1)" (cwv (lambda () (if true (values 1 3) 0)) (lambda (a b) (cons b a))))
				("8" (cwv (lambda () (cwv (lambda () (values 3 5)) (lambda (a b) (values b a)))) (lambda (a b) (add a b))))
				("7" (cwv (lambda () (callcc (lambda (k) (values 3 4)))) (lambda (a b) (add a b))))
				# apply
				("3" (apply add '(1 2))) ("(1 2 3)" (apply (lambda () r r) '(1 2 3))) ("7" (apply (lambda () 7) '())) ("(2)" (apply (lambda (a) r r) '(1 2)))
				("3" (apply apply (cons add (cons '(1 2) '())))) ("5" (apply callcc (cons (lambda (k) (k 5)) '()))) ("1" (apply car '((1 2))))
				("p13" ((lambda (f) (apply (t f) (cons (t 1) (cons 2 '())))) (lambda (a b) (add a b))))
				# call/cc: out, back in, and as a value
				("1" (callcc (lambda (k) 1))) ("2" (callcc (lambda (k) (add 1 (k 2))))) ("1" (callcc (lambda (k) ((lambda (x) 9) (k 1)))))
				("34" (add 1 (callcc (lambda (k) (t (k (t 3))))))) ("p" (callcc (lambda (k) k))) ("#t" (procedure? (callcc (lambda (k) k))))
				("5" ((lambda (p) (if (pair? p) ((car p) (cdr p)) p)) (callcc (lambda (k) (cons k (cons k 5))))))
				("0123" ((lambda (r) ((car r) (cdr r))) (callcc (lambda (k)
					(rec ((f (lambda (n) (if (less n 3) (k (cons f (add 1 (t n)))) n)))) (cons f 0))))))
				("(3 . 1)" ((lambda (p) (if (pair? p) ((car p) (cdr p)) p)) (callcc (lambda (k) (cons (lambda (x) (k (cons (lambda (y) (cons 3 y)) x))) 1)))))
				("1233" (rec ((go (lambda (p) (if (less (cdr p) 3) ((car p) (cons (car p) (t (add 1 (cdr p))))) (cdr p)))))
					(go (callcc (lambda (k) (cons k 0))))))
				("(10 20 30)" (rec ((each (lambda (f l) (if (null? l) '() ((lambda (h) (cons h (each f (cdr l)))) (f (car l)))))))
					(each (lambda (x) (callcc (lambda (k) (k (mul x 10))))) '(1 2 3))))
				("3" (callcc (lambda (out) (rec ((find (lambda (l) (if (null? l) 0 (if (less 2 (car l)) (out (car l)) (add 100 (find (cdr l)))))))) (find '(1 2 3 4))))))
				("55" ((callcc (lambda (k) k)) (lambda (x) (if (procedure? x) 55 x))) )
				("1" ((callcc callcc) (lambda (k) 1)))
				# primitives
				("#t#f#f(#f . #f)" (cdr (cons (t (null? '())) (cons (t (null? 0)) (t (null? '(1)))))))
				("-1" (sub 1 2)) ("-15" (mul (sub 0 3) 5)) ("15" (mul (sub 0 3) (sub 0 5))) ("0" (mul 0 (sub 0 5))) ("0" (add 5 (sub 0 5)))
				("-3" (quotient (sub 0 7) 2)) ("-1" (remainder (sub 0 7) 2)) ("-3" (quotient 7 (sub 0 2))) ("1" (remainder 7 (sub 0 2)))
				("3" (quotient (sub 0 7) (sub 0 2))) ("-1" (remainder (sub 0 7) (sub 0 2))) ("0" (quotient 1 2)) ("0" (remainder 6 3))
				("15241578750190522111111101" (mul 123456789 123456789000000009))
				("123456789000000009" (quotient 15241578750190522111111101 123456789)) ("(#t . #f)" (cons (less 1 2) (less 2 1))) ("#f" (less 1 1))
				("(#t . #f)" (cons (less (sub 0 2) (sub 0 1)) (less 0 (sub 0 1)))) ("(#t . #f)" (cons (equal 2 2) (equal 2 3)))
				("(#t . #f)" (cons (eq? 'a 'a) (eq? 'a 'b))) ("(#t . #t)" (cons (eq? '() '()) (eq? false false))) ("#f" (eq? false '())) ("#f" (eq? 0 false))
				("#t" (eq? 16777215 16777215)) ("#t" (eqv? 123456789012345678901234567890 (add 1 123456789012345678901234567889))) ("#f" (eqv? 1 2)) ("#f" (eqv? '(1) '(2)))
				("(#t #f #f)" (cons (pair? '(1)) (cons (pair? '()) (cons (pair? 1) '()))))
				("(#t #f #f)" (cons (integer? 1) (cons (integer? 'a) (cons (integer? '()) '()))))
				("(#t #t #f)" (cons (boolean? true) (cons (boolean? false) (cons (boolean? 0) '()))))
				("(#t #f #f)" (cons (symbol? 'a) (cons (symbol? '()) (cons (symbol? 0) '()))))
				("(#t #t #f)" (cons (procedure? car) (cons (procedure? (lambda () 0)) (cons (procedure? 'car) '()))))
				("A#t" (write sys '(65))) ("#t" (write sys '()))
				# deep and long
				("0" (rec ((loop (lambda (n) (if (equal n 0) n (loop (sub n 1)))))) (loop 30000)))
				("#f" (rec ((even (lambda (n) (if (equal n 0) true (odd (sub n 1))))) (odd (lambda (n) (if (equal n 0) false (even (sub n 1)))))) (even 9999)))
				("5000" (rec ((up (lambda (n) (if (equal n 0) 0 (add 1 (up (sub n 1))))))) (up 5000)))
				("0" (rec ((loop (lambda (n) (if (equal n 0) 0 (apply loop (cons (sub n 1) '())))))) (loop 9000)))
				("0" (rec ((loop (lambda (n) (if (equal n 0) 0 (callcc (lambda (k) (loop (sub n 1)))))))) (loop 9000)))
				("0" (rec ((loop (lambda (n) (if (equal n 0) 0 (cwv (lambda () (values (sub n 1) 2)) (lambda (a b) (loop a))))))) (loop 9000)))
				("120" (rec ((f (lambda (n) (if (less n 1) 1 (mul n (f (sub n 1))))))) (f 5)))
				# datums that stand for themselves
				("1" (if () 1 2)) ("1" (if "" 1 2)) ("(-5 97 10)" '(-5 #\a #\newline)) ("p" #(1 a "b")) ("(#f #f #f)" (cons (pair? "ab") (cons (null? #()) (cons (symbol? "a") '()))))
				# rationals
				("(#t #f #f)" (cons (equal 1/2 2/4) (cons (integer? 1/2) (cons (less 1/2 1/3) '())))) ("5" (mul 6 (add 1/2 1/3))) ("-1" (mul 6 (sub 1/3 1/2)))
				("1" (add 1/2 1/2)) ("-2" (mul -2/3 3)) ("(#t #t #f)" (cons (less -1/2 0) (cons (eqv? 1/2 (add 1/4 1/4)) (cons (equal 1/2 -1/2) '()))))
				("(#t . #t)" (cons (less 1/3 1/2) (less 0 1/100000000000000000000)))))

		# (OUTPUT E): the output before the error
		(define failures
			'(
				# each place: operator, operand, test, branch, body, argument of a primitive, receiver
				("" (5 1)) ("" ('a)) ("" ('())) ("12" (5 (t 1) (t 2))) ("1" ((t 1))) ("1" (add (t 1) (car 5))) ("" (add (car 5) (t 1)))
				("" (if (car 5) (t 1) (t 2))) ("1" (if (t 1) (car 5) (t 2))) ("1" ((lambda (x) (car x)) (t 1))) ("1" (cdr (t 1))) ("" (car '())) ("" (cdr '()))
				# arguments
				("" ((lambda (x) x))) ("12" ((lambda (f) (f (t 1) (t 2))) (lambda (x) x))) ("2" ((lambda (f) (f (t 2))) (lambda () 1))) ("" ((lambda (a b) r r) 1)) ("1" (car (t 1) 2)) ("" (car)) ("" (cons 1))
				("" (cons 1 2 3)) ("" (add 1)) ("" (null?)) ("" (callcc)) ("" (callcc (lambda () 1)))
				# types
				("" (add 1 'a)) ("" (add '() 1)) ("" (sub 'a 'a)) ("" (mul car 2)) ("" (quotient 1 0)) ("" (remainder 1 0)) ("" (quotient 0 0)) ("" (quotient 'a 1))
				("" (equal 'a 'a)) ("" (equal '() 1)) ("" (write sys 5)) ("" (write sys '(1 . 2))) ("" (write sys '(256))) ("" (write sys '(a))) ("" (write 5 '(65)))
				# numbers of values
				("" (add (values 1 2) 3)) ("" (add (values) 3)) ("" (values)) ("" (values 1 2)) ("" ((lambda (u) 1) (values 1 2))) ("" (if (values) 1 2))
				("" (cwv (lambda () (values 1 2)) (lambda (x) x))) ("" (cwv (lambda () (values)) (lambda (x) x))) ("" (cwv 5 (lambda (x) x)))
				# apply
				("" (apply add '(1))) ("" (apply add 5)) ("" (apply add (cons 1 2))) ("" (apply add (cons 1 (cons 2 3)))) ("" (apply 5 '())) ("" (apply))
				("" (callcc 5)) ("7" (callcc (lambda (k) (add (t 7) (k (car 5)))))) ("" (error "A")) ("3" (add (t 3) (error ""))) ("" (error "\"λ\n")) ("" (error 'a)) ("" (error '(65))) ("" (exit sys 256)) ("" (exit sys (sub 0 1)))
				("" (exit sys 'a)) ("" (exit 5 0)) ("" (quotient 1/2 1)) ("" (add 1/2 'a)) ("" (less 1/2 'a)) ("" (add "1" 1)) ("" (car "a")) ("" ("a" 1)) ("" (#(1) 0))))

		# (OUTPUT STATUS FORM ...): whole programs. `(out E)` is a main that writes the digit E
		(define programs
			'(
				("" 0 (define main (lambda (sys) 0))) ("" 1 (define main (lambda (sys) 1))) ("" 1 (define main (lambda (sys) 256))) ("" 1 (define main (lambda (sys) 'a))) ("" 1 (define main (lambda (sys) (values 0 0)))) ("" 1 (define main (lambda () 0)))
				("" 0 (define main (lambda (sys) (add 5 (exit sys 0))))) ("A" 1 (define main (lambda (sys) (if (write sys '(65)) (exit sys 1) 0))))
				("A" 0 (define main (lambda (sys) (if (write sys '(65)) (exit sys 0) (car 0))))) ("A" 1 (define main (lambda (sys) (if (write sys '(65)) (car 0) 0))))
				# a later define does not change earlier forms
				("1" 0 (define x 1) (define f (lambda () x)) (define x 2) (out (f))) ("2" 0 (define x 1) (define x 2) (out x))
				("4" 0 (define x 3) (define x (add x 1)) (out x))
				("9" 0 (define f (lambda (n) (if (equal n 0) 9 (f (sub n 1))))) (define g f) (define f (lambda (n) 5)) (out (g 3)))
				("6" 0 (define car (lambda (x) 6)) (out (car 0))) ("1" 0 (define y (cons 1 2)) (define main car) (out (car y)))
				("" 0 5 (cons 1 2) (define main (lambda (sys) 0))) ("" 1 (car 0) (define main (lambda (sys) 0)))
				# a continuation taken in a form has the forms behind it
				("3" 0 (define p (callcc (lambda (k) (cons k 0)))) (define go (lambda (p) (if (less (cdr p) 3) ((car p) (cons (car p) (add 1 (cdr p)))) (cdr p))))
					(define r (go p)) (out r))
				# record types
				("1" 0 (define-record-type point (make-point x y) point? (y point-y) (x point-x)) (out (point-x (make-point 1 2))))
				("2" 0 (define-record-type point (make-point y x) point? (x point-x)) (out (point-x (make-point 1 2))))
				("3" 0 (define-record-type p (mk) p?) (out (if (p? (mk)) (if (p? 5) 0 (if (pair? (mk)) 1 (if (procedure? (mk)) 2 (if (procedure? mk) 3 4)))) 5)))
				("7" 0 (define-record-type p (mk x) p? (x a) (x b)) (define old b) (define b 5) (out (old (mk 7))))
				("" 1 (define-record-type p (mk x) p? (x px)) (out (px (mk 1 2)))) ("" 1 (define-record-type p (mk x) p? (x px)) (out (p? (mk 1) 2))) ("" 1 (define-record-type p (mk x) p? (x px)) (out (px)))))

		# (OUTPUT TEXT ...): expressions as texts, for what the forms above cannot show. `same` compares lists, symbols and numbers
		(define texts
			'(("#t" "(same 'a '|a|)") ("#t" "(same 'aB '|a\\x42;|)") ("#t" "(same '|a b\\|| '|a\\x20;b\\x7C;|)") ("#t" "(same 'λ '|\\x3bb;|)") ("#f" "(same 'a 'A)")
				("#t" "(same ''a '(quote a))") ("#t" "(same '`(a ,b ,@c) '(quasiquote (a (unquote b) (unquote-splicing c))))") ("#t" "(same ', a ',a)")
				("#t" "(same '(a . (b . (c))) '(a b c))") ("#t" "(same '(a .b) '(a |.b|))")
				("#t" "(same '(a.b ... .. ..5 +.a +in -inf.a a.5 1/2) '(|a.b| |...| |..| |..5| |+.a| |+in| |-inf.a| |a.5| 2/4))")
				("5" "# a\r5") ("5" "#\r5") ("5" "#\r\n5 # a\r\n") ("1" "(call-with-current-continuation (lambda (k) (k 1)))")
				("#t" "(same '(- + -> -a +-1 ->x) '(|-| |+| |->| |-a| |+-1| |->x|))") ("#t" "(same '(1|a|b'c) '(1 a b (quote c)))") ("p" "\"a\"")
				("(97 0 7 8 9 10 13 27 32 127 955 40)" "'(#\\a #\\null #\\alarm #\\backspace #\\tab #\\newline #\\return #\\escape #\\space #\\delete #\\λ #\\()")
				("(255 255 -255 -1 1 0 7)" "'(#xff #x+fF #x-FF -1 +1 -0 007)") ("(1 2 3)" "'(1 # 5 6\n2 #| 7 \n 8 | # |# 3)") ("(#t #f () ())" "'(#true #false #null #n)")
				("5" "( + 2\t3)") ("5" "(+ 2 3) # the end") ("5" "#\n#|a|##||##|||#(+ 2 3)")
				("p" "\"\\x41;\\a\\b\\n\\r\\t\\\"\\\\\\|\\  \n  b\\   \"") ("p" "#\"a\\n\"") ("p" "\"\"") ("p" "#(1 () #n \"a\" |b| #(#f))") ("p" "'#()")))
		# Texts that no reader takes
		(define unreadable
			'("(" ")" "(1 . 2 3)" "'" "(a .)" "#T" "{" "[a]" "a;b" "\\" "#;a" "\"a\\q\"" "\"a" "|a" "|a\\ b|" "#|a" "\"\\x;\"" "\"\\x41\"" "#x" "#x-" "`" "(')" "a ." ". a"))

		# (READS WRITES OUTPUT STATUS E): a main with the body E in the world (READS . WRITES) of eval.scm
		(define worlds
			'(
				(((65 66 67)) () "AB" 0 (if (write sys (read sys 2)) 0 1)) (((65 66 67)) () "ABC" 0 (if (write sys (read sys 3)) 0 1))
				(((65 66 67)) () "ABC" 0 ((lambda (a b) 0) (write sys (read sys 2)) (write sys (read sys 9)))) (((65) (66)) () "A" 0 (if (write sys (read sys 9)) 0 1))
				# the end, and that it may not be the last word
				(() () "" 0 (if (null? (read sys 5)) 0 1)) (((65)) () "" 0 ((lambda (a b) (if (null? b) 0 1)) (read sys 5) (read sys 5)))
				((() (65)) () "A" 0 ((lambda (a b) (if (null? a) (if (write sys b) 0 1) 1)) (read sys 5) (read sys 5)))
				# a failed read gives false, and the next may work
				((failed) () "" 0 (if (read sys 5) 1 0)) (((65) failed (66)) () "AB" 0 ((lambda (a b c) (if b 1 (if (write sys a) (if (write sys c) 0 1) 1))) (read sys 5) (read sys 5) (read sys 5)))
				((failed) () "" 1 (car (read sys 5))) (((65)) () "" 1 (read sys 0)) (((65)) () "" 1 (read sys (sub 0 1))) (((65)) () "" 1 (read 5 1)) (((65)) () "" 1 (read sys 'a)) (((65)) () "" 1 (read sys))
				# a write that fails, at once or after some octets, gives false, and what it wrote stays
				(() (0) "" 0 (if (write sys '(65 66)) 1 0)) (() (1) "A" 0 (if (write sys '(65 66)) 1 0)) (() (2) "AB" 0 (if (write sys '(65 66)) 0 1))
				(() (1) "AC" 0 (if (write sys '(65 66)) 1 (if (write sys '(67)) 0 1))) (() (0) "" 1 (car (write sys '(65)))) (() (0) "" 0 (if (write sys '()) 0 1))))

		# (STATUS E): a main with the body E when stdout takes nothing, for ya-lisp too
		(define full
			'((0 (if (write sys '(65)) 1 0)) (0 (if (write sys '()) 0 1)) (0 ((lambda (a b) (if a 1 (if b 1 0))) (write sys '(65)) (write sys '(66)))) (1 (car (write sys '(65))))))

		# Texts that are no program, which ya-lisp does not load either
		(define refused
			'(((define f (lambda () g)) (define g 1) (define main (lambda (sys) 0))) ((define main (lambda (sys) nobody))) ((define x x) (define main (lambda (sys) 0)))
				((define f (lambda (x x) x)) (define main (lambda (sys) 0))) ((define main (lambda (sys) (rec ((f (lambda () 1)) (f (lambda () 2))) 0))))
				((define notmain 0)) ()))

		# (OUTPUT STATUS E TEXT OUTPUT2 STATUS2 END2 [SAID2]): where ya-lisp differs: E by the machine, and TEXT, the same for ya-lisp, by it
		# today, with how it ends and all of stderr. Without a TEXT it is that of E; an E of `(forms FORM ...)` or a string is a whole program;
		# a STATUS `load` is that of a text that is no program
		(define differences
			'(("" 1 (forms (define main (lambda (sys) 7))) #false "" 7 quiet "") ("" 1 (exit sys 255) #false "" 255 quiet "")
				("" 1 (less 1 'a) #false "#f" 0 quiet) ("" 1 (equal 1 '()) #false "#f" 0 quiet)
				# numbers of R7RS, symbols there, and a dot with nothing before it
				("" load "(define x '.5) (define main (lambda (sys) 0))" #false "" 0 quiet) ("" load "(define x '-.5) (define main (lambda (sys) 0))" #false "" 0 quiet)
				("" load "(define x '+i) (define main (lambda (sys) 0))" #false "" 0 quiet) ("" load "(define x '-I) (define main (lambda (sys) 0))" #false "" 0 quiet)
				("" load "(define x '+inf.0) (define main (lambda (sys) 0))" #false "" 0 quiet) ("" load "(define x '-NaN.0) (define main (lambda (sys) 0))" #false "" 0 quiet)
				("" load "(define x '( . 5)) (define main (lambda (sys) 0))" #false "" 0 quiet)
				# more than 2 arguments
				("" 1 (add 1 2 3) #false "6" 0 quiet) ("" 1 (less 1 2 3) #false "#t" 0 quiet)
				# a list taken for an integer: the pairs of a big one are the same in memory
				("" 1 ((lambda (x) 1) (add 0 '(1))) #false "1" 0 quiet) ("" 1 (mul 0 '(1)) #false "0" 0 quiet)
				# a record is a tuple there, whose field a getter takes from anything, and its type is the name
				("" 1 (forms (define-record-type p (mk x) p? (x px)) (define main (lambda (sys) (if (px 5) 1 0)))) #false "" 0 quiet)
				("" 0 (forms (define-record-type p (mk x) p? (x px)) (define old p?) (define-record-type p (mk2 x) p? (x px2))
					(define main (lambda (sys) (if (old (mk2 1)) 1 0)))) #false "" 1 quiet)
				# a call of a lambda written there: a wrong number of arguments fails the load, or for no parameters is let pass
				("12" 1 ((lambda (x) x) (t 1) (t 2)) #false "" 1 error) ("2" 1 ((lambda () 1) (t 2)) #false "1" 0 quiet)
				# the compiler fails: a lambda with a rest parameter in an operand for a letrec procedure; an operator that is a call-with-values
				("p" 0 (rec ((f (lambda (n a) (if (less n 1) a (f (sub n 1) a))))) (f 1 (lambda () r r))) #false "" 1 compiler)
				("3" 0 ((cwv (lambda () (values 1 2)) (lambda (a b) (lambda (x) (add a b)))) 0) #false "" 1 compiler)
				# a top-level form with a number of values other than 1
				("" 1 (forms (values 1 2) (define main (lambda (sys) 0))) #false "" 0 quiet)
				("" 1 (forms (define x (values 1 2)) (define main (lambda (sys) 0))) #false "" 0 quiet)
				("3" 0 (cwv (lambda () (callcc (lambda (k) (k 1 2)))) (lambda (a b) (add a b))) #false "" 1 error)
				("0" 0 (cwv (lambda () (callcc (lambda (k) (k)))) (lambda () 0)) #false "" 1 error)
				# call-with-values is syntax there, for a lambda with a fixed number of parameters, and values no procedure
				("3" 0 (cwv (lambda () (values 1 2)) add) #false "" 1 load) ("(1 2 3)" 0 (cwv (lambda () (values 1 2 3)) (lambda () r r)) #false "" 1 load)
				("()" 0 (cwv values (lambda () r r)) #false "" 1 load) ("(2 3)" 0 (cwv (lambda () (values 1 2 3)) (lambda (a) r r)) #false "" 1 load)
				("1" 1 (cwv (lambda () (t 1)) 5) #false "" 1 load) ("4" 0 (apply values '(4)) #false "" 1 load)
				("(1 2)" 0 (cwv (lambda () (apply values '(1 2))) (lambda () r r)) #false "" 1 load)
				# at most 64 arguments there
				("0" 0 (forms (define long (lambda (n l) (if (less n 1) l (long (sub n 1) (cons n l))))) (define all (lambda () r r))
					(define main (lambda (sys) (if (write sys (cons (add 47 (car (apply all (long 65 '())))) '())) 0 1)))) #false "" 1 error)
				# internal defines, in the order of dependency there
				("120" 0 ((lambda (a) ((lambda (b) 0) (t 2))) (t 1)) "(let () (define a (begin (t 1) (g))) (define b (t 2)) (define (g) 1) 0)" "210" 0 quiet)))))
