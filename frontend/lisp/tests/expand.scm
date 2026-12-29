# The expander ../expand on small programs, whose core text runs on the machine of the meaning (../source/eval.scm): what the 2 languages
# agree on gives what ya-lisp gives, and the rest what is said here. The machine has no `#let`, so each runs with called lambdas: 1 for a
# `let`, and 1 for each of its names, which is what the `#let`s mean
# Usage: expand.scm, from the root of the tree
(import (owl toplevel) (ya sys) (only (frontend lisp expand program) expand-files) (only (frontend lisp expand print) print-program)
	(only (frontend lisp source reader) program) (only (frontend lisp source eval) gives value->int))

# a value of the machine as one of ya-lisp; a procedure is `procedure`, a typed value `(typed NAME VALUE)`
(define (datum v)
	(case (car v)
		((0) '()) ((1) #false) ((7) #true) ((8 9) (value->int v)) ((2) (cons (datum (cadr v)) (datum (cddr v))))
		((10) (string->symbol (list->string (datum (cdr v))))) ((4) (list->bytevector (cddr v)))
		((11) (let ((name (datum (cadr v))) (x (datum (cddr v)))) (if (and (eq? name 'utf8) (bytevector? x)) (utf8->string x) (list 'typed name x))))
		(else 'procedure)))

# an expression and what ya-lisp says it is
(define-syntax both (syntax-rules () ((_ x ...) (list (cons 'x x) ...))))
(define agreed
	(both
		5 -7 #x1F #\a "text" "a\"b\\c\nλ" #"raw\" #u8(1 255) '() 'a '(1 (b "c\"") . #t)
		(let ((x 1) (y 2)) (list x y)) (let () 3) (let* () 3) (let* ((x 1) (x (+ x 1)) (y x)) (list x y)) (let ((x 1)) (let ((x 2) (y x)) (list x y)))
		(let loop ((i 0) (l '())) (if (= i 3) l (loop (+ i 1) (cons i l))))
		(letrec ((even (lambda (n) (if (= n 0) #t (odd (- n 1))))) (odd (lambda (n) (if (= n 0) #f (even (- n 1)))))) (list (even 7) (odd 7)))
		(let () (define a 1) (define (f x) (g (+ x a))) (define (g x) (* x 10)) (define b (f 1)) (list a b))
		(let () (define (f . xs) xs) (define (g x . xs) (cons xs x)) (list (f) (f 1 2) (g 1) (g 1 2)))
		(begin 1 2 3) (if #f 1) (if '() 1 2)
		(list (cond (#f 1) (else 2)) (cond (#f 1)) (cond (#f 1) (4 => (lambda (x) (+ x 1))) (else 9)) (cond ((= 1 1) 2 3)))
		(map (lambda (x) (case x ((1 2) 'low) ((a #t) 'other) ((()) 'nil) ((9) => (lambda (y) (+ y 1))) (else 'none))) '(1 2 a #t () 9 b))
		(case 5 ((1) 2)) (case (+ 1 1) ((2) 'two) (else 'no)) (case 7 ((1) 2) (else => (lambda (x) x)))
		(list (eqv? 5 5) (eqv? 5 6) (eqv? 536870912 536870912) (eqv? -536870913 -536870913) (eqv? 18446744073709551616 -18446744073709551616) (eqv? 536870912 'a) (eqv? 'a 'a) (eqv? '() #f))
		(memv 536870912 '(a 536870911 536870912 2)) (memv 1 '(2 3)) (assv 536870912 '((1 . 2) (a . 3) (536870912 . 4))) (assv 'b '((a . 1)))
		(list (and) (and 1) (and 1 2 3) (and 1 #f 3) (or) (or 1) (or #f 2) (or #f #f)) (list (when 1 2 3) (when #f 1) (unless #f 2 3) (unless 1 2))
		(let ((f (case-lambda (() 0) ((x) (list x)) ((x y) (list y x)) ((x . r) (cons r x))))) (list (f) (f 1) (f 1 2) (f 1 2 3)))
		(let ((x 5) (l '(1 2))) `(a ,x ,@l ,@(map (lambda (y) (+ y 1)) l) (,x . ,x) . ,l)) `(1 `(2 ,(3 ,(+ 1 3)))) `(1 . ,(+ 1 1)) `,(+ 1 2) `(,@'(1 2))		# the library
		(append) (append '(1)) (append '(1 2) '(3) '() '(4 5)) (reverse '(1 2 3)) (length '(a b c)) (filter pair? '(1 (2) 3 (4))) (fold - 10 '(1 2 3)) (foldr cons 5 '(1 2))
		(list (max 1 2) (max 2 1) (min 1 2) (> 1 2) (> 2 1) (<= 1 1) (<= 2 1) (>= 1 1) (>= 1 2) (not 1) (not #f)) (list-ref '(a b c) 2) (list (any pair? '(1 (2))) (all pair? '(1 (2))))
		(list (equal? '(1 (2 "a")) '(1 (2 "a"))) (equal? "a" "b") (equal? '(1) '(2)) (equal? #u8(1 2) #u8(1 2)) (equal? #u8(1 2) #u8(1 3)) (equal? 'a 5)) (member '(1) '(0 (1) 2)) (assq 'b '((a . 1) (b . 2)))
		(assoc "b" '(("a" . 1) ("b" . 2))) (map str '(0 7 -7 10 99 100 101 -12340 536870911 -536870912)) (str "a" 5 "b" -6) (string->bytes "ab")))

(define (def . names) (str "(define-syntax " (car names) " (syntax-rules (" (cadr names) ") " (caddr names) "))"))
(define swap (def "swap" "" "((_ a b) (let ((tmp a)) (list b tmp)))"))
# (WANTED EXPRESSION TEXT-BEFORE-MAIN ...)
(define said
	(list
		# a name of a program inside of each form of the prelude, for what the form is made of
		'(12 "(let ((if list)) (cadr (if 11 12)))") '((1 2) "(let ((if (lambda (a b c) (list a b)))) (if 1 2 3))")
		'((1 #true) "(let ((if 1) (list 2) (x 3)) (cons (cond (#f x) (x => (lambda (y) (- y 2)))) (cons (and list x if #t) '())))")
		'(3 "(let ((if 1) (it 3) (x 5)) (or #f (car (cons #f 0)) it))") '(3 "(let ((it 3)) (cond ((car (cons #f 0))) (else it)))")
		'(4 "(let ((it 3)) (cond ((car '(1)) => (lambda (x) (+ x it))) (else it)))") '((9 5) "(let ((key 9) (eq? 1)) (case (+ 2 3) ((5) => (lambda (x) (cons key (cons x '())))) (else key)))")
		'(#true "(let ((integer? 1) (= 2) (eqv? 3) (key 4)) (case (* 536870912 1) ((536870912) #t) (else key)))") '(#false "(let ((l '(1))) (eqv? l l))")
		# `case` of ya-lisp compares places, so it finds no large integer
		'((1 3 2 2 2 18446744073709551617 3 3 3 3 3)
			"(map (lambda (x) (case x ((536870912) 1) ((-536870913 5 z) 2) ((18446744073709551616) => (lambda (y) (+ y 1))) (else 3)))
				'(536870912 -536870912 -536870913 5 z 18446744073709551616 18446744073709551615 \"a\" () #f (1)))")
		'((1 2 3) "(let ((append 1) (cons 2) (l '(3)) (car 0) (null? 0)) `(,append ,@(begin `(,cons)) ,@l))")
		'((7 1 2) "(let ((arguments 7) (car 1) (cdr 2) (pair? 3) (null? 4)) ((case-lambda ((x) 0) ((x y) (list arguments x y))) car cdr))")
		'((1 2) "(let ((lambda 1) (let 2)) (list lambda let))") '(6 "(let ((begin (lambda (x) (+ x 1)))) (begin 5))") '(5 "(let ((quote (lambda (x) x)) (a 5)) 'a)")
		'((1 2) "(let loop ((list list) (n 1)) (if (= n 1) (loop list 2) (list 1 n)))") '((typed bind (1 . procedure)) "(let ((bind 5) (typed 6) (_ 7) (cons 8) (x 1)) (do x _))")
		# the words of the forms, bound
		'(#false "(let ((else #f)) (cond (else 1)))") '(1 "(let ((=> #f)) (cond (#t => 1)))") '(2 "(let ((else 2)) (case 5 ((5) else)))")
		# core forms cannot be hidden
		'(2 "(let ((if 1) (quote 2)) (#if (#quote #f) if quote))") '(3 "(#letrec ((f (#lambda (x) (#seq x 3)))) (f 1))")
		# a definition in a body hides too
		'(3 "(let () (define (if a b c) (+ a b)) (if 1 2 9))") '(2 "(let ((x 1)) (define x 2) x)") '((1 5) "(let ((x 1)) (define (f) x) (define y (f)) (let ((x 5)) (list y x)))")
		# macros: what they put in is not seen, and means what it meant where they were defined
		(list '(2 1) "(let ((tmp 1) (other 2)) (swap tmp other))" swap) (list '(2 1) "(let ((let 1) (list 2)) (swap let list))" swap)
		(list '(1 5) "(let ((if 5) (list 6)) (my-or #f (cons 1 (cons if '()))))" (def "my-or" "" "((_ a b) (let ((t a)) (if t t b)))"))
		(list 3 "(let ((t 3)) (my-or #f t))" (def "my-or" "" "((_) #f) ((_ a) a) ((_ a b ...) (let ((t a)) (if t t (my-or b ...))))"))
		(list '(1 (2 3) 4 (5 6)) "(flat (1 2 3) (4 5 6))" (def "flat" "" "((_ (a b ...) ...) (all-of (a (b ...)) ...))") (def "all-of" "" "((_ (a b) ...) (append (list a 'b) ...))"))
		(list '(1 2 3 4 0) "(flat (1 2) () (3 4))" (def "flat" "" "((_ (a ...) ...) '(a ... ... 0))")) (list '((1 2) 3) "(but-last 1 2 3)" (def "but-last" "" "((_ a ... b) '((a ...) b))"))
		(list '(1 2 . 3) "(dotted 1 2 . 3)" (def "dotted" "" "((_ a ... . r) '(a ... . r))")) (list '((1 a) (2 a)) "(with a 1 2)" (def "with" "" "((_ x y ...) '((y x) ...))"))
		(list '(yes no no) "(let ((x 1)) (list (is =>) (is x) (let ((=> 1)) (is =>))))" (def "is" "=>" "((_ =>) 'yes) ((_ x) 'no)"))
		(list '(1 ...) "(dots 1)" (def "dots" "" "((_ a) '(a (... ...)))")) (list '(2 1) "(turn 1 2)" "(define-syntax turn (syntax-rules ::: () ((_ a b :::) '(b ::: a))))")
		(list '(5 7) "(let ((x 5)) (make get x) (list (get) (let ((x 7)) x)))" (def "make" "" "((_ name e) (define-syntax name (syntax-rules () ((_) e))))"))
		(list '(1 10) "(let ((y 1)) (define-both a b 10) (list y (b)))" (def "define-both" "" "((_ a b e) (begin (define y e) (define a y) (define (b) y)))"))
		'((3 2 2) "(let ((x 1)) (define-syntax two (syntax-rules () ((_ e) (list y e e)))) (define y 3) (two (+ x 1)))")
		# a macro of the top level names what is defined behind it, and a definition by a macro sees that too
		(list 7 "(m)" (def "m" "" "((_) (later))") "(define (later) 7)") (list 8 "b" (def "d" "" "((_ n) (define (n) (later)))") "(d f)" "(define (later) 8)" "(define b (f))")
		(list 1 "(f)" (def "m" "" "((_ n) (begin (define hidden 1) (define (n) hidden)))") "(m f)" "(define hidden 2)") (list 2 "hidden" (def "m" "" "((_ n) (begin (define hidden 1) (define (n) hidden)))") "(m f)" "(define hidden 2)")
		# names of primitives and of the library at the top
		'((1 (3)) "(list (car 5) (cdr '(2 3)))" "(define (car x) 1)") '((1 2) "(append 1 2)" "(define (append a b) (list a b))") '((1 . 4) "(cons 1 (let ((car 4)) car))" "(define (list x) x)")
		'(3 "(cond (#f 1) (else (if 1 2)))" "(define (if a b) (+ a b))") '((3 4) "(let ((x~1 3)) (define x 4) (let ((y x)) (let ((x x~1)) (list x y))))" "(define x 1)")
		# the core form, and values that name what their `let` binds
		'(3 "(#let x 1 (+ x 2))") '((1 2) "(let ((x 1)) (#let y x (#let x 2 (list y x))))") '((2 1 (2 1)) "(let ((x 1) (y 2)) (let ((x y) (y x)) (list x y (let ((x x) (y y)) (list x y)))))")
		# records
		'((typed point (1 2)) "(point 1 2)" "(define-record-type point (point x y) point? (x px) (y py))")
		'((#true #false #false 1 2) "(let ((p (make 2 1))) (list (point? p) (point? 5) (point? \"a\") (px p) (py p)))" "(define-record-type point (make y x) point? (x px) (y py))")
		'((3 4) "(let () (define-record-type r mk #f (x rx) (y ry)) (let ((r (mk 3 4))) (list (rx r) (ry r))))") '((typed r (1)) "(r 1)" "(define-record-type r r r? x)")
		# actions
		'((typed bind ((typed pure 1) . procedure)) "(do (<- x (pure 1)) (pure x))") '((typed pure 1) "(do (pure 1))") '((typed pure 1) "(do (cond (#f (pure 2)) (else (pure 1))))") '((typed pure 1) "(do (case 5 ((1) (pure 2)) (else (pure 1))))")
		'((typed pure 1) "(do (let loop ((i 0)) (if (< i 3) (loop (+ i 1)) (begin (when #f 2) (pure 1)))))") '((typed pure 1) "(do (or #f (and #t #f) (pure 1)))") '((typed pure #false) "(do (pure (and #f 1)))")
		(list (list 'a (string->symbol ".") 'b) "'(a |.| b)") '((3 2) "((lambda (a |.| b) (list b |.|)) 1 2 3)") '(2 "(let ((|.| 2)) |.|)") '((1 unquote) "'(1 unquote)") '((typed op (write #u8(65))) "(write #u8(65))")
		'(1 "(let ((<- 1)) <-)")
		'(3 "(cond (#f 1) (3) (else 4))") '(() "()") '((-1 0) "(list -1 -0)") '(quote "'quote") '((quote a) "''a") '(#true "(eqv? 2 2)")))

# `(WANTED WORDS EXPRESSION)`: each form of the prelude with the name x in its arguments, which is 5 there; the result has to stay when
# x is any of `names` but one of the WORDS, those that the expression uses itself
(define forms
	'((5 (lambda) ((lambda (y) x) 1)) (5 (if) (if #t x 1)) (5 (if) (if #f 1 x)) ((5 . 5) (let cons) (let ((y x)) (cons x y))) (5 (let) (let ((x x)) x)) (5 (let*) (let* ((y x) (z y)) z))
		(5 (letrec lambda) (letrec ((f (lambda () x))) (f))) (5 (letrec*) (letrec* ((y x) (z y)) z)) (5 (let loop l if null? cdr quote) (let loop ((l '(1 2))) (if (null? l) x (loop (cdr l)))))
		(5 (let define) (let () (define (f) x) (define y (f)) y)) (5 (begin) (begin 1 x)) (5 (cond) (cond (#f 1) (x))) (5 (cond else) (cond (#f 1) (else x)))
		((5 . 1) (cond => lambda cons) (cond (1 => (lambda (y) (cons x y))))) (6 (cond => lambda + car quote) (cond ((car '(1)) => (lambda (y) (+ x y)))))
		(5 (case else +) (case (+ 1 1) ((1) 0) ((2 3) x) (else 1))) (5 (case else) (case x ((1) 0) (else x))) (5 (case => else lambda) (case x ((1) 0) (else => (lambda (y) y))))
		(5 (and) (and 1 x)) (5 (or) (or #f x)) (5 (or car quote) (or (car '(#f)) (car '(#f)) x)) (5 (when) (when #t 1 x)) (5 (unless) (unless #f x)) (#false (unless) (unless x 1))
		(5 (case-lambda) ((case-lambda ((y) 0) ((y z) x)) 1 2)) ((1 2) (case-lambda) ((case-lambda ((y) 0) (y y)) 1 2)) ((1 5 1 2 5 a) (quasiquote unquote unquote-splicing quote) `(1 ,x ,@'(1 2) ,x a))
		((typed bind (5 . procedure)) (do) (do x x)) ((typed bind (5 . procedure)) (do <-) (do (<- y x) y)) (5 (do) (do x))
		((typed r (5 1)) (let define-record-type) (let () (define-record-type r (mk a b) r? (a get-a) (b get-b)) (mk x 1)))
		(5 (let define-record-type) (let () (define-record-type r (mk a) r? (a get)) (get (mk x))))
		((5 . 2) (let define-syntax syntax-rules cons) (let () (define-syntax m (syntax-rules () ((_ e) (let ((t 2)) (cons e t))))) (m x)))))
(define names
	'(x if list lambda let quote define begin cond else => case or do <- car cdr cons null? pair? eq? typed typed? type-name inner error append it key arguments record loop l r _ t
		pure bind op values unquote quasiquote main fold ~ y~1))
# X as the reader takes it: `str*` puts a mark before a list
(define (written x) (let ((s (str* x))) (if (pair? x) (substring s 1 (string-length s)) s)))
(define (replaced from to e) (cond ((pair? e) (cons (replaced from to (car e)) (replaced from to (cdr e)))) ((eq? e from) to) (else e)))
(define renamed
	(foldr
		(λ (c l) (append (map (λ (n) (cons (str "((#lambda (" n ") " (written (replaced 'x n (caddr c))) ") 5)") (car c))) (filter (λ (n) (not (memq n (cadr c)))) names)) l))
		'() forms))
# the core text of the expression E behind the forms BEFORE
(define (texts fs) (map (λ (f) (cons f (string->bytes (read-file-string fs f)))) '("frontend/lisp/library/list.scm" "frontend/lisp/library/io.scm")))
(define (definitions library e before)
	(expand-files (append library (list (cons "test" (string->bytes (str (foldr (λ (a b) (str a "\n" b)) "" before) "(define main " e ")\n")))))))
# E with a `let` for each name
(define (single e)
	(case (car e)
		((var quote) e)
		((lambda) (list 'lambda (cadr e) (single (caddr e))))
		((letrec) (list 'letrec (map (λ (b) (list (car b) (single (cadr b)))) (cadr e)) (single (caddr e))))
		((let) (foldr (λ (b body) (list 'let (list (car b)) body (single (cdr b)))) (single (caddr e)) (zip cons (cadr e) (cdr (cddr e)))))
		(else (cons (car e) (map single (cdr e))))))
(define (value core)
	(let ((p (program (string->bytes core))))
		(if (eq? (car p) 'no) (list 'no-program (cdr p)) (let ((v (gives p 100000))) (if v (datum v) 'no-value)))))

(define (main sys)
	(let ((library (texts (sys-fs sys))))
		(define (check library e before want)
			(let ((ds (definitions library e before)))
				(define (gives? ds)
					(lets ((text (print-program ds #true)) (got (value text)))
						(or (equal? got want) (begin (debug-print "expand: " e " gives " (str* got) ", not " (str* want) "\n" text) #false))))
				(and (gives? ds) (gives? (map (λ (d) (list (car d) (single (cadr d)))) ds)))))
		(define results
			(append (map (λ (c) (check library (written (car c)) '() (cdr c))) agreed)
				(append (map (λ (c) (check library (cadr c) (cddr c) (car c))) said) (map (λ (c) (check '() (car c) '() (cdr c))) renamed))))
		(debug-print "expand: " (length (filter (λ (r) r) results)) " of " (length results) " programs give what they should")
		(if (all (λ (r) r) results) 0 1)))
