# Texts that are programs, and texts that are none, by (frontend lisp source reader)
(import (owl toplevel) (only (frontend lisp source reader) program read-text text->chars))

(define (sym s) (cons 10 (text->chars s)))
(define (utf8 . octets) (ilist 11 (sym "utf8") 4 'seq octets))
(define (datums . l) (foldr (λ (d r) (ilist 2 d r)) '(0 . 0) l))
(define (octets . l) (ilist 4 'seq l))
(define main-is "(define main (#quote 0))")

# (TEXT DATUM ...)
(define read
	(list
		(list "#t #true #f #false" '(7 . 0) '(7 . 0) '(1 . 0) '(1 . 0))
		(list "#x-1F #x+f #b101 #o17 #d-0 #xFf" '(9 . 30) '(8 . 15) '(8 . 5) '(8 . 15) '(8 . 0) '(8 . 255))
		(list "#u8(0 255)#u8() #u8( # x\n #x10)" (octets 0 255) (octets) (octets 16))
		(list "\"aλ😀\" \"\" \"\\x3bb;\" #\"\\n\"" (utf8 97 206 187 240 159 152 128) (utf8) (utf8 206 187) (utf8 92 110))
		(list "#if #quote|a|#seq" (sym "#if") (sym "#quote") (sym "a") (sym "#seq"))
		(list "|#if| || |a b|" (sym "#if") (sym "") (sym "a b"))
		(list "(a . b)(#t(a)#f)" (ilist 2 (sym "a") (sym "b")) (datums '(7 . 0) (datums (sym "a")) '(1 . 0)))
		(list "'a `b ,c ,@d" (datums (sym "quote") (sym "a")) (datums (sym "quasiquote") (sym "b")) (datums (sym "unquote") (sym "c"))
			(datums (sym "unquote-splicing") (sym "d")))
		(list "#\\a #\\λ #\\space -12 +3 -0 007" '(8 . 97) '(8 . 955) '(8 . 32) '(9 . 11) '(8 . 3) '(8 . 0) '(8 . 7))
		(list "#| a # | b |#1# c" '(8 . 1))
		(list "#t#f a#d1#" '(7 . 0) '(1 . 0) (sym "a") '(8 . 1))))
(define unread
	'("#foo" "1/2" "#u8(256)" "#u8(-1)" "#u8(a)" "#u8(1 . 2)" "#u8 (1)" "#u8" "#u(1)" "#(1)" "#n" "#null" "#T" "#TRUE" "#b2" "#x" "#x+" "#x--1" "#x1/2" "#o8" "#d1.5" "#quotes" "#IF"
		"#1" "#_a" "#)" "#u8(1" "\"\\q\"" "+i" "1a" "(. a)" "(a . )" "(a . b c)" ")" "'" "#| |" "\"" "\"\\xd800;\"" "a[b]" "{" ";"))

(define x (sym "x"))
(define f (sym "f"))
(define g (sym "g"))
(define (prim n) (ilist 1 6 n))
(define (var x) (cons 0 x))
(define (call . es) (cons 5 (foldr (λ (e r) (ilist 7 e r)) '(6 . 0) es)))
(define (lam x e) (ilist 2 (ilist 2 x '(0 . 0)) e))
(define (binding x a e) (call (lam x e) a))
(define end (var (sym "main")))
# (TEXT EXPRESSION)
(define programs
	(list
		(list main-is (binding (sym "main") '(1 8 . 0) end))
		(list "(define main (#lambda (f) (#if (f) (#seq f (#quote (#if . #t))) (#letrec ((g (#lambda x car))) g))))"
			(ilist 3
				(list 'set 0 (sym "main")
					(ilist (ilist 2 f '(0 . 0)) 4 (call (var f)) (ilist 8 (var f) 1 2 (sym "#if") '(7 . 0))
						3 (list 'set 0 g (ilist (cons 1 x) (prim 1))) (var g)))
				end))
		# 2 procedures that see each other, a value, and 1 more procedure
		(list "(define f (#lambda (x) (g x))) (define g (#lambda (x) (f x))) (define x (f g)) (define main (#lambda (g) x))"
			(ilist 3
				(list 'set (list 'set 0 g (ilist (ilist 2 x '(0 . 0)) (call (var f) (var x)))) f (ilist (ilist 2 x '(0 . 0)) (call (var g) (var x))))
				(binding x (call (var f) (var g)) (ilist 3 (list 'set 0 (sym "main") (ilist (ilist 2 g '(0 . 0)) (var x))) end))))
		# a primitive may be hidden in a lambda, and `define` is a name there
		(list "(define main (#lambda (car define . values) (car define values)))"
			(ilist 3
				(list 'set 0 (sym "main")
					(ilist (ilist 2 (sym "car") 2 (sym "define") 1 (sym "values")) (call (var (sym "car")) (var (sym "define")) (var (sym "values")))))
				end))))
# (WHY TEXT): behind each stands a good definition of `main`, but for `main`
(define refused
	'((main "") (main "(define x (#quote 1))")
		(unbound "(define f (#lambda () (g))) (define a (f)) (define g (#lambda () a))") (unbound "(define a a)") (unbound "(define a b) (define b (#quote 1))") (unbound "(define a (set! a))")
		(twice "(define a (#quote 1)) (define a (#quote 1))") (twice "(define f (#lambda () f)) (define f (#lambda () f))") (twice "(define a (#quote 1)) (define a (#lambda () a))")
		(twice "(define f (#lambda () f)) (define a f) (define f (#lambda () f))") (twice "(define main (#lambda x x))")
		(twice "(define car (#quote 1))") (twice "(define inner (#lambda (x) x))") (twice "(define f (#lambda (x x) x))") (twice "(define f (#lambda () (#letrec ((g (#lambda () g)) (g (#lambda () g))) g)))")
		(form "(define a 5)") (form "(define a \"abc\")") (form "(define a #t)") (form "(define a ())") (form "5") (form "(car (#quote (1)))") (form "(define a (car . car))")
		(form "(define a)") (form "(define a car car)") (name "(define (f x) x)") (form "(define a (#if car car))") (form "(define a (#quote))") (form "(define a (#seq car))")
		(form "(define a (#lambda))") (lambda "(define a (#letrec ((f car)) f))") (name "(define a #if)") (name "(define #if car)")(name "(define |#a| car)") (name "(define a (#lambda (#if) car))")
		(name "(define a (|#foo| car))") (name "(define a (#lambda 1 car))") (datums "(define a (#foo car))") (datums "(")))

(define (check what ok? of l)
	(let ((bad (remove ok? l))) (for-each (λ (t) (debug-print "not " what ": " t " gives " (of t))) bad) (debug-print (length l) " texts are " what) (null? bad)))
(define (read-of t) (read-text (string->bytes (car t))))
(define (program-of t) (program (string->bytes t)))
(define (refusal t) (program-of (if (eq? (car t) 'main) (cadr t) (str (cadr t) "\n" main-is))))

(define (main sys)
	(lets
		((a (check "read" (λ (t) (equal? (read-of t) (apply datums (cdr t)))) read-of read))
			(b (check "not read" (λ (t) (not (read-text (string->bytes t)))) (λ (t) (read-text (string->bytes t))) unread))
			(c (check "programs" (λ (t) (equal? (program-of (car t)) (cadr t))) (λ (t) (program-of (car t))) programs))
			(d (check "refused" (λ (t) (let ((e (refusal t))) (and (eq? (car e) 'no) (let ((why (cadr e))) (eq? (if (pair? why) (car why) why) (car t)))))) refusal refused)))
		(if (and a b c d) 0 1)))
