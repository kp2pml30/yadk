# Texts for check.sh, from the root of the tree
#   texts.scm programs DIR COUNT SEED: DIR/N.core, DIR/N.today, its records by the pass in SX, and DIR/N.let, the same program with `#let` for its called
#     lambdas. These are some by hand, `elves` and `ends` of ../../tests/programs.scm and COUNT random ones
#   texts.scm taken DIR COUNT SEED: DIR/N.yes and DIR/N.no, which `lps-text` takes or not: by hand, each octet behind each start of a token, and COUNT
#     changed ones. DIR/hereN.yes have `#let`, which only the reader takes. It prints how many there are, and how many of those by hand are taken and not
#   texts.scm limits DIR: DIR/N.yes at a limit, DIR/N.no 1 beyond it
#   texts.scm shapes DIR OCTETS: DIR/NAME, about as long, each the worst for something
(import (owl toplevel) (ya sys) (only (bootstrap sx lang sx) nat->number) (only (frontend lisp push text) lps-text) (only (frontend lisp push read) lps-read)
	(only (frontend lisp tests runtime) nats runtime) (only (frontend lisp tests programs) elves ends random-program)
	(only (frontend lisp tests push) pusher run-pushed) (only (frontend lisp source eval) calm) (only (frontend lisp expand read) read-datums)
	(only (frontend lisp expand scope) plain) (only (frontend lisp expand print) print-program) (only (backend baseline tests dialect) dialect-records-of)
	(only (backend baseline tests records) pick choose next))

(define (joined l) (foldr (λ (a b) (if (equal? b "") a (str a " " b))) "" l))
(define (times n s) (list->string (foldr append '() (map (λ (_) (string->list s)) (iota 0 1 n)))))
# (F I) for each I below N
(define (each n f) (list->string (foldr (λ (i l) (append (string->list (f i)) l)) '() (iota 0 1 n))))
(define (main-is e) (str "(define main " e ")\n"))

# -- Core text as an expression of ../../expand, and there `let` for the calls of lambdas

(define (within? x t) (or (eq? x t) (and (pair? t) (or (within? x (car t)) (within? x (cdr t))))))
# a `let` for each name, or the call CALL if a value could see the name of another one
(define (lets-of xs es body call)
	(if (any (λ (x) (any (λ (e) (within? x e)) (cdr es))) xs) call
		(foldr (λ (b e) (list 'let (list (car b)) e (cdr b))) body (zip cons xs es))))
(define (hash s) (string->symbol (str "#" s)))
(define (expression d)
	(cond
		((not (pair? d)) (list 'var d))
		((eq? (car d) (hash "quote")) (list 'quote (cadr d)))
		((eq? (car d) (hash "lambda")) (list 'lambda (cadr d) (expression (caddr d))))
		((eq? (car d) (hash "letrec")) (list 'letrec (map (λ (b) (list (car b) (expression (cadr b)))) (cadr d)) (expression (caddr d))))
		((eq? (car d) (hash "if")) (cons 'if (map expression (cdr d))))
		((eq? (car d) (hash "seq")) (cons 'seq (map expression (cdr d))))
		(else
			(let ((es (map expression d)))
				(if (and (eq? (caar es) 'lambda) (list? (cadr (car es))) (pair? (cdr es)) (= (length (cadr (car es))) (length (cdr es))))
					(lets-of (cadr (car es)) (cdr es) (caddr (car es)) (cons 'call es))
					(cons 'call es))))))
(define (with-lets text)
	(print-program (map (λ (d) (let ((d (plain d))) (list (cadr d) (expression (caddr d))))) (read-datums "text" (string->bytes text))) #false))

# -- Programs that print a value, with `show` of ../../tests/programs.scm: data as the reader finds them, long blocks and long calls

(define shows
	(let ((l (reverse (string->list (cadr (car ends)))))) (list->string (reverse (let loop ((l (cdr l))) (if (eq? (car l) #\newline) l (loop (cdr l))))))))
(define (shown e) (str shows (main-is (str "(send (show " e " (#quote ())))"))))
(define (called names values body) (str "((#lambda (" (joined names) ") " body ") " (joined values) ")"))
(define (name i) (str "x" i))
(define by-hand
	(append
		(map (λ (d) (shown (str "(#quote " d ")")))
			'("(1 . 2)" "(1 . (2 . (3 . ())))" "(1 2 . 'a)" "('a . '(b))" "''a" "(\"\" \"a\" \"12345678\" . \"123456789\")" "#u8()" "#u8(255 0 1 2 3 4 5 6 7)" "(#u8(1) . #u8(2))" "(#true #false #t . #f)"
				"(-0 +5 -536870912 536870911 007)" "(() (()) ((() . ())))" "(#if quote define values)" "# )\n(1 # (\n2)" "\"# (\n\""
					"('\"a\" '#u8(1 2) ''\"\" . '#u8())"))
		(map shown
			(list
				(foldr (λ (i e) (called (list (name i)) (list (if (= i 0) "(#quote 0)" (if (= 0 (modulo i 7)) (str "(+ " (name (- i 1)) " (#quote 1))") (name (quotient i 2))))) e))
					"(cons x0 (cons x1 (cons x49 (cons x98 (#lambda () x97)))))" (iota 0 1 100))
				(called '("f" "t") '("(#quote #f)" "(#quote #t)") (foldr (λ (i e) (str "(#if " (if (= i 99) "t" (if (= 0 (modulo i 9)) "(null? t)" "f")) " (#quote " i ") " e ")")) "f" (iota 0 1 100)))
				(called '("a") '("(#quote 1)") (foldr (λ (i e) (str "(#seq " (if (= 0 (modulo i 9)) "(cons a a)" "a") " " e ")")) "a" (iota 0 1 100)))
				(called '("list" "x") '("(#lambda r r)" "(#quote 3)")
					(str "(cons (list) (list" (each 396 (λ (i) (case (modulo i 5) ((0) " x") ((1) (str " (+ x (#quote " i "))")) ((2) (str " (#quote " i ")")) ((3) " (list x x)") (else " (car (list (list) x))")))) "))"))
				# a name that another one hides, and is back behind it
				(called '("x" "y") '("(#quote 1)" "(#quote 2)")
					(str "(cons " (called '("x") '("y") "(cons x y)") " (cons x (#letrec ((y (#lambda (x . z) (cons x z))) (z (#lambda () (y x x)))) (cons (z) (y x)))))"))))))

# whether TEXT ends: one that goes on takes all memory, as there is no collector here
(define (ends-soon? pushed text) (not (eq? (caar (run-pushed (pushed (string->bytes text)) calm 100000)) 'fuel)))

# -- What the pass in SX takes. An integer that has no 30 bits is refused with the records

(define (large? d)
	(and (pair? d) (if (memq (car d) '(ldInt ldNeg)) (>= (nat->number (cadr d)) (expt 2 29)) (or (large? (car d)) (large? (cdr d))))))
(define (takes? octets)
	(let ((l (nats octets))) (and (pair? (lps-text l)) (not (large? (cadr (lps-read l)))))))

(define texts
	(append
		(map main-is
			'("(typed (#quote pure) (#quote 1))" "car" "(#lambda (x) x)" "(#lambda x x)" "(#lambda () car)" "(#lambda x . (x))" "(#letrec () (#quote 5))" "(#quote (1 . 2))" "(#quote (1 2 . (3)))"
				"((#lambda (x . (y)) (cons y x)) (#quote (1 2 . 3)) . ((#quote #t)))" "(eqv?(#quote a)(#quote a))" "(#lambda (quote) 'a)" "(#lambda 'a (quote a))" "(#lambda ('a) a)"
				"(#letrec ('(#lambda () car)) quote)" "(#quote 'a)" "(#quote ''(a 'b))" "(#quote ('a . 'b))" "(#quote (a . #u8(1 2)))" "(#quote #u8(-0 007 255))" "(#quote #u8())"
				"(#quote '#lambda)" "(#quote (#t #true #f #false #if))" "(#quote (+ - 1 +1 -1 -0 +a -> a1))" "(#quote ...)" "(#quote -536870912)" "(#quote \"\")" "(#quote(\"a b\"\"c\"))"
				"(#seq car cdr)" "(#if car car car)" "(#lambda (define car #quote) car)" "(#lambda (define values) (define values))" "((#quote 5))" "# a\n #b\n car #\n"
				"(#quote '\"a\")" "(#quote ''#u8(1 2))" "(#quote ('\"\" . '#u8()))"
				# none of these is an expression, or a program
				"(#let)" "(#let x)" "(#let x car)" "(#let x car car car)" "(#let x car . x)" "(#let #if car car)" "(#let #let car car)" "(#let (x) car x)" "(#let 5 car car)"
				"(#let 'a car car)" "(#let x x car)" "(#let x (#let y car y) y)" "#let" "(#seq #let car)" "(#lambda (#let) car)"
				"'a" "values" "(values)" "(apply car (#quote ((1))))" "call-with-values" "()" "1" "\"a\"" "#t" "#if" "#quote" "(#quote)" "(#quote a b)" "(#quote . a)" "(#quote a . b)"
				"(#lambda (x x) x)" "(#lambda (x . x) x)" "(#lambda (#if) car)" "(#lambda #t car)" "(#lambda (x))" "(#lambda (x) x x)" "(#lambda 5 car)" "(#lambda (5) car)" "(#lambda)"
				"(#if car car)" "(#if car car car car)" "(#seq car)" "(#seq car car car)" "(#letrec car car)" "(#letrec ((f car)) f)" "(#letrec ((f (#lambda () f)) (f (#lambda () f))) f)"
				"(#letrec ((f)) car)" "(#letrec ((f (#lambda () f) f)) f)" "(#letrec (f) car)" "(#letrec ((5 (#lambda () car))) car)" "(#letrec (()) car)" "(#letrec ((f (#lambda ()))) car)"
				"(car . cdr)" "(car car . cdr)" "(#lambda x . car)" "(car (#lambda x . car))" "(#foo 1)" "nothing" "(nothing)" "(#lambda (x) (y))" "(#quote #foo)" "(#quote #u8(256))" "(#quote #u8(-1))" "(#quote #u8(a))"
				"(#quote #u8((1)))" "(#quote #u8(1 . 2))" "(#quote #u8)" "(#quote #u8x)" "(#quote #u8 (1))" "(#quote #u8('1))" "(#quote #u8(\"\"))" "(#quote +i)" "(#quote (-I))"
				"(#quote 1a)" "(#quote 1+)" "(#quote a.b)" "(#quote (. a))" "(#quote (a .))" "(#quote (a . b c))" "(#quote (a . . b))" "(#quote . (a . b))" "(#quote (a .b))"
				"(#quote (a . 'b 'c))" "(#quote ('))" "(#quote (' . a))" "(#quote a'b)" "(#quote \"\\n\")" "(#quote \"é\")" "(#quote é)" "(#quote (a ; b))" "(#quote [a])" "(#quote |a|)"
				"(#quote 536870912)" "(#quote -536870913)" "(#quote 99999999999999999999999999999999)" "(#quote \"a)" "(#quote '" "(#if (car) (cdr) nothing)"))
		(list "" "\n" "main" "(" ")" "(define main car))" "((define main car)" "(define main)" "(define main car cdr)" "(define main . (car))" "(define main . car)" "(define main . (car . cdr))"
			"(define car cdr)(define main car)" "(define values cdr)(define main car)" "(define eqv? (#lambda () car))(define main car)" "(define quote car)(define main 'quote)"
			"(define quote (#lambda (x) x))(define main 'quote)" "(define main main)" "(define a b)(define b car)(define main a)" "(define f (#lambda () main))(define main (f))"
			"(define f (#lambda () g))(define a (f))(define g (#lambda () f))(define main a)" "(define f (#lambda () g))(define g (#lambda () a))(define a (f))(define main a)"
			"(define f (#lambda () g))(define g (#lambda () f))(define a (f))(define b a)(define h (#lambda (a) (b a)))(define main (h a))" "(define main car)(define main cdr)"
			"(define f (#lambda () car))(define f (#lambda () car))(define main car)" "(define f (#lambda () car))(define a car)(define f (#lambda () car))(define main car)"
			"(define #if car)(define main car)" "(define #if (#lambda () car))(define main car)" "(define (f) car)(define main car)" "(define 'a car)(define main car)" "(define \"a\" car)(define main car)"
			"(define define car)(define main define)" "(define main car)car" "(define main car)(car)" "((define main car))" "(define f (#lambda))(define main car)" "(define f (#lambda . x))(define main car)"
			"(define f #lambda)(define main car)" "(define utf8 car)(define Ok utf8)(define main Ok)" "(define main car)#" "(define main car)# a" "(define main car)'" "(define main car)." "(define main car)a"
			"(define main (cons (#quote (1 . 2)) (#lambda (a b . c) (#if a (#letrec ((f (#lambda x (f #u8(1))))) \"s\") 'c))))")))
# what the reader takes and the pass doesn't
(define taken-here (map main-is '("(#quote #let)" "(#quote (a '#let . #let))" "(#let x car x)" "(#let car cdr car)" "(#let x car (#let x x x))")))
# what is being read behind each of these is another thing each time; then the end of a program
(define starts '("" "#" "# a" "(a ." "#t" "+""12" "a1" "\"a" "'" "#u8(1" "#u8" "#fals"))
(define octet-texts
	(foldr append '()
		(map (λ (s) (map (λ (c) (append (string->bytes (str "(define main (#quote (b " s)) (cons c (string->bytes " c)))")))) (iota 0 1 256))) starts)))
# an octet changed, left out, put in, or the end cut off; now and then twice
(define (changed l s)
	(lets
		((n (length l)) (at s (pick s n)) (c s (choose s (string->bytes "()'\"#.+-19 \nau8#t"))) (way s (pick s 5)) (again s (pick s 4))
			(l (case way ((0) (take l at)) ((1) (append (take l at) (list-tail l (+ at 1)))) ((2) (append (take l at) (cons c (list-tail l at)))) (else (append (take l at) (cons c (list-tail l (+ at 1))))))))
		(if (and (= again 0) (pair? l)) (changed l s) (values l s))))

# -- Limits

(define (nested n e) (str (times n "(#let a x ") e (times n ")")))
(define limits
	(let
		((same (λ (name f) (λ (n) (list (list name 'yes (f n)) (list name 'no (f (+ n 1))))))))
		(foldr append '()
			(list
				((same "arguments" (λ (n) (str "(define f (#lambda r r))" (main-is (str "(f" (times n " f") ")"))))) 400)
				((same "waiting" (λ (n) (str "(define f (#lambda r r))" (main-is (str "(f" (times (- n 1) " f") "(f))"))))) 397)
				((same "outwards" (λ (n) (str "(define x car)" (main-is (nested n "x"))))) 400)
				((same "outwards-top" (λ (n) (str "(define x car)" (each n (λ (i) (str "(define y" i " car)"))) (main-is "x")))) 400)))))

# -- Shapes

# N words with a common start of LENGTH letters
(define (names n length) (each n (λ (i) (str (times length "a") i " "))))
(define (shapes n)
	(define (of size) (max 1 (quotient n size)))
	(list
		(cons "words" (main-is (str "(#quote (" (each (of 7) (λ (i) (str "a" i " "))) "))"))) (cons "long-words" (main-is (str "(#quote (" (names (of 66) 60) "))")))
		(cons "a-word" (main-is (str "(#quote " (times n "a") ")"))) (cons "a-string" (main-is (str "(#quote \"" (times n "a") "\")"))) (cons "strings" (main-is (str "(#quote (" (times (of 2) "\"\"") "))")))
		(cons "octets" (main-is (str "(#quote #u8(" (times (of 2) "1 ") "))"))) (cons "numbers" (main-is (str "(#quote (" (times (of 2) "1 ") "))"))) (cons "notes" (str (times (of 4) "# a\n") (main-is "car")))
		(cons "opens" (main-is (str "(#quote " (times (of 2) "(") (times (of 2) ")") ")"))) (cons "empty" (main-is (str "(#quote (" (times (of 2) "()") "))"))) (cons "marks" (main-is (str "(#quote " (times n "'") "a)")))
		(cons "calls-of-quote" (main-is (str "(#lambda (quote a) " (times n "'") "a)")))
		(cons "spaces" (str (times n " ") (main-is "car")))
		(cons "calls" (main-is (str (times (of 5) "(car ") "car" (times (of 5) ")")))) (cons "heads" (main-is (str "(#lambda (a) " (times (of 2) "(") "a" (times (of 2) ")") ")")))
		(cons "operands" (main-is (str "(#lambda (a) " (times (of 1204) (str "(#seq (a" (times 396 "(a)") ") ")) "a" (times (of 1204) ")") ")")))
		(cons "ifs" (main-is (str "(#lambda (a b) " (times (of 12) "(#if a b ") "a" (times (of 12) ")") ")"))) (cons "ifs-of-calls" (main-is (str "(#lambda (a) " (times (of 16) "(#if (a) (a) ") "a" (times (of 16) ")") ")")))
		(cons "sequence" (main-is (str "(#lambda (a) " (times (of 9) "(#seq a ") "a" (times (of 9) ")") ")")))
		(cons "groups" (str (each (of 28) (λ (i) (str "(define f" i "(#lambda()f" i "))"))) (main-is "car")))
		(cons "letrec" (main-is (str "(#letrec (" (each (of 24) (λ (i) (str "(f" i "(#lambda()f" i "))"))) ") car)")))
		(cons "parameters" (main-is (str "(#lambda (" (each (of 7) (λ (i) (str "a" i " "))) ") a0)")))
		# environments, as many as there may be, with a use from the inside of the outermost name
		(cons "lets" (main-is (str "(#lambda (x) " (times (of 4500) (str "(#seq " (nested 399 "x") " ")) "x" (times (of 4500) ")") ")")))
		(cons "far" (main-is (str "(#lambda (x quote) " (nested 380 (str (times (of 1200) (str "(#seq (x " (times 396 "'x ") ") ")) "x" (times (of 1200) ")"))) ")")))
		(cons "far-pairs" (main-is (str "(#lambda (x quote) " (nested 380 (str (times (of 1000) (str "(#seq (x " (times 198 "'x(x)") ") ")) "x" (times (of 1000) ")"))) ")")))
		(cons "far-marks"(main-is (str "(#lambda (x quote) " (nested 380 (str (times n "'") "x")) ")")))
		(cons "definitions" (str (each (min 390 (of 15)) (λ (i) (str "(define a" i " car)"))) (main-is "a0")))))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (fs (sys-fs sys)) (dir (cadr args)) (what (car args)))
		(define (number i) (string->number (list-ref args i) 10))
		(define (save name l) (if (not (write-file fs (str dir "/" name) l)) (error "texts: cannot write" name)))
		(define (numbered l f) (for-each (λ (c) (f (car c) (cdr c))) (zip cons (iota 0 1 (length l)) l)))
		(cond
			((string=? what "programs")
				(lets ((count (number 2)) (seed (number 3)) (run (runtime fs)) (pushed (pusher fs))
						(random (filter (λ (t) (ends-soon? pushed t)) (map (λ (i) (random-program seed i)) (iota 0 1 count)))) (l (append by-hand (append elves (append (map cadr ends) random)))))
					(numbered l
						(λ (i t)
							(save (str i ".core") (string->bytes t))
							(save (str i ".today") (dialect-records-of run (cadr (lps-text (nats (string->bytes t))))))
							(save (str i ".let") (string->bytes (with-lets t)))))
					(write-stdout sys (str (length l) "\n"))))
			((string=? what "taken")
				(lets ((bases (map string->bytes (filter (λ (t) (takes? (string->bytes t))) texts))))
					(define (changes n s) (if (= n 0) '() (lets ((l s (choose s bases)) (l s (changed l s))) (cons l (changes (- n 1) s)))))
					(define l (append (map string->bytes texts) (append octet-texts (changes (number 2) (next (number 3))))))
					(numbered l (λ (i t) (save (str i (if (takes? t) ".yes" ".no")) t)))
					(numbered taken-here (λ (i t) (save (str "here" i ".yes") (string->bytes t))))
					(write-stdout sys (str (+ (length l) (length taken-here)) " " (length bases) " " (- (length texts) (length bases)) "\n"))))
			((string=? what "limits") (for-each (λ (c) (save (str (car c) "." (cadr c)) (string->bytes (caddr c)))) limits))
			((string=? what "shapes") (for-each (λ (c) (save (car c) (string->bytes (cdr c)))) (shapes (number 2)))))
		0))
