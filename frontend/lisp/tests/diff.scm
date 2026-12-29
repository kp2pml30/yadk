# The compiled Lisp by its machine, (frontend lisp source eval), against ya-lisp. A program is written once, in the forms that both have:
# for the machine it goes through ../expand with the library, and ya-lisp takes it as it is, with `foreign` before it. Checks the cases
# by hand on the machine, and writes DIR/N.scm for ya-lisp with DIR/N.want, how it has to end and the output; diff.sh runs them
#   diff.scm DIR SEED COUNT: COUNT random programs besides, all from SEED
(import (owl toplevel) (ya sys) (only (frontend lisp source reader) program) (only (frontend lisp source eval) start run calm)
	(only (frontend lisp expand program) expand-files) (only (frontend lisp expand print) print-program) (frontend lisp tests cases) (frontend lisp tests push))

(define (lines forms) (foldr (λ (d t) (str (written d) "\n" t)) "" forms))
# `plus` and so on are for the random programs: with other values than these take ya-lisp gives other results, which are in `differences`.
(define common
	(lines
		'((define (integers? a b) (if (integer? a) (if (integer? b) #t (error "no integers")) (error "no integers")))
			(define (plus a b) (if (integers? a b) (+ a b) 0)) (define (minus a b) (if (integers? a b) (- a b) 0)) (define (times a b) (if (integers? a b) (* a b) 0))
			(define (level a b) (if (integers? a b) (= a b) 0)) (define (below a b) (if (integers? a b) (< a b) 0))
			(define (natural a) (if (integer? a) (if (< a 0) (- 0 a) a) (error "no integer")))
			(define (left a n) (if (integer? a) (<< a n) 0)) (define (right a n) (>> (natural a) n))
			(define (both a b) (band (natural a) (natural b))) (define (either a b) (bior (natural a) (natural b))) (define (one a b) (bxor (natural a) (natural b)))
			(define (is a b) (if (integer? a) (if (integer? b) (= a b) #f) (if (or (symbol? a) (null? a) (boolean? a)) (eq? a b) #f)))
			(define (size b) (if (bytevector? b) (bytevector-length b) (error "no octets")))
			(define (at b i) (if (< i (size b)) (bytevector-u8-ref b i) (error "no such octet")))
			(define (digits n l) (if (< n 10) (cons (+ 48 n) l) (digits (quotient n 10) (cons (+ 48 (remainder n 10)) l))))
			(define (octets b i) (if (= i (bytevector-length b)) '() (cons (bytevector-u8-ref b i) (octets b (+ i 1)))))
			(define show
				(letrec
					((show (lambda (x l)
							(cond
								((integer? x) (if (< x 0) (cons 45 (digits (- 0 x) l)) (digits x l))) ((null? x) (cons 40 (cons 41 l)))
								((pair? x) (cons 40 (show (car x) (tail (cdr x) l)))) ((symbol? x) (cons (if (eq? x 'a) 97 39) l)) ((boolean? x) (cons 35 (cons (if x 116 102) l)))
								((bytevector? x) (cons 111 (show (octets x 0) l))) ((typed? x) (cons 60 (show (type-name x) (cons 32 (show (inner x) (cons 62 l)))))) (else (cons 112 l)))))
						(tail (lambda (x l)
							(if (null? x) (cons 41 l) (if (pair? x) (cons 32 (show (car x) (tail (cdr x) l))) (cons 32 (cons 46 (cons 32 (show x (cons 41 l))))))))))
					show)))))
# what ya-lisp has not
(define foreign
	(lines
		'((define-record-type typed-record (make-typed name value) typed? (name typed-name) (value typed-value))
			(define (typed n x) (if (symbol? n) (make-typed n x) (error "no symbol"))) (define (type-name x) (if (typed? x) (typed-name x) (error "not typed")))
			(define (inner x) (if (typed? x) (typed-value x) (error "not typed"))))))
(define (theirs p) (str foreign common (lines (cdr p)) (lines (list (list 'define '(main sys) (list 'write-stdout 'sys (list 'show (car p) ''())) 0)))))
(define (written-by-main p) (list 'write (list 'list->bytevector (list 'show (car p) ''()))))

# -- Runs of the machine: (END OUTPUT SAID), #f without an end. END is how it shows on stderr: `quiet` for nothing, or `error`; SAID is
# all of stderr where the meaning fixes it, else #f
(define fuel 3000000)
(define (output events) (bytes->string (foldr (λ (e l) (if (= (car e) 2) (append (cdddr e) l) l)) '() (reverse events))))
# PUSHED gives the blocks of a core text: they have to do what the machine does, where the pushing takes the text
(define (result pushed core world)
	(lets ((octets (string->bytes core)) (e (program octets)))
		(if (eq? (car e) 'no) (error "no program:" core))
		(lets ((r (run (start e) world fuel)) (end (caar r)) (es (cadr r)) (blocks (pushed octets)) (p (if blocks (run-pushed blocks world fuel) r)))
			(cond
				((or (eq? end 'fuel) (eq? (caar p) 'fuel)) #false)
				((not (and (eq? end (caar p)) (equal? es (cadr p)))) (error "the pushed program differs:" (list core 'pushed p 'machine r)))
				((eq? end 'error) (list 'error (output es) #false))
				((= (caar es) 0) (list 'quiet (output es) ""))
				(else (list 'error (output es) (str "error: " (bytes->string (cddar es)) "\n")))))))

# -- Random programs. Each node has a number of its own, from that of its parent
(define (mix s k) (modulo (+ (* (+ s k 1) 6364136223846793005) 1442695040888963407) 18446744073709551616))
# names that the macros of the 2 preludes use too
(define pool '(x y l t list loop))
(define consts '(0 1 2 3 10 -1 255 256 -16777216536870911 536870912 16777216 340282366920938463463374607431768211456))
(define types '(int bool list fun octets typed))
(define (random s d env want)
	(define (r k n) (modulo (quotient (mix s k) 4294967296) n))
	(define (pick k l) (list-ref l (r k (length l))))
	(define (sub k env want) (random (mix s (+ 100 k)) (- d 1) env want))
	(define (names k n) (let loop ((n n) (i 0) (l '())) (if (= n 0) l (let ((x (pick (+ k i) pool))) (if (memq x l) (loop n (+ i 1) l) (loop (- n 1) (+ i 1) (cons x l)))))))
	(define (binds xs types) (fold (λ (env b) (cons b (remove (λ (o) (eq? (car o) (car b))) env))) env (zip cons xs types)))
	(define (leaf)
		(let ((l (map car (filter (λ (b) (eq? (cdr b) want)) env))))
			(if (and (pair? l) (< 0 (r 2 4)))
				(pick 3 l)
				(pick 3
					(case want
						((int) consts)
						((bool) '(#t #f))
						((list) '('() '(1 2) '(3) '(0 (1) a)))
						((fun) '((lambda (x) x) (lambda r 1) (lambda (y) (plus y 1)) car))
						((octets) '(#u8() #u8(0 1 255)))
						((typed) '((typed 'a 5) (typed 'b '(1 2))))
						(else '(0 'a 'b '() car #f '(1 . 2) #t #u8(7))))))))
	(cond
		((= (r 97 60) 0) (list 'error (str "e" (r 96 100))))
		# now and then another type than asked for
		((= (r 1 50) 0) (random (mix s 99) d env (pick 4 (cons 'any types))))
		((= d 0) (leaf))
		((eq? want 'any) (random (mix s 98) d env (pick 4 types)))
		(else
			(case (r 5 24)
				((0) (list 'if (sub 0 env (pick 6 '(bool any))) (sub 1 env want) (sub 2 env want)))
				((1 2)
					(lets ((n (r 6 4)) (xs (names 7 n)) (ts (map (λ (i) (pick (+ 20 i) types)) (iota 0 1 n))) (body (sub 0 (binds xs ts) want)) (as (zip (λ (i t) (sub i env t)) (iota 1 1 (+ n 1)) ts)))
						(if (= (r 9 2) 0) (cons (list 'lambda xs body) as) (list 'let (zip (λ (x a) (list x a)) xs as) body))))
				((3)
					(lets ((n (+ 1 (r 6 3))) (xs (names 7 n)) (b (binds xs (cons 'list (map (λ (_) 'int) (cdr xs))))))
						(cons (list 'lambda (append (cdr xs) (car xs)) (sub 0 b want)) (map (λ (i) (sub i env 'int)) (iota 1 1 (+ n (r 8 3)))))))
				((4) (list 'begin (sub 0 env 'any) (sub 1 env want)))
				((5)
					(lets ((x (car (names 7 1))) (y (car (names 17 1))) (t (pick 8 types)) (u (pick 9 types)) (in (binds (list x) (list t))))
						(list 'let* (list (list x (sub 0 env t)) (list y (sub 1 in u))) (sub 2 (cons (cons y u) (remove (λ (b) (eq? (car b) y)) in)) want))))
				((6)
					(let ((x (car (names 7 1))))
						(list 'cond (list (sub 0 env 'bool) (sub 1 env want)) (list (sub 2 env 'int) '=> (list 'lambda (list x) (sub 3 (binds (list x) '(int)) want))) (list 'else (sub 4 env want)))))
				((7)
					(let ((xs (names 7 2)))
						(list 'call-with-values (list 'lambda '() (list 'values (sub 0 env 'int) (sub 1 env 'list))) (list 'lambda xs (sub 2 (binds xs '(int list)) want)))))
				((8) (let ((xs (names 7 2))) (list 'apply (list 'lambda xs (sub 2 (binds xs '(int fun)) want)) (list 'cons (sub 0 env 'int) (list 'cons (sub 1 env 'fun) ''())))))
				((9)
					(lets ((l (names 7 3)) (f (car l)) (n (cadr l)) (a (caddr l)))
						(list 'let f (list (list n (r 9 5)) (list a (sub 0 (remove (λ (b) (eq? (car b) f)) env) want)))
							(list 'if (list 'below n 1) a (list f (list 'minus n 1) (sub 1 (binds (list f n a) (list 'none 'int want)) want))))))
				((10) (list 'or #false (sub 0 env want)))
				((11) (list 'and (sub 0 env 'int) (sub 1 env want)))
				((12) (list 'case (sub 0 env 'int) (list '(0 1) (sub 1 env want)) (list '(a 2 10) (sub 2 env want)) (list 'else (sub 3 env want))))
				(else
					(case want
						((int)
							(case (r 6 10)
								((8) (list (pick 7 '(left right)) (sub 0 env 'int) (r 8 70)))
								((9) (list (pick 7 '(both either one)) (sub 0 env 'int) (sub 1 env 'int)))
								((0) (list (sub 0 env 'fun) (sub 1 env 'int)))
								((1) (list 'car (sub 0 env 'list)))
								((2) (list 'size (sub 0 env 'octets)))
								((3) (list 'at (sub 0 env 'octets) (r 7 3)))
								(else (list (pick 7 '(plus minus times plus minus quotient remainder)) (sub 0 env 'int) (sub 1 env 'int)))))
						((bool)
							(case (r 6 3)
								((0) (list (pick 7 '(below level)) (sub 0 env 'int) (sub 1 env 'int)))
								((1) (list 'is (sub 0 env 'any) (sub 1 env 'any)))
								(else (list (pick 7 '(null? pair? integer? symbol? boolean? procedure? bytevector? typed?)) (sub 0 env 'any)))))
						((list)
							(case (r 6 5)
								((0) (list 'cdr (sub 0 env 'list)))
								((1) (list 'append (sub 0 env 'list) (sub 1 env 'list)))
								((2) (list 'map (sub 0 env 'fun) (sub 1 env 'list)))
								(else (list 'cons (sub 1 env 'any) (sub 2 env 'list)))))
						((fun) (let ((x (car (names 7 1)))) (list 'lambda (list x) (sub 0 (binds (list x) '(int)) 'int))))
						((octets) (if (= (r 6 4) 0) (list 'inner (list 'typed ''a (sub 0 env 'octets))) (list 'list->bytevector (list 'cons (r 7 256) (list 'cons (r 8 256) (sub 0 env 'list))))))
						(else (if (= (r 6 4) 0) (list 'typed (list 'type-name (sub 0 env 'typed)) (sub 1 env 'any)) (list 'typed (pick 7 '('a 'b)) (sub 1 env 'any))))))))))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (dir (car args)) (seed (string->number (cadr args) 10)) (count (string->number (caddr args) 10)) (fs (sys-fs sys))
			(pushed (pusher fs)) (library (map (λ (f) (cons f (string->bytes (read-file-string fs f)))) '("frontend/lisp/library/list.scm" "frontend/lisp/library/io.scm"))))
		# the program P by the machine, whose `main` is ACTION
		(define (ours action p world)
			(result pushed
				(print-program (expand-files (append library (list (cons "common" (string->bytes common)) (cons "case" (string->bytes (str (lines (cdr p)) (lines (list (list 'define 'main action))))))))) #true)
				world))
		(define (by-machine p) (ours (written-by-main p) p calm))
		(define (put name text) (if (not (write-file-string fs (str dir "/" name) text)) (error "cannot write" dir)))
		(define (save n p r)
			(put (str n ".scm") (theirs p))
			(put (str n ".want") (str (if (eq? (car r) 'quiet) 0 1) " " (car r) "\n" (cadr r)))
			(if (caddr r) (put (str n ".said") (caddr r))))
		(define (failed message) (if message (str "error: " message "\n") #false))
		(define (right? r want p) (or (equal? r want) (begin (debug-print "the machine gives " (str* r) ", not " (str* want) ": " (lines p)) #false)))
		(define hand
			(append (map (λ (c) (cons (list 'quiet (car c) "") (cdr c))) expressions) (map (λ (c) (cons (list 'error "" (failed (car c))) (cdr c))) failures)))
		(define wrong
			(length
				(remove (λ (ok) ok)
					(append (map (λ (c) (right? (by-machine (cdr c)) (car c) (cdr c))) hand)
						(append
							(map
								(λ (c)
									(lets ((out (caddr c)) (message (cadddr c)) (a (cadddr (cdr c))))
										(right? (ours a (list a) (cons (car c) (cadr c))) (if (equal? message "") (list 'quiet out "") (list 'error out (failed message))) (list a))))
								worlds)
							(map (λ (c) (let ((p (cddddr c))) (right? (take (by-machine p) 2) (list (cadr c) (car c)) p))) differences))))))
		(if (< 0 wrong) (error "wrong on the machine:" wrong))
		(define n (fold (λ (n c) (save n (cdr c) (car c)) (+ n 1)) 0 hand))
		(define n1 (fold (λ (n c) (save n (cddddr c) (list (cadddr c) (caddr c) #false)) (+ n 1)) n differences))
		(let loop ((i 0) (n n1) (errors 0))
			(if (= i count)
				(begin
					(debug-print (str (length expressions) " expressions, " (length failures) " failures, " (length differences) " differences by hand; " (length worlds) " for the machine alone; "
						count " random, " errors " of them end in an error, " (- count (- n n1)) " left out as endless"))
					0)
				# `mix` adds its arguments, so that seeds side by side would have the same programs
				(lets ((p (list (random (mix (mix seed 0) i) (+ 2 (modulo i 4)) '() 'any))) (r (by-machine p)))
					(if r
						(begin (save n p r) (put (str n ".random") "") (loop (+ i 1) (+ n 1) (if (eq? (car r) 'error) (+ errors 1) errors)))
						(loop (+ i 1) n errors)))))))
