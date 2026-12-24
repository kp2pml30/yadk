# The machine of (frontend lisp source eval) against ya-lisp: checks the cases by hand on the machine, and writes DIR/N.scm for
# ya-lisp with DIR/N.want, the status and the output that the machine gives; diff.sh runs them.
#   diff.scm DIR SEED COUNT: COUNT random programs besides, all from SEED
(import (owl toplevel) (only (frontend lisp source reader) program) (frontend lisp source eval) (frontend lisp tests cases)
	(frontend lisp tests push))

(define (text-of forms) (foldr (λ (d t) (str (text d) "\n" t)) "" forms))
# `plus` and so on are for the random programs: with anything but integers ya-lisp gives other results, which are in `differences`
(define prelude
	'((define integers (lambda (a b) (if (integer? a) (if (integer? b) true (error "no integers")) (error "no integers"))))
		(define plus (lambda (a b) (if (integers a b) (add a b) 0))) (define minus (lambda (a b) (if (integers a b) (sub a b) 0)))
		(define times (lambda (a b) (if (integers a b) (mul a b) 0))) (define below (lambda (a b) (if (integers a b) (less a b) 0)))
		(define level (lambda (a b) (if (integers a b) (equal a b) 0)))
		(define same
			(lambda (a b)
				(if (pair? a) (if (pair? b) (if (same (car a) (car b)) (same (cdr a) (cdr b)) false) false)
					(if (integer? a) (if (integer? b) (equal a b) false) (eqv? a b)))))
		(define append (lambda (a b) (if (null? a) b (cons (car a) (append (cdr a) b)))))
		(define digits (lambda (n l) (if (less n 10) (cons (add 48 n) l) (digits (quotient n 10) (cons (add 48 (remainder n 10)) l)))))
		(define show
			(rec ((show (lambda (x)
							(if (integer? x) (if (less x 0) (cons 45 (digits (sub 0 x) '())) (digits x '()))
								(if (null? x) '(40 41)
									(if (pair? x) (cons 40 (append (show (car x)) (tail (cdr x))))
										(if (symbol? x) '(39) (if (boolean? x) (if x '(35 116) '(35 102)) '(112))))))))
					(tail (lambda (x)
							(if (null? x) '(41)
								(if (pair? x) (cons 32 (append (show (car x)) (tail (cdr x)))) (append '(32 46 32) (append (show x) '(41))))))))
				show))))
(define (main-of e)
	`(define main
		(lambda (sys)
			((lambda (t) ((lambda (x) ((lambda (u) 0) (write sys (show x)))) ,e))
				(lambda (v) ((lambda (u) v) (write sys (show v))))))))
(define (whole e) (if (string? e) e (text-of (if (and (pair? e) (eq? (car e) 'forms)) (cdr e) (append prelude (list (main-of e)))))))
# the same around an expression that is a text
(define (around t) (str (text-of prelude) "(define main (lambda (sys) ((lambda (u) 0) (write-stdout sys (show " t "\n)))))\n"))
(define (outer d) (if (and (pair? d) (eq? (car d) 'out)) `(define main (lambda (sys) (if (write sys (cons (add 48 ,(cadr d)) '())) 0 1))) d))

# -- Runs of the machine: (STATUS OUTPUT OPEN END SAID), #f without an end. END is how it shows on stderr: `quiet` for nothing, `load` for a
# text that is no program, `error`; SAID is all of stderr where the meaning fixes it, else #f
(define fuel 3000000)
(define (output events)
	(bytes->string (foldr (λ (e l) (if (and (pair? e) (= (car e) 2)) (append (cddr e) l) l)) '() (reverse events))))
# the pushed program has to do what the machine does, R, where only 1 thing may happen, and is refused where there is no program
(define (check-pushed pushed source r world)
	(let ((blocks (pushed (string->bytes source))))
		(if blocks
			(let ((p (if r (run-pushed blocks world fuel) '((load)))))
				(if (not (or (and r (or (eq? (caar p) 'fuel) (eq? (caar r) 'fuel) (caddr r))) (and r (eq? (caar p) (caar r)) (equal? (cadr p) (cadr r)))))
					(error "the pushed program differs:" (list source 'pushed p 'machine r)))))))
(define (result-of pushed source world)
	(let ((e (program (string->bytes source))))
		(if (eq? (car e) 'no)
			(begin (check-pushed pushed source #false world) (list 1 "" #false 'load #false))
			(lets ((r (run (start e) world fuel)) (_ (check-pushed pushed source r world)) (es (cadr r)) (out (output es)) (open (caddr r)))
				(case (caar r)
					((fuel) #false)
					((error) (list 1 out open 'error #false))
					(else
						(case (caar es)
							((0) (list 0 out open 'quiet ""))
							((6) (list 1 out open 'quiet ""))
							(else (list 1 out open 'error (str "error: " (bytes->string (cdar es)) "\n"))))))))))

# -- Random programs. Each node has a number of its own, from that of its parent
(define (mix s k) (modulo (+ (* (+ s k 1) 6364136223846793005) 1442695040888963407) 18446744073709551616))
(define pool '(x y z u v w))
(define consts '(0 1 2 3 10 16777215 16777216 340282366920938463463374607431768211456))
(define (random s d env want)
	(define (r k n) (modulo (quotient (mix s k) 4294967296) n))
	(define (pick k l) (list-ref l (r k (length l))))
	(define (sub k env want) (random (mix s (+ 100 k)) (- d 1) env want))
	(define (vars type) (map car (filter (λ (b) (equal? (cdr b) type)) env)))
	(define (with x type) (cons (cons x type) (remove (λ (b) (eq? (car b) x)) env)))
	(define (names k n) (let loop ((n n) (i 0) (l '())) (if (= n 0) l (let ((x (pick (+ k i) pool))) (if (memq x l) (loop n (+ i 1) l) (loop (- n 1) (+ i 1) (cons x l)))))))
	(define (binds xs types) (fold (λ (env b) (cons b (remove (λ (o) (eq? (car o) (car b))) env))) env (zip cons xs types)))
	(define (list-of l) (foldr (λ (e l) (list 'cons e l)) ''() l))
	(define (leaf)
		(let ((l (vars want)))
			(if (and (pair? l) (< 0 (r 2 4)))
				(pick 3 l)
				(case want
					((int) (pick 3 consts))
					((bool) (pick 3 '(true false)))
					((list) (list 'quote (pick 3 '(() (1 2) (3) (0 (1) a)))))
					((fun) (pick 3 '((lambda (x) x) (lambda () r 1) (lambda (y) (plus y 1)) car)))
					(else (pick 3 '(0 'a '() car false '(1 . 2) true)))))))
	(cond
		# now and then another type than asked for
		((= (r 1 50) 0) (random (mix s 99) d env (pick 4 '(int bool list fun any))))
		((eq? want 'any) (random (mix s 98) d env (pick 4 '(int bool list fun))))
		((= d 0) (leaf))
		(else
			(case (r 5 16)
				((0) (list 'if (sub 0 env (pick 6 '(bool any))) (sub 1 env want) (sub 2 env want)))
				((1 2)
					(lets ((n (r 6 4)) (xs (names 7 n)) (types (map (λ (i) (pick (+ 20 i) '(int list fun bool))) (iota 0 1 n))))
						(ilist (list 'lambda xs (sub 0 (binds xs types) want)) (zip (λ (i t) (sub i env t)) (iota 1 1 (+ n 1)) types))))
				((3)
					(lets ((n (+ 1 (r 6 3))) (xs (names 7 n)) (b (binds xs (cons 'list (map (λ (_) 'int) (cdr xs))))))
						(ilist (list 'lambda (cdr xs) (car xs) (sub 0 b want)) (map (λ (i) (sub i env 'int)) (iota 1 1 (+ n (r 8 3)))))))
				((4 5) (let ((k (car (names 7 1)))) (list 'callcc (list 'lambda (list k) (sub 0 (with k (list 'k want)) want)))))
				((6) (let ((l (vars (list 'k want)))) (if (null? l) (list 't (sub 0 env want)) (list (pick 7 l) (sub 0 env want)))))
				((7)
					(let ((xs (names 7 2)))
						(list 'cwv (list 'lambda '() (list 'values (sub 0 env 'int) (sub 1 env 'list))) (list 'lambda xs (sub 2 (binds xs '(int list)) want)))))
				((8)
					(let ((xs (names 7 2)))
						(list 'apply (list 'lambda xs (sub 2 (binds xs '(int fun)) want)) (list-of (list (sub 0 env 'int) (sub 1 env 'fun))))))
				((9)
					(lets ((l (names 7 3)) (f (car l)) (n (cadr l)) (a (caddr l)))
						(list 'rec
							(list (list f (list 'lambda (list n a) (list 'if (list 'below n 1) a (list f (list 'minus n 1) (sub 0 (binds (list f n a) (list 'none 'int want)) want))))))
							(list f (r 9 5) (sub 1 (with f 'none) want)))))
				((10) (list 't (sub 0 env want)))
				(else
					(case want
						((int)
							(case (r 6 5)
								((0) (list (sub 0 env 'fun) (sub 1 env 'int)))
								((1) (list 'car (sub 0 env 'list)))
								(else (list (pick 7 '(plus minus times plus minus quotient remainder)) (sub 0 env 'int) (sub 1 env 'int)))))
						((bool)
							(if (< (r 6 2) 1)
								(list (pick 7 '(below level eqv? eq?)) (sub 0 env 'int) (sub 1 env 'int))
								(list (pick 7 '(null? pair? integer? symbol? boolean? procedure?)) (sub 0 env 'any))))
						((list) (if (= (r 6 3) 0) (list 'cdr (sub 0 env 'list)) (list 'cons (sub 1 env 'int) (sub 2 env 'list))))
						((fun) (let ((x (car (names 7 1)))) (list 'lambda (list x) (sub 0 (with x 'int) 'int))))
						(else (leaf))))))))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (dir (car args)) (seed (string->number (cadr args) 10)) (count (string->number (caddr args) 10)) (fs (sys-fs sys))
			(pushed (pusher fs)))
		(define (result source world) (result-of pushed source world))
		(define (put name text) (if (not (write-file-string fs (str dir "/" name) text)) (error "cannot write" dir)))
		(define (save n source status out end said)
			(put (str n ".scm") source)
			(put (str n ".want") (str status " " end "\n" out))
			(if said (put (str n ".said") said)))
		(define (save-as n source r) (save n source (car r) (cadr r) (cadddr r) (cadddr (cdr r))))
		# (STATUS OUTPUT SOURCE WORLD) as the machine has it, but for how an error shows
		(define (right? c)
			(lets ((r (result (caddr c) (cadddr c))) (ok (and r (equal? (cons (if (eq? (cadddr r) 'load) 'load (car r)) (take (cdr r) 2)) (list (car c) (cadr c) #false)))))
				(if (not ok) (debug-print "the machine gives " r ", not " (car c) " " (cadr c) ": " (let ((s (caddr c))) (substring s (max 0 (- (string-length s) 250)) (string-length s)))))
				ok))
		(define (body e) (text-of (list (list 'define 'main (list 'lambda '(sys) e)))))
		(define hand
			(append
				(map (λ (c) (list 0 (car c) (whole (cadr c)) calm)) expressions)
				(map (λ (c) (list 1 (car c) (whole (cadr c)) calm)) failures)
				(map (λ (c) (list (cadr c) (car c) (text-of (map outer (cddr c))) calm)) programs)
				(map (λ (c) (list 0 (car c) (around (cadr c)) calm)) texts)))
		(define stuck (cons '() (make-list 8 0)))
		(define to-full (map (λ (c) (list (car c) "" (body (cadr c)) stuck)) full))
		(define wrong
			(remove right?
				(append hand to-full
					(map (λ (c) (list (cadr c) (car c) (whole (caddr c)) calm)) differences)
					(map (λ (c) (list (cadddr c) (caddr c) (body (cadr (cdddr c))) (cons (car c) (cadr c)))) worlds))))
		(define n
			(if (null? wrong)
				(fold (λ (n c) (save-as n (caddr c) (result (caddr c) calm)) (+ n 1)) 0 hand)
				(error "wrong on the machine:" (length wrong))))
		(define n1
			(fold (λ (n c) (save-as n (caddr c) (result (caddr c) stuck)) (put (str n ".full") "") (+ n 1)) n to-full))
		(define n2
			(fold
				(λ (n source)
					(let ((r (result source calm)))
						(if (not (eq? (cadddr r) 'load)) (error "a program:" source))
						(save-as n source r)
						(+ n 1)))
				n1 (append (map text-of refused) (map (λ (t) (str (text-of '((define main (lambda (sys) 0)))) t "\n")) unreadable))))
		(define n3
			(fold
				(λ (n c)
					(let ((l (cdddr c)))
						(save n
							(if (car l)
								(str (text-of prelude) "(define (main sys) (define (t v) (write-stdout sys (show v)) v) (write-stdout sys (show " (car l) ")) 0)\n")
								(whole (caddr c)))
							(caddr l) (cadr l) (cadddr l) (and (pair? (cddddr l)) (car (cddddr l)))))
					(+ n 1))
				n2 differences))
		(let loop ((i 0) (n n3) (skipped 0) (failed 0))
			(if (= i count)
				(begin
					(debug-print (str (length expressions) " expressions, " (length failures) " failures, " (length programs) " programs, " (length texts) " texts, " (length full) " with a full stdout, "
						(+ (length refused) (length unreadable)) " refused, " (length differences) " differences by hand; " (length worlds) " for the machine alone; "
						count " random, " failed " of them end in an error, " skipped " left out as open or endless; "
						(length (filter (λ (c) (pushed (string->bytes (caddr c)))) hand)) " by hand are pushed"))
					0)
				(lets ((source (whole (random (mix seed i) (+ 2 (modulo i 4)) '() 'any))) (r (result source calm)))
					(if (or (not r) (caddr r))
						(loop (+ i 1) n (+ skipped 1) failed)
						(begin
							(save-as n source r)
							(put (str n ".random") "")
							(loop (+ i 1) (+ n 1) skipped (+ failed (car r))))))))))
