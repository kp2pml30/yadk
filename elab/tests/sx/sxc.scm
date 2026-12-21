# The SX compiler (bootstrap/sx-compiler/src/sx) against ya-lisp: a case is functions of sxc-progs, base or nat at values;
# their results in ya-lisp are the values that the compiled program compares with, by sx-equal?. Writes DIR/NAME.elf and
# prints `NAME EXIT` for elab/tests/sxc.sh to run, EXIT `sweep` for the runs that are right up to some depth
# Usage: ya-elab -I . -I elab/tests/sx THIS DIR

(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base)
	(only (bootstrap sx-compiler src bk layout) c-p4c-total) (only (bootstrap sx-compiler src bk image) c-p4c-compile) (only (bootstrap sx-compiler src bk src) c-p4c-src?)
	(only (model yair sx) lab-eq) (frontend sx read) (bootstrap sx-compiler src sx compile) (sxc-progs))

(define (nats x)
	(cond ((integer? x) (number->nat x)) ((pair? x) (cons (nats (car x)) (nats (cdr x)))) (else x)))
(define (to-list l) (foldr (λ (x r) (list 'Cons (nats x) r)) 'Nil l))
(define (octets l)
	(let loop ((l l) (out '())) (if (eq? l 'Nil) (reverse out) (loop (caddr l) (cons (nat->number (cadr l)) out)))))
(define (blocks l) (let loop ((l l) (n 0)) (if (eq? l 'nil) n (loop (caddr l) (+ n 1)))))

(define list-20 (to-list (iota 0 1 20)))
(define list-789 (to-list '(7 8 9)))
(define opts '(Cons None (Cons (Some (B1 Z)) (Cons (Some Z) Nil))))
(define (each f code argss) (map (λ (args) (list f code (nats args))) argss))

# (NAME K ((FUNCTION CLOSURE (ARG ...)) ...) [EXPECTED EXIT]): with EXPECTED, the program compares with that instead
(define cases
	(list
		(list "peano" 9 (list (list 'peano-len peano-len (list list-20)) (list 'peano-add peano-add '((PS (PS PZ)) (PS (PS (PS PZ)))))))
		(list "list-len" 9 (list (list 'list-len list-len (list list-20))))
		(list "append" 10 (each 'list-append list-append (list (list list-20 list-789) '(Nil Nil) (list 'Nil list-789) (list list-789 'Nil))))
		(list "reverse" 9 (list (list 'list-rev list-rev (list list-20 'Nil))))
		(list "add" 11 (each 'nat-add nat-add '((123456789012345678901234567890 987654321) (18446744073709551615 1) (0 7) (7 0))))
		(list "mul" 12 (each 'nat-mul nat-mul '((65537 4294967295) (0 5) (5 0) (12 12))))
		(list "arithmetic" 12
			(append (each 'nat-sub nat-sub '((1000000 77777) (3 4))) (each 'nat-shr nat-shr '((1000000 5))) (each 'nat-range nat-range '((13)))))
		(list "rot" 11 (each 'rot rot '(((Rec8 1 2 3 4 5 6 7 8) 5))))
		(list "equal" 9
			(each 'eq-list eq-list
				(list (list opts opts) (list opts '(Cons None (Cons (Some 3) (Cons (Some Z) Nil)))) (list opts '(Cons None Nil)))))
		(list "equal-wide" 9
			(each 'eq-rec16 eq-rec16
				(map (λ (l) (list (cons 'Rec16 (iota 1 1 17)) (cons 'Rec16 l)))
					(list (iota 1 1 17) '(1 2 0 4 5 6 7 8 9 10 11 12 13 14 15 16) '(1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 0)))))
		(list "alternatives" 9
			(append
				(each 'strip strip '(((Line (Dot 1) Void)) ((Line (Dot 1) (Dot 2))) (Void)))
				(each 'strip-in strip-in
					'(((Some (Line (Dot 1) Void))) ((Some (Line (Dot 1) (Dot 2)))) ((Some (Wrap (Some (Dot 3))))) ((Some (Wrap None))) (None)))))
		(list "wide" 11 (append (each 'wide wide '((5))) (each 'big big '((1000)))))
		(list "join" 11 (each 'join join (list (list 4 'Nil) (list 0 (to-list '(6 7))) (list 9 (to-list '(3 7 8))) (list 2 (to-list '(3 7 8))))))
		(list "instances" 10 (list (list 'sum-to sum-to (list (to-list '(12 5 31))))))
		(list "shape" 10
			(each 'shape shape
				'(((Line (Dot 1) (Dot 9))) ((Line (Dot 9) (Dot 2))) ((Line (Line (Dot 4) (Dot 1)) Void)) (Void)
					((Line (Line (Dot 1) (Dot 2)) (Line Void (Wrap None)))) ((Wrap (Some (Dot 12)))) ((Wrap (Some (Line (Dot 3) (Dot 3))))))))
		(list "both" 9 (each 'both both '((True True) (True False) (False True) (False False))))
		(list "wrong" 9 (list (list 'list-len list-len (list list-20))) (number->nat 21) 1)
		(list "wrong-append" 9 (list (list 'list-append list-append (list list-20 list-789))) list-789 1)))

# n calls deep at 2^9 cells: every run up to some depth is right and every one after it faults
(define sweep '(50 58 62 66 70 74 78 86))
(define (sweep-name n) (string-append "sweep-" (number->string n 10)))

(define (main-of name calls)
	(list 'define-fn (list (string->symbol (string-append "main-" name))) 'Bool
		(foldr
			(λ (c rest)
				(let ((test (list 'sx-equal? (cons (car c) (map (λ (a) (list 'quote a)) (cadr c))) (list 'quote (caddr c)))))
					(if rest (list 'if test rest ''False) test)))
			#false calls)))

# all programs are functions of 1 checked program
(define program
	(sx-checked (list sx-t-progs)
		(append
			(map
				(λ (c)
					(main-of (car c)
						(map (λ (f) (list (car f) (caddr f) (if (pair? (cdddr c)) (cadddr c) (apply (cadr f) (caddr f))))) (caddr c))))
				cases)
			(map (λ (n) (main-of (sweep-name n) (list (list 'down (list (number->nat n)) (number->nat n))))) sweep))))

(define (main sys)
	(define dir (cadr (command-line sys)))
	(define (say . l) (write-stdout sys (string-append (foldr string-append "" (map (λ (x) (if (string? x) x (str x))) l)) "\n")))
	(define (compile name k want)
		(lets ((p (sx-prog program (string->symbol (string-append "main-" name)))) (r (sxc-compile p (number->nat k))))
			(if (not (eq? (car r) 'image)) (error "sxc: refused" (list name r)))
			(write-file (sys-fs sys) (string-append dir "/" name ".elf") (octets (cadr r)))
			(lets ((low (sxc-lower p (number->nat k))) (l (cadr low)))
				(if (not (eq? (c-p4c-src? lab-eq l (caddr low)) 'True)) (error "sxc: the source check" name))
				(if (not (equal? (c-p4c-compile lab-eq l (caddr low)) (list 'ok (cadr r)))) (error "sxc: not the octets of c-p4c-compile" name))
				(say name " " want " " (blocks l) " blocks " (nat->number (c-p4c-total l)) " slots"))))
	(for-each (λ (c) (compile (car c) (cadr c) (if (pair? (cdddr c)) (list-ref c 4) 0))) cases)
	(for-each (λ (n) (compile (sweep-name n) 9 "sweep")) sweep)
	(let ((r (sxc-compile (sx-prog program 'main-list-len) (number->nat 5))))
		(if (equal? r '(refused tooSmall)) 0 (begin (say "FAIL too small: " (car r)) 1))))
