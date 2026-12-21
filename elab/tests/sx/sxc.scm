# The SX compiler (bootstrap/sx-compiler/src/sx) against ya-lisp on the cases of sxc-cases. Writes DIR/NAME.elf and
# prints `NAME EXIT` for elab/tests/sxc.sh to run, EXIT `sweep` for the runs that are right up to some depth
# Usage: ya-elab -I . -I elab/tests/sx THIS DIR

(import (owl toplevel) (ya sys) (bootstrap sx lang sx)
	(only (bootstrap sx-compiler src bk layout) c-p4c-total) (only (bootstrap sx-compiler src bk image) c-p4c-compile) (only (bootstrap sx-compiler src bk src) c-p4c-src?)
	(only (model yair sx) lab-eq) (frontend sx read) (bootstrap sx-compiler src sx compile) (sxc-progs) (sxc-cases))

(define (octets l)
	(let loop ((l l) (out '())) (if (eq? l 'Nil) (reverse out) (loop (caddr l) (cons (nat->number (cadr l)) out)))))
(define (blocks l) (let loop ((l l) (n 0)) (if (eq? l 'nil) n (loop (caddr l) (+ n 1)))))

# n calls deep at 2^9 cells: every run up to some depth is right and every one after it faults
(define sweep '(50 58 62 66 70 74 78 86))
(define (sweep-name n) (string-append "sweep-" (number->string n 10)))

(define (main-of name calls)
	(list 'define-fn (list (string->symbol (string-append "main-" name))) 'Bool (test-of calls ''True ''False)))

# all programs are functions of 1 checked program
(define program
	(sx-checked (list sx-t-progs)
		(append (map (λ (c) (main-of (car c) (case-calls c))) cases) (map (λ (n) (main-of (sweep-name n) (down-calls n))) sweep))))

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
