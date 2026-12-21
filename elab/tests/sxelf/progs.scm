# The SX compiler for the bottom subset (bootstrap/sx-compiler/src/sx/main.scm) against ya-lisp. Writes DIR/NAME.in, what
# the compiler reads, and DIR/NAME.elf, and prints `NAME EXIT` for elab/tests/sxelf.sh: the cases of sxc-cases, and `sweep`,
# 1 deep recursion at arenas of 2^12 octets and more
# Usage: ya-elab -I . -I elab/tests/sx THIS DIR

(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (frontend sx lift) (bootstrap sx-compiler src sx main) (sxc-progs)
	(sxc-cases))

(define (octets l)
	(let loop ((l l) (out '())) (if (eq? l 'Nil) (reverse out) (loop (caddr l) (cons (nat->number (cadr l)) out)))))

(define (main-of name calls)
	(list 'define-fn (list (string->symbol (string-append "main-" name)) '(input (List Nat))) 'Out (test-of calls '(quasiquote (ok (unquote input))) ''err)))
(define program
	(sx-checked (list sx-t-progs)
		(append '((define-type Out (or ('ok (List Nat)) 'err)) (define-fn (main-rev (input (List Nat))) Out `(ok ,(list-rev input 'Nil))))
			(list (main-of "down" (down-calls 60)))
			(map (λ (c) (main-of (car c) (case-calls c))) cases))))

(define (main sys)
	(define dir (cadr (command-line sys)))
	(define (say . l) (write-stdout sys (string-append (foldr string-append "" (map (λ (x) (if (string? x) x (str x))) l)) "\n")))
	(define (compile function name k want)
		(lets ((input (core-octets (sx-core program function) k))
				(r (sxc-main (foldr (λ (o l) (list 'Cons (number->nat o) l)) 'Nil input))))
			(write-file (sys-fs sys) (string-append dir "/" name ".in") input)
			(if (eq? r 'err)
				(say name " refused")
				(begin (write-file (sys-fs sys) (string-append dir "/" name ".elf") (octets (cadr r))) (say name " " want)))))
	(for-each (λ (c) (compile (string->symbol (string-append "main-" (car c))) (car c) 20 (if (pair? (cdddr c)) (list-ref c 4) 0))) cases)
	(for-each (λ (k) (compile 'main-down (string-append "sweep-" (number->string k 10)) k "sweep")) (iota 11 1 19))
	(compile 'main-rev "rev" 32 0)
	0)
