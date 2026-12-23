# The stack of a program of stack.scm made small: a program that fills it exits with 2 and writes nothing, and a loop needs no
# more of it for more turns
# Usage: ya-elab -I . THIS

(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (frontend sx source read)
	(frontend sx baseline stack) (frontend sx baseline run))

(define-sx progs (sx-cc-base)
	(define-type Out (or ('ok (List Nat)) 'err))
	(define-fn (sum (l (List Nat))) Nat (match l ('Nil 0) (('Cons x r) (nat-add x (sum r)))))
	(define-fn (t-sum (l (List Nat))) Out `(ok (Cons ,(sum l) Nil)))
	(define-fn (turn (l (List Nat)) (a Nat) (b Nat)) Nat (match l ('Nil a) (('Cons _ r) (turn r b a))))
	(define-fn (t-turn (l (List Nat))) Out `(ok (Cons ,(turn l 1 2) Nil))))

(define slots (number->nat (expt 2 28)))
(define (with-slots n x)
	(cond
		((not (pair? x)) x)
		((eq? (car x) 'bConst) (if (equal? (caddr x) slots) (list 'bConst (cadr x) (number->nat n)) x))
		(else (cons (with-slots n (car x)) (with-slots n (cdr x))))))
(define (main sys)
	(for-each
		(λ (c)
			(lets ((blocks (cadr (sk-compile (sx-source-of progs (car c)))))
					(got (yo-run (with-slots (caddr c) blocks) (map (λ (i) (modulo i 256)) (iota 0 1 (cadr c))) 4096 (expt 2 40) 0)))
				(if (not (equal? (list (car got) (cadr got)) (cadddr c))) (error "sx-baseline: stack: " (list c 'gets got)))))
		'((t-sum 10 40 (2 ())) (t-sum 10 200 (0 (45))) (t-sum 200 200 (2 ())) (t-sum 200 3000 (0 (188)))
			(t-turn 10 5 (2 ())) (t-turn 10 14 (0 (1))) (t-turn 2001 14 (0 (2)))))
	(write-stdout sys "stack: OK\n")
	0)
