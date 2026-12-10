# MM1 compatibility for transpiled proof files (ELABORATOR.md E12.3, tools/mm1-transpile). MM1's
# builtins the transpiler maps to ya-lisp names need nothing here; this is the rest:
#   (fresh PRE)                    refine PRE, then every metavariable left is a new dummy auxN
#   (exact DUMMIES PROOF)          the proof term mm0-rs found, replay-checked only (E12.8)
#   (frozen-proof DUMMIES PROOF)   its MMU proof as it is, judged by mm0-rs and mm0-c only (E12.6)
#   (mm1-string X)  (mm1-nth N L)  MM1's ->string and nth
#   (mm1-dummy NAME SORT)          MM1's dummy!: NAME, which refine makes a dummy of the sort its
#                                  position asks for; unlike MM1 it does not shadow a variable NAME
# and, ported by hand, the Lisp of R0.2b's library/logic.mm1, MM1 tactics on hidden state that the
# transpiler maps here instead of translating

(define-library (core mm1)
	(import (owl toplevel) (core tactic))
	(export fresh foldl refine-extra-args exact frozen-proof mm1-string mm1-nth mm1-dummy)
	(begin
		(define (fresh pre) (tac-then (refine pre) metas-to-dummies))

		(define (exact dummies proof) (list ':exact dummies proof))

		(define (frozen-proof dummies proof) (list ':frozen dummies proof))

		(define (mm1-string x)
			(cond
				((string? x) x)
				((symbol? x) (symbol->string x))
				((number? x) (number->string x 10))
				(else (error "->string: not a string, atom or number:" x))))

		(define (mm1-nth n l)
			(cond
				((not (pair? l)) (error "nth: past the end of the list:" n))
				((= n 0) (car l))
				(else (mm1-nth (- n 1) (cdr l)))))

		(define (mm1-dummy name sort) name)

		# logic.mm1: (def (foldl l z s) (if (null? l) z (foldl (tl l) (s z (hd l)) s)))
		(define (foldl l z s) (if (null? l) z (foldl (cdr l) (s z (car l)) s)))

		# logic.mm1's refine-extra-args, for (set-option F extra-args refine-extra-args): arguments
		# past a theorem's hypotheses are modus ponens steps
		(define (refine-extra-args e ps) (foldl ps e (λ (acc p) (list 'ax_mp p acc))))))
