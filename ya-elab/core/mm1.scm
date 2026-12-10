# MM1 compatibility for transpiled proof files (ELABORATOR.md E12.3, tools/mm1-transpile). MM1's
# builtins the transpiler maps to ya-lisp names need nothing here; this is the rest:
#   (fresh PRE)                    refine PRE, then every metavariable left is a new dummy auxN
#   (exact DUMMIES PROOF)          the proof term mm0-rs found, replay-checked only (E12.8)
#   (frozen-proof DUMMIES PROOF)   its MMU proof as it is, judged by mm0-rs and mm0-c only (E12.6)
#   (mm1-string X)  (mm1-nth N L)  MM1's ->string and nth (#undef past the end)
#   (mm1-atom? X)                  MM1's atom?, true of a dummy! value too
#   (mm1-dummy NAME SORT)          MM1's dummy!: (:dummy NAME SORT), which refine makes the dummy
#                                  NAME of SORT; unlike MM1 it does not shadow a variable NAME
# and, ported by hand, the Lisp of R0.2b's library/logic.mm1, MM1 tactics on hidden state that the
# transpiler maps here instead of translating

(define-library (core mm1)
	(import (owl toplevel) (core tactic))
	(export fresh foldl refine-extra-args exact frozen-proof mm1-string mm1-nth mm1-atom? mm1-dummy)
	(begin
		(define (fresh pre) (tac-then (refine pre) metas-to-dummies))

		(define (exact dummies proof) (list ':exact dummies proof))

		(define (frozen-proof dummies proof) (list ':frozen dummies proof))

		# MM1's #undef: truthy, equal only to itself
		(define mm1-undef (list 'undef))

		(define (dummy-value? x) (and (pair? x) (eq? (car x) ':dummy)))

		(define (mm1-atom? x) (or (symbol? x) (dummy-value? x)))

		# the strings of a reversed list, joined
		(define (concat rev) (fold (λ (acc s) (string-append s acc)) "" rev))

		# a string as it is, anything else as MM1 prints it, strings inside quoted
		(define (mm1-string x)
			(define (show x top)
				(cond
					((string? x) (if top x (string-append "\"" x "\"")))
					((symbol? x) (symbol->string x))
					((number? x) (number->string x 10))
					((eq? x #t) "#t")
					((eq? x #f) "#f")
					((null? x) "()")
					((eq? x mm1-undef) "#undef")
					((dummy-value? x) (symbol->string (cadr x)))
					((pair? x)
						(let loop ((x (cdr x)) (acc (list (show (car x) #f) "(")))
							(cond
								((null? x) (concat (cons ")" acc)))
								((and (pair? x) (not (dummy-value? x))) (loop (cdr x) (ilist (show (car x) #f) " " acc)))
								(else (concat (ilist ")" (show x #f) " . " acc))))))
					(else (error "->string: a value MM1 prints in a way not mapped:" x))))
			(show x #t))

		# past the end of l is #undef, as in MM1
		(define (mm1-nth n l)
			(cond
				((not (pair? l)) mm1-undef)
				((= n 0) (car l))
				(else (mm1-nth (- n 1) (cdr l)))))

		# refine makes (:dummy NAME SORT) the dummy NAME of SORT at its first use
		(define (mm1-dummy name sort) (list ':dummy name sort))

		# logic.mm1: (def (foldl l z s) (if (null? l) z (foldl (tl l) (s z (hd l)) s)))
		(define (foldl l z s) (if (null? l) z (foldl (cdr l) (s z (car l)) s)))

		# logic.mm1's refine-extra-args, for (set-option F extra-args refine-extra-args): arguments
		# past a theorem's hypotheses are modus ponens steps
		(define (refine-extra-args e ps) (foldl ps e (λ (acc p) (list 'ax_mp p acc))))))
