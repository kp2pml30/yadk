# MM1 compatibility for transpiled proof files (ELABORATOR.md E12.3, tools/mm1-transpile). MM1's
# builtins the transpiler maps to ya-lisp names need nothing here; this is the rest:
#   (fresh PRE)                    refine PRE, then every metavariable left is a new dummy auxN
#   (exact DUMMIES PROOF)          the proof term mm0-rs found, replay-checked only (E12.8)
#   (frozen-proof DUMMIES PROOF)   its MMU proof as it is, judged by mm0-rs and mm0-c only (E12.6)
# and, ported by hand, the Lisp of R0.2b's library/logic.mm1: frozen imports bring declarations,
# not Lisp

(define-library (core mm1)
	(import (owl toplevel) (core tactic))
	(export fresh foldl refine-extra-args exact frozen-proof)
	(begin
		(define (fresh pre) (tac-then (refine pre) metas-to-dummies))

		(define (exact dummies proof) (list ':exact dummies proof))

		(define (frozen-proof dummies proof) (list ':frozen dummies proof))

		# logic.mm1: (def (foldl l z s) (if (null? l) z (foldl (tl l) (s z (hd l)) s)))
		(define (foldl l z s) (if (null? l) z (foldl (cdr l) (s z (car l)) s)))

		# logic.mm1's refine-extra-args, for (set-option F extra-args refine-extra-args): arguments
		# past a theorem's hypotheses are modus ponens steps
		(define (refine-extra-args e ps) (foldl ps e (λ (acc p) (list 'ax_mp p acc))))))
