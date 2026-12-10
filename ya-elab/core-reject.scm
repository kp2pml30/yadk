# Proofs the elaborator and the replay checker must reject, each with the kind that names why
# (core/check.sh lists them): raw proofs are put in place by forge, bypassing refine. The theorems
# named ok_* must pass
#   ya-lisp ya-elab/core-reject.scm check

(import (core file) (only (core tactic) state-get state-put ok))

(define P (proof-file "core/reject.mm0"))

(delimiter P #"( ) ~")
(sort P wff strict provable)
(sort P nat)
(term P im ((p q wff)) wff)
(infixr P im #"->" 25)
(term P not ((p wff)) wff)
(prefix P not #"~" 41)
(term P al ((bound x nat) (p (wff x))) wff)
(term P eq ((a b nat)) wff)
(axiom P ax1 ((a b wff)) #"a -> b -> a")
(axiom P ax5 ((bound x nat) (p wff)) #"p -> al x p")
(axiom P ax6 ((bound x nat) (p (wff x))) #"al x p -> p")
(axiom P dist ((bound x y nat)) #"~ eq x y")
(axiom P mp ((a b wff) (_ #"a -> b") (_ #"a")) #"b")

# a tactic that proves the goal with the raw proof p
(define (forge p)
	(λ (s)
		(let ((goal (car (state-get s 'goals))))
			(ok #t (pipe s (state-put 'goals '()) (state-put 'assigned (put (state-get s 'assigned) (car goal) (list 'hyp p))))))))

# disjoint variables: ax5's p must not contain x; ax6's may
(theorem P ok_dv ((bound x y nat)) #"eq y y -> al x (eq y y)" 'ax5)
(theorem P ok_dv_dep ((bound x y nat)) #"al x (eq x y) -> eq x y" 'ax6)
(theorem P dv_refine ((bound x y nat)) #"eq x y -> al x (eq x y)" 'ax5)
(theorem P dv_forged ((bound x y nat)) #"eq x y -> al x (eq x y)" (forge '(ax5 (x (eq x y)))))
# 2 bound binders take 2 distinct variables
(theorem P ok_distinct ((bound x y nat)) #"~ eq x y" 'dist)
(theorem P same_refine ((bound x nat)) #"~ eq x x" 'dist)
(theorem P same_forged ((bound x nat)) #"~ eq x x" (forge '(dist (x x))))
# malformed proof nodes are errors of their declaration, and the run goes on
(theorem P short_conv ((a b wff)) #"a -> b -> a" (forge '(:conv a)))
(theorem P no_arg_list ((a b wff)) #"a -> b -> a" (forge '(ax1 5)))
(theorem P number_arg ((a b wff)) #"a -> b -> a" (forge '(ax1 (5 b))))
(theorem P number_proof ((a b wff)) #"a -> b -> a" (forge 5))
(theorem P improper ((a b wff)) #"a -> b -> a" (forge '(ax1 (a . b))))
(theorem P short_unfold ((a b wff)) #"a -> b -> a" (forge '(:conv (im a (im b a)) (:unfold) (ax1 (a b)))))
(theorem P long_sym ((a b wff)) #"a -> b -> a" (forge '(:conv (im a (im b a)) (:sym a b) (ax1 (a b)))))
(theorem P ok_after ((a b wff)) #"a -> b -> a" (forge '(ax1 (a b))))

(define main (proof-main P))
