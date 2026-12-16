# Proofs the elaborator and the replay checker must reject, each with the kind that names why
# (core/check.sh lists them): raw proofs are put in place by forge, bypassing refine. The theorems
# named ok_* must pass
#   ya-lisp ya-elab/core-reject.scm check

(import (core file) (core main) (only (core tactic) state-get state-put ok) (only (core mm1) mm1-string mm1-nth mm1-atom? mm1-dummy))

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
(term P z () nat)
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

# not a declaration form: its third word is no declaration's line
(define (unused dv_refine x) x)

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

# conversions: nn unfolds to its body at its arguments, and :sym turns a conversion around
(def P local nn ((p wff)) wff #"~ ~ p")
(theorem P ok_conv ((a b wff)) #"nn a -> b -> nn a"
	(forge '(:conv (im (nn a) (im b (nn a))) (im (:unfold nn (a) () (not (not a))) (im b (:unfold nn (a) () (not (not a))))) (ax1 ((not (not a)) b)))))
(theorem P ok_conv_refine ((a b wff)) #"nn a -> b -> nn a" 'ax1)
(theorem P unfold_body ((a b wff)) #"nn a -> b -> nn a"
	(forge '(:conv (im (nn a) (im b (nn a))) (im (:unfold nn (a) () (not a)) (im b (:unfold nn (a) () (not a)))) (ax1 ((not a) b)))))
(theorem P unfold_args ((a b wff)) #"nn a -> b -> nn a"
	(forge '(:conv (im (nn a) (im b (nn a))) (im (:unfold nn () () (not (not a))) (im b (nn a))) (ax1 ((not (not a)) b)))))
(theorem P unfold_term ((a b wff)) #"a -> b -> a"
	(forge '(:conv (im a (im b a)) (:unfold im (a (im b a)) () (im a (im b a))) (ax1 (a b)))))
(theorem P sym_side ((a b wff)) #"nn a -> b -> nn a"
	(forge '(:conv (im (nn a) (im b (nn a))) (im (:sym (:unfold nn (a) () (not (not a)))) (im b (nn a))) (ax1 ((not (not a)) b)))))
(theorem P sym_refl ((a b wff)) #"a -> b -> a" (forge '(:conv (im a (im b a)) (:sym (im a (im b a))) (ax1 (b a)))))
# sorts and bound arguments
(theorem P sort_arg ((bound x nat) (a b wff)) #"a -> b -> a" (forge '(ax1 (x b))))
(theorem P bound_term ((bound y nat)) #"~ eq z y" (forge '(dist ((z) y))))
(theorem P bound_regular ((n nat) (bound y nat)) #"~ eq n y" (forge '(dist (n y))))
# at a bound binder a name is a variable, as in mm0-rs: z is a new dummy, not the term z
(theorem P bound_refine ((bound y nat)) #"~ eq z y" '(! dist z y))
(theorem P bound_meta ((bound y nat)) #"~ eq z y" 'dist)
# a name that is no variable or term is a dummy only where mm0-c allows one: wff is strict
(theorem P typo_name ((a b wff)) #"a -> b -> a" '(! ax1 a bb))
(theorem P thm_as_term ((a b wff)) #"a -> b -> a" '(! ax1 a ax1))
# in a formula too, as in mm0-rs: u v are new dummies of nat, the 1 sort that parses; bb would be
# 1 of wff, the sort its position asks for, which has no dummies
(theorem P ok_formula_dummy ((bound x y nat)) #"~ eq x y" '(! mp #"~ eq u v" _ (mp ax1 dist) dist))
(theorem P formula_unknown ((a b wff)) #"a -> b -> a" '(! ax1 a #"bb"))
# a hypothesis' name in a term is a dummy, as in mm0-rs (R2.2-zf.1a's seq_indBase); in a formula at
# a wff position it is an unknown name, as any other
(theorem P ok_hyp_as_dummy ((a wff) (h #"a")) #"a" '(mp (! ax6 h a) (mp (! ax5 h a) h)))
(theorem P hyp_in_formula ((a b wff) (h #"a")) #"a -> b -> a" '(! ax1 a #"h"))
# a term name alone is the term with holes for its arguments, never a dummy
(def P local sc ((n nat)) nat #"n")
(theorem P ok_bare_term ((a wff)) #"eq (sc z) (sc z) -> a -> eq (sc z) (sc z)" '(! ax1 (eq sc sc)))
# dummies as mm0-c takes them: of no strict or free sort, 55 at most; named as a hypothesis too
(define (forge-dummies ds p) (λ (s) ((forge p) (state-put s 'dummies ds))))
(theorem P dummy_strict ((a b wff)) #"a -> b -> a" (forge-dummies '((w wff)) '(ax1 (a b))))
(theorem P ok_dummy_hyp ((a b wff) (h #"a")) #"b -> a" (forge-dummies '((h nat)) '(mp (a (im b a)) (ax1 (a b)) h)))
(theorem P dummies_past_55 ((a b wff)) #"a -> b -> a"
	(forge-dummies (map (λ (i) (list (string->symbol (string-append "v" (number->string i 10))) 'nat)) (iota 0 1 56)) '(ax1 (a b))))
(theorem P ok_dummies_55 ((a b wff)) #"a -> b -> a"
	(forge-dummies (map (λ (i) (list (string->symbol (string-append "v" (number->string i 10))) 'nat)) (iota 0 1 55)) '(ax1 (a b))))
# the dummy of an unfolding is disjoint from its arguments (mm0-c's CMD_UNIFY_DUMMY): dx p
# unfolds to al y p for a y that p does not use
(def P local dx ((p wff) (dummy y nat)) wff #"al y p")
(theorem P dummy_arg_refine ((bound x nat)) #"dx (eq x x) -> eq x x" '(! ax6 x))
(theorem P dummy_arg_forged ((bound x nat)) #"dx (eq x x) -> eq x x"
	(forge '(:conv (im (dx (eq x x)) (eq x x)) (im (:unfold dx ((eq x x)) (x) (al x (eq x x))) (eq x x)) (ax6 (x (eq x x))))))
# nested: dw's dummy meets no variable and becomes a new dummy aux1, which the dx inside then takes
(def P local dw ((dummy y nat)) wff #"al y (dx (eq y y))")
(def P local dv ((dummy y nat)) wff #"al y (al y (eq y y))")
(theorem P dummy_arg_nested ((h #"dv")) #"dw" 'h)
# MM1's dummy!: the dummy y of nat, taken where an unfolding needs one; of the wrong sort it fails
(theorem P ok_mm1_dummy ((a wff)) #"dx a -> a" `(! ax6 ,(mm1-dummy 'y 'nat) a))
(theorem P mm1_dummy_sort ((a wff)) #"dx a -> a" `(! ax6 ,(mm1-dummy 'y 'wff) a))
(theorem P mm1_dummy_var ((bound y nat) (a wff)) #"dx a -> a" `(! ax6 ,(mm1-dummy 'y 'nat) a))
# MM1's ->string prints any value, nth past the end is #undef, atom? holds of a dummy
(theorem P ok_mm1_lisp ((a b wff)) #"a -> b -> a"
	(if (and (equal? (mm1-string (list 'a "s" 1 #true '() (mm1-dummy 'y 'nat))) "(a \"s\" 1 #t () y)")
			(equal? (mm1-string (cons 1 2)) "(1 . 2)") (equal? (mm1-string "s") "s")
			(eq? (mm1-nth 5 '(1 2)) (mm1-nth 0 '())) (mm1-atom? (mm1-dummy 'y 'nat)) (not (mm1-atom? '(y))))
		'ax1 'dist))
# hypotheses
(theorem P hyp_wrong ((a b wff) (h1 #"a -> b") (h2 #"b")) #"b" (forge '(mp (a b) h1 h2)))
(theorem P hyp_missing ((a b wff) (h1 #"a -> b") (h2 #"a")) #"b" (forge '(mp (a b) h1)))
(theorem P hyp_unknown ((a b wff) (h1 #"a -> b") (h2 #"a")) #"b" (forge '(mp (a b) h1 h3)))
(theorem P ok_hyp ((a b wff) (h1 #"a -> b") (h2 #"a")) #"b" (forge '(mp (a b) h1 h2)))
# a failed public theorem ends the prefix of the .mm0 the file proves: 12, not 14
(theorem P pub pub_bad ((a b wff)) #"a -> b -> a" 'dist)
(theorem P pub pub_after ((a b wff)) #"a -> b -> a" 'ax1)

(define main (proof-main P))
