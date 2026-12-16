# Holes (issue #7, I7.1): every theorem but the ok_* and have_self / have_cycle ones leaves goals,
# each reported with its type, the hypotheses it may use and the variables; tests/holes.sh pins the
# output
#   ya-lisp ya-elab/holes-unit.scm check [--errors sexp]

(import (core file) (core main) (only (core tactic) state-get state-put ok goal-id))

(define F (proof-file "core/holes.mm0"))

(delimiter F #"( ) ~")
(sort F wff strict provable)
(sort F nat)
(term F im ((p q wff)) wff)
(infixr F im #"->" 25)
(term F al ((bound x nat) (p (wff x))) wff)
(term F P ((a nat)) wff)
(term F Q ((a nat)) wff)
(term F C ((a b nat)) wff)
(term F three () nat)
(term F five () nat)
(axiom F ax_1 ((a b wff)) #"a -> b -> a")
(axiom F ax_2 ((a b c wff)) #"(a -> b -> c) -> (a -> b) -> a -> c")
(axiom F ax_mp ((a b wff) (_ #"a -> b") (_ #"a")) #"b")
(axiom F ax_gen ((bound x nat) (p (wff x)) (_ #"p")) #"al x p")
(axiom F ax_inst ((bound x nat) (a wff) (_ #"al x (P x -> a)")) #"a")
(axiom F foo ((a b nat) (_ #"P a") (_ #"Q b")) #"C a b")
(set-option F extra-args (λ (e ps) (fold (λ (acc p) (list 'ax_mp acc p)) e ps)))

(theorem F ok_a1i ((a b wff) (h #"b")) #"a -> b" '(ax_1 h))
(theorem F ok_mpd ((a b c wff) (h1 #"a -> b") (h2 #"a -> b -> c")) #"a -> c" '(ax_2 h2 h1))
# term arguments as _ and ? are unification variables, solved here
(theorem F ok_terms ((h1 #"P three") (h2 #"Q five")) #"C three five" '(! foo _ ? h1 h2))

# ? and ?rest: both reported
(theorem F two_holes ((a b c wff) (h1 #"b") (h2 #"a -> b -> c")) #"a -> c"
	'(! ok_mpd a b c ? ?rest))
# holes inside a hole's sibling: their types share a metavariable no hole fixes
(theorem F nested ((a b c wff) (h1 #"b") (h2 #"a -> b -> c")) #"a -> c"
	'(ok_mpd (ok_a1i (ax_mp ?p ?q)) h2))
# a hole under al, whose type names the dummy x
(theorem F under ((a wff)) #"a"
	'(ax_inst (! ax_gen x _ ?h)))
# _ at hypothesis positions: unification computes their types from the conclusion
(theorem F inferred () #"C three five"
	'(foo _ _))
# a hypothesis not given: a goal with no hole in the term
(theorem F missing ((a b c wff) (h1 #"b") (h2 #"a -> b -> c")) #"a -> c"
	'(ok_mpd (ok_a1i h1)))
# a hole in the proof of have's aa may not use aa, though refine made it after have; the
# theorem's goal, there before have, may
(theorem F have_hyps ((a b wff) (h #"b")) #"a -> a"
	(tac-then
		(have 'aa #"a -> a" (tac-return #t))
		(refine '?inner)))
# a later have C is not given to a goal inside A's proof
(theorem F have_later ((a b wff) (h #"b")) #"a -> a"
	(tac-then
		(have 'A #"a -> a" (tac-return #t))
		(have 'C #"b" (tac-return #t))
		(refine 'h)
		(refine '?x)))
# nor to a goal inside a have's proof made in by
(theorem F have_in_by ((a b wff) (h #"b")) #"a -> a"
	(tac-then
		(refine (list 'ok_mpd (by (tac-then (have 'B #"a -> a" (tac-return #t)) (refine '?y))) '?z))
		(have 'D #"b" (refine 'h))))
# a have's proof naming the have: rejected where the term is elaborated
(theorem F have_self ((a wff)) #"a -> a"
	(tac-then
		(have 'A #"a -> a" (tac-return #t))
		(refine 'A)
		(refine 'A)))
# the same put in place past refine: extract finds the cycle instead of walking it forever
(theorem F have_cycle ((a wff)) #"a -> a"
	(tac-then
		(have 'A #"a -> a" (tac-return #t))
		(λ (s)
			(let ((goals (state-get s 'goals)))
				(ok #t (pipe s (state-put 'goals (cdr goals)) (state-put 'assigned (put (state-get s 'assigned) (goal-id (car goals)) '(hyp A)))))))
		(refine 'A)))
# goals dropped from the goal list unproved, as MM1's set-goals may: still each reported
(theorem F dropped ((a b c wff) (h1 #"b") (h2 #"a -> b -> c")) #"a -> c"
	(tac-then
		(refine '(ok_mpd ?p ?q))
		(λ (s) (ok #t (state-put s 'goals '())))))

(define main (proof-main F))
