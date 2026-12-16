# Unit tests of the tactics, run as a proof file: every theorem must elaborate except inline_bad,
# whose procedure gives no proof node, and forged, whose tactic assigns its goal a wrong proof that
# the replay checker must reject (core/check.sh)
#   ya-lisp ya-elab/core-unit.scm check

(import (core file) (core main) (only (core tactic) state-get state-put ok))

(define P (proof-file "../third-party/mm0/examples/peano.mm0"))

(delimiter P #"( [ { ~" #"} ] ) ,")
(sort P wff strict provable)
(term P im ((p q wff)) wff)
(infixr P im #"->" 25)
(term P not ((p wff)) wff)
(prefix P not #"~" 41)
(axiom P ax_1 ((a b wff)) #"a -> b -> a")
(axiom P ax_2 ((a b c wff)) #"(a -> b -> c) -> (a -> b) -> a -> c")
(axiom P ax_3 ((a b wff)) #"(~a -> ~b) -> b -> a")
(axiom P ax_mp ((a b wff) (_ #"a -> b") (_ #"a")) #"b")
(set-option P extra-args (λ (e ps) (fold (λ (acc p) (list 'ax_mp acc p)) e ps)))

(theorem P a1i ((a b wff) (h #"b")) #"a -> b" '(ax_1 h))
(theorem P mpd ((a b c wff) (h1 #"a -> b") (h2 #"a -> b -> c")) #"a -> c" '(ax_2 h2 h1))

# the first branch binds metavariables and fails; the second starts from the old state
(theorem P orelse ((a b wff) (h #"b")) #"a -> b"
	(tac-orelse (refine '(ax_2 h)) (refine '(ax_1 h))))

# refine leaves 2 goals, get-goals sees them, focus solves the first alone
(theorem P goals ((a b c wff) (h1 #"a -> b") (h2 #"a -> b -> c")) #"a -> c"
	(tac-then
		(refine '(mpd _ ?second))
		(tac-bind get-goals
			(λ (gs)
				(if (and (= (length gs) 2) (eq? (car (cadr gs)) '?second))
					(tac-return #t)
					(tac-fail "expected 2 goals, the second ?second"))))
		(focus (refine 'h1))
		(refine 'h2)))

# have proves a -> a once and uses it twice
(theorem P have_twice ((a wff)) #"a -> a"
	(tac-then
		(have 'aa #"a -> a" (refine '(mpd (! ax_1 _ a) ax_1)))
		(refine '(mpd aa (a1i aa)))))

# a math string and a named metavariable as explicit arguments
(theorem P strings ((a b wff)) #"(a -> b) -> a -> (a -> b)"
	'(! ax_1 #"a -> b" ?x))

# a tactic inside a refine term proves its part, whose target refine knows by then
(theorem P inline ((a b wff) (h #"b")) #"a -> b"
	(list 'ax_mp (by (refine 'ax_1)) 'h))

# a procedure there must give a proof node
(theorem P inline_bad ((a b wff) (h #"b")) #"a -> b"
	(list 'ax_mp (λ (tgt s) (ok #t s)) 'h))

# a wrong proof put in place of refine: ax_1 at the wrong arguments
(theorem P forged ((a wff)) #"a -> a"
	(λ (s)
		(lets ((S (state-get s 'S)) (st (state-get s 'st)) (goal (car (state-get s 'goals))) (x (cdr (get (state-get s 'vars) 'a #f))))
			(ok #t
				(pipe s
					(state-put 'goals '())
					(state-put 'assigned (put (state-get s 'assigned) (car goal) (list 'app 'ax_1 (list x x) '() '()))))))))

(define main (proof-main P))
