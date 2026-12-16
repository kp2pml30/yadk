# The proof form's errors (issue #7, I7.2; core/steps.scm): every theorem but the ok_* ones fails.
# tests/steps.sh pins the reports, which have each failing step's name and line
#   ya-lisp ya-elab/steps-bad.scm check [--errors sexp]

(import (core file) (core main) (prefix (tests steps logic) logic:))

(define F (proof-file "tests/steps/logic.mm0"))
(import-unit F logic:F)

(theorem F ok_a1i ((a b wff) (h #"b")) #"a -> b" '(ax_1 h))
# an old refine term has no tactics
(theorem F old_by ((a wff) (h #"a")) #"a" '(by assumption))

# --Steps
# a failed stated step is a hypothesis of those after it, which fail for their own reasons only
(theorem F isolated ((a b wff) (h1 #"a") (h2 #"a -> b")) #"b /\ a"
	(proof
		(h3 #"b" (ax_mp h1 h2))
		(h4 #"b /\ a" (ax_an h3 h1))
		(h5 #"a /\ a"
			(ax_an h1
				h3))
		(ax_an h1 h4)))
# what uses a failed step with no stated type is not reported, if stated it is one more hypothesis
(theorem F dependent ((a b wff) (h1 #"a") (h2 #"a -> b")) #"b"
	(proof
		(h3 (ax_mp h1 h2))
		(h4 (ax_an h3 h1))
		(h5 #"b /\ b" (ax_an h3 h3))
		(h6 #"a" (by assumption))
		(h7 #"a /\ b" (by assumption))
		(h8 #"b" h5)
		h3))
# holes: their types and what they may use, the steps before them too
(theorem F holes ((a b wff) (h1 #"a")) #"b /\ a"
	(proof
		(h2 #"b" ?)
		(h3 #"a -> b" (ok_a1i _))
		(h4 (ax_an h1 ?x))
		(h5 #"b /\ b" (ax_an h2))
		(ax_an ?last h1)))
(theorem F unsolved ((a wff) (h #"a")) #"a"
	(proof
		(h2 (! ax_1 a _))
		(h3 #"a" (ax_mp (ok_a1i h) ax_1))
		h))
(theorem F disjoint ((bound x nat)) #"P x -> P x"
	(proof
		(h1 #"al x (P x -> P x)" ?)
		(h2 #"P x" (! ax_inst x (P x) h1))
		?))

# --Names
(theorem F clashes ((a b wff) (h1 #"a")) #"a"
	(proof
		(h1 #"b -> a" (ok_a1i h1))
		(a #"a" h1)
		(ax_an #"a" h1)
		(clashes #"a" h1)
		(h2 #"a" h1)
		(h2 #"a -> a" (ok_a1i h1))
		(by #"a" h1)
		(_ #"a" h1)
		(?h #"a" h1)
		(! #"a" h1)
		h2))
# a name that clashes keeps its meaning, and what mentions it its errors
(theorem F clash_kept ((a b wff) (h #"a")) #"a"
	(proof
		(h #"a" h)
		(h2 #"b" h)
		(a #"a" h)
		(h3 #"b" (! ax_mp a b h h))
		h))
# a name in a formula that names a step is no dummy
(theorem F captured ((a wff) (h #"a")) #"a"
	(proof
		(h2 #"a" h)
		(h3 #"al h2 (P h2) -> a" (ok_a1i h))
		(h4 #"al h4 (P h4) -> a" (ok_a1i h))
		(h5 (! ok_a1i (P h2) a h))
		(h6 #"P y -> a" (ok_a1i h))
		(y #"a" h)
		h))

# --Forms
(theorem F empty ((a wff)) #"a" (proof))
(theorem F no_last ((a wff) (h #"a")) #"a" (proof (h2 #"a" h)))
(theorem F dotted ((a wff) (h #"a")) #"a" (proof (h2 #"a" h) h2 . junk))
(theorem F dotted_last ((a wff) (h #"a")) #"a" (proof h . 5))
(theorem F dotted_step ((a wff) (h #"a")) #"a" (proof (h2 . 5) (h3 #"a" h . 5) (h4 #"a" (quote)) h))
# a last item that may be meant as a step
(theorem F step_last ((a b wff) (h1 #"a") (h2 #"a -> b")) #"b" (proof (h3 (ax_mp h2 h1))))
(theorem F malformed ((a wff) (h #"a")) #"a"
	(proof
		(h2 #"a")
		(h3 a h)
		(h4 #"a" h h)
		h
		(5 #"a" h)
		(h6)
		(h7 #"a" (ok_a1i . h))
		(h8 #"a" (:verb h h))
		(h9 #"a" ())
		5))
(theorem F statements ((a wff) (h #"a")) #"a"
	(proof
		(h2 #"a ->" h)
		(h3 #"zero" h)
		(h4 #"a -> b" (ok_a1i h))
		h))

# --Tactics
(tactic F liar (λ (goal ctx args cert) (values 'ax_1 #f)))
(tactic F hole (λ (goal ctx args cert) (values '? #f)))
(tactic F short (λ (goal ctx args cert) (values '(ax_mp) #f)))
(tactic F procedure (λ (goal ctx args cert) (values (λ (tgt s) s) #f)))
(tactic F internal (λ (goal ctx args cert) (values '(:verb (hyp h) (im a a)) #f)))
(tactic F nested (λ (goal ctx args cert) (values '(by assumption) #f)))
(tactic F mute (λ (goal ctx args cert) (values #f #f)))
(tactic F opaque (λ (goal ctx args cert) (values 'h (list car))))
(tactic F restless (λ (goal ctx args cert) (values 'h '(new))))
# its certificate is the term
(tactic F exactly (λ (goal ctx args cert) (values (or cert 'h) (or cert 'h))))
(tactic F show
	(λ (goal ctx args cert)
		(values #f (list->string (render (list goal args (get ctx 'hyps #f) (get ctx 'vars #f)) '())))))

(theorem F calls ((a b wff) (h #"a") (by #"a")) #"a" (proof (by assumption)))
(theorem F forms ((a b wff) (h #"a")) #"a"
	(proof
		(h1 #"a" (by))
		(h2 #"a" (by (assumption)))
		(h3 #"a" (by nothing))
		(h4 #"a" (by search :cert))
		(h5 #"a" (by search :cert (h) 1))
		(h6 #"a" (by search :cert #false))
		(h7 (by assumption))
		(h8 (ax_mp (by assumption) h))
		by))
(theorem F dotted_by ((a wff) (h #"a")) #"a"
	(proof
		(h2 #"a" (by exactly (1 . 2)))
		(h3 #"a" (by exactly :cert (1 . 2)))
		(h4 #"a" (by exactly . h))
		h))
# the ?x of a tactic's term and that of the source are 2, and neither gives the other a value
(tactic F named (λ (goal ctx args cert) (values '(ax_mp (! ax_1 a ?x) h) #f)))
(tactic F loose (λ (goal ctx args cert) (values '(ax_mp (ax_mp ax_1 h) ax_1) #f)))
(theorem F metavariables ((a b wff) (h #"a")) #"(b -> a) /\ a"
	(proof
		(h2 #"(b -> a) /\ a" (ax_an (by named) (ax_mp (ax_mp ax_1 h) (! ax_1 ?x b))))
		(h3 #"a" (by loose))
		(by mute)))
# a goal with a metavariable: the first premise of ax_mp, before h gives it
(theorem F open_goal ((a b wff) (h #"a") (h2 #"a -> b")) #"b"
	(proof
		(h3 #"b" (ax_mp (by assumption) h))
		(h4 #"b" (! ax_mp a _ (by assumption) (by assumption)))
		h4))
(theorem F gave_up ((a b wff) (h #"a")) #"b"
	(proof
		(h2 #"a -> b" (by assumption))
		(h3 #"b" (by search))
		(h4 #"b" (by mute))
		(h5 #"P y -> a" (ok_a1i h))
		(by show 1 (b "c"))))
(theorem F tactic_terms ((a b wff) (h #"a")) #"a"
	(proof
		(h1 #"a" (by liar))
		(h2 #"a" (by hole))
		(h3 #"a" (by short))
		(h4 #"a" (by procedure))
		(h5 #"a" (by internal))
		(h6 #"a" (by nested))
		(h7 #"a" (by opaque))
		(h8 #"b -> a" (ok_a1i (by liar)))
		h))
# no certificate: the error has the one found, each of a step's
(theorem F uncertified ((a b wff) (h1 #"a -> b") (h2 #"a")) #"b /\ (a -> b)"
	(proof
		(h3 #"b" (by search))
		(h4 #"a /\ b" (! ax_an a b (by search) (by search)))
		(ax_an h3 (by search))))
# a certificate is printed to be copied, but not a long one, and is what reads back
(tactic F long (λ (goal ctx args cert) (values 'h (iota 0 1 300))))
(tactic F spaced (λ (goal ctx args cert) (values 'h (string->symbol "a b"))))
(tactic F unread (λ (goal ctx args cert) (values 'h (string->symbol "#|"))))
(tactic F texts (λ (goal ctx args cert) (values 'h '("a\"b\\" 12 #true ()))))
(theorem F printed ((a wff) (h #"a")) #"a"
	(proof
		(h1 #"a" (by long))
		(h2 #"a" (by spaced))
		(h3 #"a" (by unread))
		(by texts)))
# a certificate the tactic refuses, that does not prove the goal, that is another or not needed
(theorem F stale ((a b wff) (h #"a")) #"b -> a"
	(proof
		(h1 #"b -> a" (by search :cert (h)))
		(h2 #"b -> a" (by search :cert h))
		(h3 #"b -> a" (by exactly :cert (ax_1 h)))
		(h4 #"b -> a" (by exactly :cert h))
		(h5 #"a" (by restless :cert (old)))
		(h6 #"a" (by assumption :cert (h)))
		(by search :cert (intro h1 h))))

# a step out of fuel leaves the others what it had
(set-option F fuel 30)
(theorem F fuel ((a wff) (h #"a")) #"a"
	(proof
		(h1 #"a" h)
		(h2 #"a -> (a -> a) -> (a -> a) -> (a -> a) -> (a -> a) -> (a -> a) -> (a -> a) -> (a -> a) -> (a -> a) -> (a -> a) -> (a -> a) -> a"
			(ok_a1i (ok_a1i (ok_a1i (ok_a1i (ok_a1i (ok_a1i (ok_a1i (ok_a1i (ok_a1i (ok_a1i (ok_a1i h))))))))))))
		(h3 #"a -> a" (ok_a1i h1))
		h1))
(theorem F ok_fuel ((a wff) (h #"a")) #"a" (proof (h1 #"a" h) h1))
# a good certificate without the fuel for its term is not stale
(theorem F fuel_cert ((a wff) (h #"a")) #"a -> (a -> a) -> (a -> a) -> (a -> a) -> (a -> a) -> (a -> a) -> (a -> a) -> (a -> a) -> a"
	(proof (by exactly :cert (ax_mp ax_1 (ax_mp ax_1 (ax_mp ax_1 (ax_mp ax_1 (ax_mp ax_1 (ax_mp ax_1 (ax_mp ax_1 (ax_mp ax_1 h)))))))))))

(define main (proof-main F))
