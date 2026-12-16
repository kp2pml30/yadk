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

(define main (proof-main F))
