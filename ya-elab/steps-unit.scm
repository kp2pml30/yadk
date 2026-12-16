# The proof form (issue #7, I7.2; core/steps.scm): proofs in steps that elaborate, some with the
# tactics of tests/steps/logic.scm. tests/steps.sh checks them on both stores and has mm0-c judge them
#   ya-lisp ya-elab/steps-unit.scm check

(import (core file) (core main) (prefix (tests steps logic) logic:))

(define F (proof-file "tests/steps/logic.mm0"))
(import-unit F logic:F)

(theorem F a1i ((a b wff) (h #"b")) #"a -> b" (proof (ax_1 h)))

# a step in the proof of the next, each stated; the last item is a step's name
(theorem F stated ((a b wff) (h1 #"a") (h2 #"a -> b")) #"b /\ a"
	(proof
		(h3 #"b" (ax_mp h2 h1))
		(h4 #"b /\ a" (by conj h3 h1))
		h4))
# the type of h3 is what the term proves; step names are hypotheses in refine terms, as @ has them
(theorem F synthesized ((a b c wff) (h1 #"a") (h2 #"a -> b")) #"c -> b"
	(proof
		(h3 (ax_mp h2 h1))
		(ax_mp ax_1 @ h3)))
(theorem F only_last ((a wff) (h #"a")) #"a" (proof h))
(theorem F renamed ((a wff) (h #"a")) #"a" (proof (h2 h) (h3 #"a" h2) h3))
# an unused step
(theorem F unused ((a b wff) (h #"a")) #"b -> a" (proof (h2 #"a /\ a" (ax_an h h)) (a1i h)))
# a term argument as _ is solved in its step, from the stated type or a hypothesis
(theorem F solved ((a b wff) (h1 #"a") (h2 #"a -> b")) #"b"
	(proof (h3 (! ax_mp _ ?x h2 h1)) h3))
# stated up to unfolding
(theorem F unfolded ((a wff) (h #"a")) #"both a"
	(proof (h2 #"both a" (ax_an h h)) (h3 #"a /\ a" h2) h3))
# more arguments than hypotheses: the unit's extra-args option, as in any refine term
(theorem F extra ((a b wff) (h1 #"a -> a -> b") (h2 #"a")) #"b" (proof (h3 #"b" (h1 h2 h2)) h3))
# y, a name of no variable, is 1 dummy of the declaration in both steps
(theorem F dummies ((a wff) (h #"a")) #"a"
	(proof
		(h2 #"P y -> a" (a1i h))
		(h3 #"al y (P y -> a)" (ax_gen h2))
		(ax_inst h3)))
# a step may be named as a term
(theorem F term_name ((a wff) (h #"a")) #"a" (proof (im h) (zero #"a" im) zero))
# unnamed hypotheses are not in a tactic's context
(theorem F unnamed ((a wff) (_ #"a") (h #"a")) #"a" (proof (by assumption)))

# tactics: as a step, as the last item, at a subproof whose goal is known
(theorem F tactics ((a b wff) (h1 #"a -> b") (h2 #"a")) #"b /\ a"
	(proof
		(h3 #"a" (by assumption))
		(h4 #"b" (by search :cert (h1 h2)))
		(ax_an (by assumption) (by assumption))))
(theorem F certified ((a b c wff) (h1 #"a -> b -> c") (h2 #"a") (h3 #"b")) #"b -> a -> c"
	(proof (by search :cert (intro intro h1 h2 h3))))
# a subproof's goal that a sibling before it gives
(theorem F known_later ((a b c wff) (h1 #"a -> b") (h2 #"a")) #"c -> b"
	(proof (a1i (ax_mp h1 (by assumption)))))
# a dummy made for allz's or allw's takes no name of a hypothesis or step, not of a later one either
(def F local allz ((a wff) (dummy y nat)) wff #"al y (P y -> a)")
(def F local allw ((a wff) (dummy z nat)) wff #"al z (P z -> a)")
(theorem F aux_hyp ((a wff) (aux1 #"allz a")) #"allw a" (proof aux1))
(theorem F aux_step ((a wff) (h #"allz a")) #"allw a" (proof (h2 #"allw a" h) (aux1 #"allz a" h2) (aux2 aux1) aux2))
# a tactic's ?x is not the source's
(tactic F own_x (λ (goal ctx args cert) (values '(ax_mp (! ax_1 a ?x) h) #f)))
(theorem F metavariables ((a b wff) (h #"a")) #"(b -> a) /\ (a -> b -> a)"
	(proof (ax_an (by own_x) (! ax_1 ?x b))))

(define main (proof-main F))
