# with-dummies on logic.mm0: explicit.scm has the same proofs with the names in the terms
(import (core file) (core main) (core mm1) (prefix (tests steps logic) logic:))

(define F (proof-file "tests/steps/logic.mm0"))
(import-unit F logic:F)

(def F local allp ((dummy y nat)) wff #"al y (P y)")
(def F local impz ((a wff) (dummy y nat)) wff #"al y (P y) -> a")
(theorem F none ((a wff) (h #"a")) #"a" (with-dummies () 'h))
(theorem F one ((a wff) (h #"a")) #"a" (with-dummies (y) '(ax_inst (ax_gen (ax_1 h)))))
# in the order the metavariables were made, whatever the names are
(theorem F two ((a b wff) (h #"a") (k #"b")) #"a /\ b"
	(with-dummies (aux2 aux1) '(ax_an (ax_inst (ax_gen (ax_1 h))) (ax_inst (ax_gen (ax_1 k))))))
# next to a dummy the term names
(theorem F beside ((a b wff) (h #"a") (k #"b")) #"a /\ b"
	(with-dummies (aux1) '(ax_an (ax_inst (ax_gen (ax_1 h))) (!! ax_inst aux2 (ax_gen (ax_1 k))))))
# names from a helper's parameter
(define (inst names h) (with-dummies ,names `(ax_inst (ax_gen (ax_1 ,h)))))
(theorem F helper ((a wff) (h #"a")) #"a" (inst '(z) 'h))
(theorem F part ((a wff) (h #"a")) #"a" ((lambda (x) (with-dummies (,x) '(ax_inst (ax_gen (ax_1 h))))) 'z))
# the term a tactic gives; names from a variable `v`
(define (inst%m v h) (mm1-proof (mm1-with-dummies ,v (tac-return `(ax_inst (ax_gen (ax_1 ,h)))))))
(theorem F computed ((a wff) (h #"a")) #"a" (inst%m '(z) 'h))
# a tactic that refines its term itself, and one whose first goal is closed
(theorem F refined ((a wff) (h #"a")) #"a" (mm1-proof (mm1-with-dummies (z) (mm1-refine '(ax_inst (ax_gen (ax_1 h)))))))
(theorem F closed ((a b wff) (h #"a") (k #"b")) #"a /\ b"
	(mm1-proof
		(tac-then (refine '(ax_an _ _))
			(tac-bind (mm1-get-goals)
				(λ (gs)
					(tac-then (mm1-set-goals (car gs) (car gs) (cadr gs)) (mm1-refine 'h)
						(mm1-with-dummies (z) (tac-return '(ax_inst (ax_gen (ax_1 k)))))))))))
# in proofs that are no part of the theorem's yet, and after another
(theorem F lemma ((a wff) (h #"a")) #"a" (tac-then (have 'l "a" (with-dummies (z) '(ax_inst (ax_gen (ax_1 h))))) (refine 'l)))
(theorem F part_of ((a wff) (h #"a")) #"a"
	(refine `(ax_mp (ax_1 h) ,(by (with-dummies (z) '(ax_inst (ax_gen (ax_1 h))))))))
(theorem F again ((a wff) (h #"a")) #"a"
	(tac-then (with-dummies (y) '(ax_inst (ax_gen (ax_1 _)))) (with-dummies (z) '(ax_inst (ax_gen (ax_1 h))))))
# the dummy of a definition
(theorem F unfolded ((a wff) (h #"impz a") (k #"allp")) #"a" (with-dummies (z) '(ax_mp h k)))

(define main (proof-main F))
