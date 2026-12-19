# named.scm with the dummies' names in the terms
(import (core file) (core main) (prefix (tests steps logic) logic:))

(define F (proof-file "tests/steps/logic.mm0"))
(import-unit F logic:F)

(def F local allp ((dummy y nat)) wff #"al y (P y)")
(def F local impz ((a wff) (dummy y nat)) wff #"al y (P y) -> a")
(def F local ign ((x nat) (a wff)) wff #"a /\ a")
(theorem F none ((a wff) (h #"a")) #"a" 'h)
(theorem F one ((a wff) (h #"a")) #"a" '(!! ax_inst y (ax_gen (ax_1 h))))
(theorem F two ((a b wff) (h #"a") (k #"b")) #"a /\ b"
	'(ax_an (!! ax_inst aux2 (ax_gen (ax_1 h))) (!! ax_inst aux1 (ax_gen (ax_1 k)))))
(theorem F twice ((a wff) (h #"a")) #"a /\ a"
	'(ax_an (!! ax_inst aux2 (ax_gen (ax_1 h))) (!! ax_inst aux1 (ax_gen (ax_1 h)))))
(theorem F beside ((a b wff) (h #"a") (k #"b")) #"a /\ b"
	'(ax_an (!! ax_inst aux1 (ax_gen (ax_1 h))) (!! ax_inst aux2 (ax_gen (ax_1 k)))))
(theorem F helper ((a wff) (h #"a")) #"a" '(!! ax_inst z (ax_gen (ax_1 h))))
(theorem F part ((a wff) (h #"a")) #"a" '(!! ax_inst z (ax_gen (ax_1 h))))
(theorem F computed ((a wff) (h #"a")) #"a" '(!! ax_inst z (ax_gen (ax_1 h))))
(theorem F refined ((a wff) (h #"a")) #"a" '(!! ax_inst z (ax_gen (ax_1 h))))
(theorem F closed ((a b wff) (h #"a") (k #"b")) #"a /\ b" '(ax_an h (!! ax_inst z (ax_gen (ax_1 k)))))
(theorem F lemma ((a wff) (h #"a")) #"a" (tac-then (have 'l "a" (refine '(!! ax_inst z (ax_gen (ax_1 h))))) (refine 'l)))
(theorem F part_of ((a wff) (h #"a")) #"a" '(ax_mp (ax_1 h) (!! ax_inst z (ax_gen (ax_1 h)))))
(theorem F again ((a wff) (h #"a")) #"a" '(!! ax_inst y (ax_gen (ax_1 (!! ax_inst z (ax_gen (ax_1 h)))))))
(theorem F used ((a wff) (h #"a")) #"a" '(!! ax_inst z (ax_gen (ax_1 h))))
(theorem F late ((a wff) (h #"a")) #"a" '(!! ax_inst z (ax_gen (ax_1 h))))
(theorem F open_have ((a b wff) (h #"a") (k #"b")) #"a /\ b" '(ax_an (!! ax_inst z (ax_gen (ax_1 h))) k))
(theorem F made_open ((a b wff) (h #"a") (k #"b")) #"a /\ b" '(ax_an (!! ax_inst z (ax_gen (ax_1 h))) k))
(theorem F above ((a b wff) (h #"a") (k #"b")) #"a /\ b" '(ax_an (!! ax_inst z (ax_gen (ax_1 h))) k))
(theorem F above_by ((a b wff) (h #"a") (k #"b")) #"a /\ b"
	'(ax_an (!! ax_inst z (ax_gen (ax_1 h))) (ax_mp (ax_1 k) k)))
(theorem F of_goal ((a wff) (h #"a /\ a")) #"a /\ a" (tac-then (have 'l "ign z a" (refine 'h)) (refine 'l)))
(theorem F of_hyp ((a wff) (h #"a /\ a")) #"a /\ a" (tac-then (have 'l "ign z a" (refine 'h)) (refine 'l)))
(theorem F unfolded ((a wff) (h #"impz a") (k #"allp")) #"a" '(! ax_mp (al z _) _ h k))

(define main (proof-main F))
