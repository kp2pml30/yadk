# with-dummies and sorts: a free one, which has no dummies, and a provable one that has
(import (core file) (core main) (core mm1) (core tactic))

(define F (proof-file "tests/dummies/sorts.mm0"))
(delimiter F #"(" #")")
(sort F wff provable)
(sort F ord free)
(term F al ((bound x ord) (p (wff x))) wff)
(term F all ((bound p wff) (q (wff p))) wff)
(axiom F gen ((bound x ord) (p (wff x)) (_ #"p")) #"al x p")
(axiom F inst ((bound x ord) (p wff) (_ #"al x p")) #"p")
(axiom F all_gen ((bound p wff) (q (wff p)) (_ #"q")) #"all p q")
(axiom F all_elim ((bound p wff) (q (wff p)) (_ #"all p q")) #"q")

(def F local allp ((dummy p wff)) wff #"all p p")
(theorem F free_sort ((p wff) (h #"p")) #"p" (with-dummies (z) '(inst (gen h))))
# the dummy of allp, met first as a whole statement, where nothing says its sort
(theorem F later_sort ((h #"allp")) #"allp"
	(tac-then (mm1-have 'l '_ (by (with-dummies (z) '(all_elim h)))) (refine '(all_gen l))))

(define main (proof-main F))
