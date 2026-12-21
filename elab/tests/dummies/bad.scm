# Errors of with-dummies, 1 a theorem
(import (core file) (core main) (core mm1) (core tactic) (prefix (tests steps logic) logic:))

(define F (proof-file "tests/steps/logic.mm0"))
(import-unit F logic:F)

(def F local allp ((dummy y nat)) wff #"al y (P y)")
(def F local impz ((a wff) (dummy y nat)) wff #"al y (P y) -> a")

(define inst '(ax_inst (ax_gen (ax_1 h))))
(theorem F too_few ((a b wff) (h #"a") (k #"b")) #"a /\ b"
	(with-dummies (aux1) '(ax_an (ax_inst (ax_gen (ax_1 h))) (ax_inst (ax_gen (ax_1 k))))))
(theorem F too_many ((a wff) (h #"a")) #"a" (with-dummies (aux1 aux2) inst))
(theorem F none_left ((a wff) (h #"a")) #"a" (with-dummies (aux1) 'h))
# a metavariable that is no argument by itself
(theorem F unfolded ((a wff) (h #"impz a") (k #"allp")) #"a" (with-dummies () '(ax_mp h k)))
# a forgotten argument: b of the middle step
(theorem F no_dummies ((a wff)) #"a -> a" (with-dummies (b) '(ax_mp (ax_mp ax_2 ax_1) ax_1)))
(theorem F a_variable ((a wff) (h #"a")) #"a" (with-dummies (a) inst))
(theorem F in_term ((a b wff) (h #"a") (k #"b")) #"a /\ b"
	(with-dummies (aux1) '(ax_an (ax_inst (ax_gen (ax_1 h))) (!! ax_inst aux1 (ax_gen (ax_1 k))))))
(theorem F twice ((a b wff) (h #"a") (k #"b")) #"a /\ b"
	(with-dummies (x x) '(ax_an (ax_inst (ax_gen (ax_1 h))) (ax_inst (ax_gen (ax_1 k))))))
(theorem F no_list ((a wff) (h #"a")) #"a" (with-dummies aux1 inst))
(theorem F no_name ((a wff) (h #"a")) #"a" (with-dummies (1) inst))
# names that terms read otherwise, and the empty one
(theorem F reserved ((a wff) (h #"a")) #"a" (with-dummies (_) inst))
(theorem F a_meta ((a wff) (h #"a")) #"a" (with-dummies (?x) inst))
(theorem F empty_name ((a wff) (h #"a")) #"a" (with-dummies (||) inst))
(theorem F in_have ((a wff) (h #"a")) #"a" (tac-then (have 'l "a" (with-dummies () inst)) (refine 'l)))
(theorem F open_have ((a b wff) (h #"a") (k #"b")) #"a /\ b"
	(tac-then (have 'l "a /\\ b" (refine '(ax_an _ _))) (with-dummies () inst) (refine 'k) (refine 'l)))
(theorem F of_tactic ((a wff) (h #"a")) #"a" (mm1-proof (mm1-with-dummies (x y) (tac-return inst))))
(theorem F open_goal ((a wff) (h #"a")) #"a" (mm1-proof (mm1-with-dummies (x) (tac-return '(ax_inst (ax_gen _))))))
# the goal a by leaves may use the have after it
(theorem F by_goal ((a wff) (h #"a")) #"a"
	(tac-then (refine `(ax_mp (ax_1 h) ,(by (refine '_)))) (have 'l "a" (refine 'h))))
# a proof that reaches itself through 2 haves, which extract reports
(theorem F cycle ((a wff) (h #"a")) #"a"
	(tac-then (have 'l "a" (tac-return #t))
		(tac-bind (mm1-get-goals) (λ (gs) (mm1-set-goals (cadr gs) (car gs))))
		(have 'm "a" (refine 'l)) (refine 'm) (with-dummies () 'm)))

(define main (proof-main F))
