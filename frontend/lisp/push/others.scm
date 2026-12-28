# What a body does with other blocks and lambdas that are the same: the rule has more variables than a congruence by the tactic can have
(define-library (frontend lisp push others)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(prefix (only (frontend lisp push good) F) frontend/lisp/push/good:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/others"))
		(import-unit F frontend/lisp/push/good:F)
		# the congruence of the rule by hand, with 1 name for each variable on both sides
		(theorem F lcnRelC ((bound i y set) (G wff) (P Q (wff i y)) (h #"G -> (P <-> Q)")) #"G -> relationClass i y P = relationClass i y Q"
			'(!! mAbsCond x1 (!! exeqd i (!! exeqd y (aneq2d h)))))
		(theorem F lcnHasC ((P R B T J class)) #"P = R -> (lpg_block P B T J <-> lpg_block R B T J)" (proof (by congr)))
		(theorem F lcnOpC ((M L S E G J class)) #"M = L -> (lpg_op M S E G J <-> lpg_op L S E G J)" (proof (by congr)))
		(theorem F lcnGroupC ((M L S R T class)) #"M = L -> (lpg_group M S R T <-> lpg_group L S R T)" (proof (by congr)))
		(define same '(La1i biid))
		(define op-c '(Lsyl lcnOpC anl))
		(define group-c '(Lsyl lcnGroupC anl))
		(define has-c '(Lsyl lcnHasC anr))
		(define (case-c names p) (all names `(aneqd ,p ,same)))
		(theorem F lcnRuleC ((M L P R class) (bound i y a b c e f g h j k l m n o p q r s t x set)) #"M = L /\ P = R -> lpg_rule P M = lpg_rule R L"
			`(!! lcnRelC i y
				,(fold (λ (before p) (if before `(oreqd ,before ,p) p)) #false
					(list
						(case-c '(e s g k f o) op-c)
						same
						(case-c '(a b c s g k f o j h) `(aneqd ,op-c ,same))
						(case-c '(a b c s g k f n j h m) `(aneqd ,same (aneqd ,has-c ,same)))
						(case-c '(a b s g k f o j) `(aneqd ,op-c ,same))
						(case-c '(a b s g k f n j m) `(aneqd ,same (aneqd ,has-c ,same)))
						(case-c '(x a b s g k f o j) `(aneqd ,op-c ,same))
						(case-c '(x a b s g k f n j m) `(aneqd ,same (aneqd ,has-c ,same)))
						(case-c '(e s g k f n j) `(aneqd ,has-c ,same))
						(case-c '(e s g k f r t j) `(aneqd ,group-c ,same))
						same
						(case-c '(e a s g k f l o j) `(aneqd ,op-c ,same))
						(case-c '(e a s g k f l j m n p q r) `(aneqd ,same (aneqd ,same (aneqd ,has-c ,same))))))))
		(theorem F lcnIndC ((A B X class)) #"A = B -> (sx_ind A X <-> sx_ind B X)" (proof (by congr)))
		(theorem F lcnDoesC ((M L P R E Z G K F J class)) #"M = L /\ P = R -> (lpg_expr P M E Z G K F J <-> lpg_expr R L E Z G K F J)"
			'(Lsyl lcnIndC (!! lcnRuleC i1 y1 a1 b1 c1 e1 f1 g1 h1 j1 k1 l1 m1 n1 o1 p1 q1 r1 s1 t1 x1)))
		(theorem F lcnOnlyByC ((M L B X class)) #"M = L -> (lpr_only M B X <-> lpr_only L B X)" (proof (by congr)))
	))
