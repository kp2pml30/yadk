# Transpiled from R0.2b/arithmetic/transport.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2b arithmetic transport)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2b arithmetic laws) F) R0.2b/arithmetic/laws:)
		(prefix (only (base R0.2b word ordinal generic lift) F) R0.2b/word/ordinal/generic/lift:))
	(export F)
	(begin
		(define F (unit "R0.2b/arithmetic/transport.mm1"))
		(import-unit F R0.2b/arithmetic/laws:F)
		(import-unit F R0.2b/word/ordinal/generic/lift:F)
		(theorem F labelUnique ((x y set) (A class)) #"x = A -> y = A -> x =s y"
			(fresh
				'(exp @ Lsyl (bi1i mSetEq) @ !! iald i @ bitr4d (Lsyl (!! eal i) anl) (Lsyl (!! eal i) anr))))
		(theorem F tagElt ((x set) (A B class)) #"A = B -> (x ec. A <-> x ec. B)"
			(fresh '(!! get i @ bi1d @ bieqd (ibid ax_8b (Lsyl ax_8b eqcom)) (ibid ax_8b (Lsyl ax_8b eqcom)))))
		(theorem F labelledR ((A B class) (x y set)) #"(A e. B) -> (x = A /\ y = B) -> x es. y"
			(fresh
				'(!! eex v @ exp @ Lsyl (bi1i mMember) @ mpbird (Lsyl tagElt anrr) @ Lmpd anlr
					(Lsyl ax_8b (sylc labelUnique anll anrl)))))
		(theorem F plusClassParam ((x y p set)) #"x =s y -> (p ec. plusClass x <-> p ec. plusClass y)"
			(fresh '(syl5bb plusBeta @ syl6bbr plusBeta @ !! exeqd b @ !! exeqd r @ aneq2d foldL)))
		(theorem F relParam ((x y v w set))
			#"x =s y -> (iterEdge v w (plusClass x) <-> iterEdge v w (plusClass y))"
			(fresh '(!! exeqd p @ aneq2d plusClassParam)))
		(theorem F closedParam ((x y C I z set))
			#"x =s y -> (foldClosed C I z (plusClass x) <-> foldClosed C I z (plusClass y))"
			(fresh
				'(aneq2d @ !! aleqd n @ !! aleqd m @ !! aleqd v @ !! aleqd w @ imeq2d @ imeq2d @ imeq1d
					relParam)))
		(theorem F tFirstArg ((x y n v set)) #"x =s y -> (zTimes x n v <-> zTimes y n v)"
			(fresh '(!! exeqd e @ aneq2d @ !! exeqd C @ aneq2d @ !! aleqd I @ imeq1d closedParam)))))
