# Transpiled from yair/base.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (r111 yair base)
	(import (owl toplevel)
		(core file)
		(core mm1))
	(export F)
	(begin
		(define F (unit "yair/base.mm1"))
		(frozen F "out/frozen/r111-pairfun.mmu" "../work/R0.2b/pairs/pairfun.mm0")
		(set-option F extra-args refine-extra-args)
		(frozen F "out/frozen/r111-insert.mmu" "../work/R0.2b/pairs/insert.mm0")
		(set-option F extra-args refine-extra-args)
		(theorem F elemEq2 ((a b c set)) #"a =s b -> (c es. a <-> c es. b)"
			'(ibid ax_9 memberFrom))
		(theorem F upCongU ((a b u w set)) #"u =s w -> (upair a b u <-> upair a b w)"
			(fresh '(!! aleqd z @ bieq1d elemEq2)))
		(theorem F opCongP ((a b p q set)) #"p =s q -> (zOp a b p <-> zOp a b q)"
			(fresh '(!! exeqd s @ !! exeqd t @ aneq2d upCongU)))
		(theorem F opCongA ((a b c p set)) #"a =s c -> (zOp a b p <-> zOp c b p)"
			(fresh '(!! exeqd s @ !! exeqd t @ aneq1d @ aneqd (bitrd upInL upInR) upInL)))
		(theorem F opCongB ((a b d p set)) #"b =s d -> (zOp a b p <-> zOp a d p)"
			(fresh '(!! exeqd s @ !! exeqd t @ aneq1d @ aneq2d upInR)))
		(theorem F opNonEmpty ((a b p set)) #"zOp a b p -> ~ zEmpty p"
			(fresh '(!! eex s @ !! eex t @ Lsyl (Lcon2 emptyNo) (Lsyl upLeft anr))))
		(theorem F emptyCong ((a b set)) #"a =s b -> (zEmpty a <-> zEmpty b)"
			(fresh '(!! aleqd i @ noteqd elemEq2)))
		# Outcomes of one block execution: UB, jump to a configuration, tagged non-jump outcomes
		(def F yU ((o set)) wff #"zEmpty o")
		(def F yJc ((o c set) (dummy z set)) wff #"E. z (zEmpty z /\ zOp z c o)")
		(def F yT1 ((w set) (dummy z set)) wff #"E. z (zEmpty z /\ upair z z w)")
		(def F yX ((o r m set) (dummy t w set)) wff #"E. w (yT1 w /\ E. t (zOp r m t /\ zOp w t o))")
		(def F yA ((o set) (dummy w z set)) wff #"E. w (yT1 w /\ E. z (zEmpty z /\ zOp w z o))")
		(theorem F yJcNotU ((o c set)) #"yJc o c -> ~ yU o"
			(fresh '(!! eex z @ Lsyl opNonEmpty anr)))
		(theorem F yJcInj ((o c d set)) #"yJc o c -> yJc o d -> c =s d"
			(fresh '(!! eex z @ Lcom12 @ !! eex w @ Lcom12 @ exp @ Lsyl anr @ sylc opInject anlr anrr)))
		(theorem F tagNotJc ((w t o c set)) #"yT1 w -> zOp w t o -> ~ yJc o c"
			(fresh
				'(!! eex z @ exp @ !! nexd y @ Lsyl inot @ exp @ sylc absurd (Lsyl emptyNo (Lsyl anl anr))
					(sylc ax_9 (Lsyl anl (sylc opInject anlr anrr)) (Lsyl upLeft (Lsyl anr anll))))))
		(theorem F tagGood ((bound c set) (w t o set) (K (wff c)))
			#"yT1 w -> zOp w t o -> (~ yU o /\ A. c (yJc o c -> K))"
			'(exp @ iand (Lsyl opNonEmpty anr) (iald @ Lsyl absurd (imp tagNotJc))))
		(theorem F yXGood ((bound c set) (o r m set) (K (wff c)))
			#"yX o r m -> (~ yU o /\ A. c (yJc o c -> K))"
			(fresh '(!! eex w @ imp @ Lcom12 @ !! eex t @ Lcom12 @ exp @ Lsyl (imp tagGood) (iand anl anrr))))
		(theorem F yAGood ((bound c set) (o set) (K (wff c))) #"yA o -> (~ yU o /\ A. c (yJc o c -> K))"
			(fresh '(!! eex w @ imp @ Lcom12 @ !! eex z @ Lcom12 @ exp @ Lsyl (imp tagGood) (iand anl anrr))))
		(theorem F yJcCong ((o c d set)) #"c =s d -> (yJc o c <-> yJc o d)"
			(fresh '(!! exeqd z @ aneq2d opCongB)))
		(theorem F clCong ((a b set) (A class)) #"a =s b -> (a ec. A <-> b ec. A)"
			'(ibid ax_8b (Lsyl ax_8b eqcom)))
		(theorem F clabE ((bound x set) (c set) (J (wff x)) (K wff) (h #"x =s c -> (J <-> K)"))
			#"c ec. {x | J} <-> K"
			(fresh
				'(bitr ax_clab @ ibii
					(!! get y @ exp @ Lmpd anl @ Lsyl
						(!! get x @ exp @ exp @ mpbid (Lsyl h anll) (Lmpd (sylc eqtr4 anll anr) anlr))
						(Lmpd anl anr))
					(!! iald y @ exp @ !! iald x @ exp @ mpbird (Lsyl h (sylc eqtr anr anlr)) anll))))
		(theorem F yJcCongO ((o o2 c set)) #"o =s o2 -> (yJc o c <-> yJc o2 c)"
			(fresh '(!! exeqd z @ aneq2d opCongP)))))
