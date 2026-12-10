# Transpiled from R0.2b/pairs/pairs.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2b pairs pairs)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2b library sets) F) R0.2b/library/sets:))
	(export F)
	(begin
		(define F (unit "R0.2b/pairs/pairs.mm1"))
		(import-unit F R0.2b/library/sets:F)
		(def F upair ((a b u set) (dummy z set)) wff #"A. z (z es. u <-> z =s a \/ z =s b)")
		(def F branchVal ((p wff) (a b z set)) wff #"(p /\ z =s a) \/ (~p /\ z =s b)")
		(theorem F pairFuncL ((bound x z set) (a b set) (p wff))
			#"p -> E. x A. z (branchVal p a b z -> z =s x)"
			'(put @ exp @ iald @ eord (exp @ eqtr4d anrr anll) (exp @ sylc absurdr anlr anrl)))
		(theorem F pairFuncR ((bound x z set) (a b set) (p wff))
			#"~p -> E. x A. z (branchVal p a b z -> z =s x)"
			'(put @ exp @ iald @ eord (exp @ sylc absurd anlr anrl) (exp @ eqtr4d anrr anll)))
		(theorem F pairFunc ((bound x y z set) (a b set) (p (wff y)))
			#"A. y E. x A. z (branchVal p a b z -> z =s x)"
			'(ax_gen @ cases pairFuncL pairFuncR))
		(def F tags ((d e set) (dummy y set)) wff #"(E. y (y es. d /\ y =s e)) /\ E. y (y es. d /\ ~y =s e)")
		(theorem F inputL ((a b z y d e set))
			#"z =s a -> (y es. d /\ y =s e) -> (y es. d /\ branchVal (y =s e) a b z)"
			'(exp @ iand anrl (orld @ iand anrr anl)))
		(theorem F inputR ((a b z y d e set))
			#"z =s b -> (y es. d /\ ~y =s e) -> (y es. d /\ branchVal (y =s e) a b z)"
			'(exp @ iand anrl (orrd @ iand anrr anl)))
		(theorem F rangeEq ((a b z d e set) (bound y set))
			#"((E. y (y es. d /\ y =s e)) /\ E. y (y es. d /\ ~y =s e)) -> ((E. y (y es. d /\ branchVal (y =s e) a b z)) <-> z =s a \/ z =s b)"
			'(ibid (La1i @ !! eex y @ Lsyl (eor (orld anr) (orrd anr)) anr)
				(eord (Lsyl (Lcom12 @ !! eximd y inputL) anl) (Lsyl (Lcom12 @ !! eximd y inputR) anr))))
		(theorem F imageSet ((a b d e set) (bound u z y set))
			#"E. u A. z (z es. u <-> E. y (y es. d /\ branchVal (y =s e) a b z))"
			'(ax_rep pairFunc))
		(theorem F pairBound ((a b d e set) (bound u set)) #"tags d e -> E. u upair a b u"
			'(mpi (!! imageSet u z y) @ !! eximd u @ !! alimd z @ Lsyl (Lcom12 bitr) (!! rangeEq y)))
		(theorem F emptyNo ((a e set)) #"zEmpty e -> ~a es. e"
			'(!! get i @ con3d memberFlip))
		(theorem F emptyDiff ((e y set)) #"zEmpty e -> e es. y -> ~y =s e"
			'(Lsyl (Lcom12 @ con3d @ Lcom12 ax_9) emptyNo))
		(theorem F leftTag ((d e set) (bound y set)) #"e es. d -> E. y (y es. d /\ y =s e)"
			'(put @ exp @ iand (imp memberFlip) anl))
		(theorem F rightTag ((d e set) (bound y set))
			#"zEmpty e -> (E. y (e es. y /\ y es. d)) -> E. y (y es. d /\ ~y =s e)"
			'(eximd @ exp @ iand anrr (sylc emptyDiff anl anrl)))
		(theorem F elemEq ((a b c set)) #"a =s b -> (a es. c <-> b es. c)"
			'(ibid ax_8 memberFlip))
		(theorem F follow ((e d set) (bound y z set))
			#"A. y (y es. d -> E. z (y es. z /\ z es. d)) -> e es. d -> E. z (e es. z /\ z es. d)"
			'(!! get y @ bi1d @ imeqd elemEq (!! exeqd z @ aneq1d elemEq)))
		(theorem F fromInf ((a b e d set) (bound u y z set))
			#"(e es. d /\ A. y (y es. d -> E. z (y es. z /\ z es. d))) -> zEmpty e -> E. u upair a b u"
			'(expcom @ Lsyl pairBound @ iand (Lsyl (!! leftTag z) anrl)
				(sylc (!! rightTag z) anl (sylc (!! follow y z) anrr anrl))))
		(theorem F fromEmpty ((a b e set) (bound u set)) #"zEmpty e -> E. u upair a b u"
			'(!! eex d (!! fromInf u y z) (!! ax_inf d y z)))
		(theorem F pub pairExists ((a b set) (bound u set)) #"E. u upair a b u"
			'(!! eex e fromEmpty (!! emptySet e)))
		(def F zOp ((a b p set) (dummy s t set)) wff #"E. s E. t (upair a a s /\ upair a b t /\ upair s t p)")
		(theorem F pack2 ((a b set) (bound s t p set)) #"(upair a a s /\ upair a b t) -> E. p zOp a b p"
			'(mpi (!! pairExists p) @ !! eximd p @ exp @ Lsyl (!! iex s) (!! iex t)))
		(theorem F withSingleton ((a b set) (bound s p set)) #"upair a a s -> E. p zOp a b p"
			'(!! eex t (expcom @ !! pack2 s t p) (!! pairExists t)))
		(theorem F pub orderedPairExists ((a b set) (bound p set)) #"E. p zOp a b p"
			'(!! eex s (!! withSingleton s p) (!! pairExists s)))))
