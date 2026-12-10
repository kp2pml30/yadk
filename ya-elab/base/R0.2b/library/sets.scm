# Transpiled from R0.2b/library/sets.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2b library sets)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2b library logic) F) R0.2b/library/logic:))
	(export F)
	(begin
		(define F (unit "R0.2b/library/sets.mm1"))
		(import-unit F R0.2b/library/logic:F)
		(theorem F put ((bound x set) (t set) (p (wff x)) (q wff) (h #"x =s t -> q -> p")) #"q -> E. x p"
			'(mpi ax_6 @ eximd @ Lcom12 h))
		(theorem F put1 ((bound x set) (t set) (p (wff x)) (h #"x =s t -> p")) #"E. x p"
			'(eximi h ax_6))
		(theorem F get ((bound x set) (t set) (p (wff x)) (q wff) (h #"x =s t -> p -> q")) #"A. x p -> q"
			'(ax_3 @ sylib exnal @ put @ con3d h))
		(theorem F memberFlip ((a b c set)) #"a =s b -> b es. c -> a es. c"
			'(Lsyl ax_8 eqcom))
		(theorem F sepFunc ((bound x y z set) (p (wff z))) #"A. y E. x A. z ((z =s y /\ p) -> z =s x)"
			'(ax_gen @ put1 @ iald @ syl5 anl @ Lcom12 eqtr4))
		(theorem F sepNorm ((bound y z set) (a set) (p (wff z)))
			#"(E. y (y es. a /\ (z =s y /\ p))) <-> (z es. a /\ p)"
			'(ibii (eex @ iand (sylc memberFlip anrl anl) anrr)
				(put @ Lcom12 @ exp @ iand (sylc memberFlip anr anll) (iand (Lsyl eqcom anr) anlr))))
		(theorem F pub separate ((a set) (bound x z set) (p (wff z))) #"E. x A. z (z es. x <-> z es. a /\ p)"
			'(eximi (alimi @ syl6bb (!! sepNorm y) Lid) (ax_rep sepFunc)))
		(def F zEmpty ((z set) (dummy i set)) wff #"A. i ~i es. z")
		(theorem F pub emptySet ((bound z set)) #"E. z zEmpty z"
			'(eximi (alimi @ mti (notnot1 tru) (syl6 anr Lbi1)) (! separate a z i (wn wtru))))))
