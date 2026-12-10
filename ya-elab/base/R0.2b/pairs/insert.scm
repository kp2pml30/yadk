# Transpiled from R0.2b/pairs/insert.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2b pairs insert)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2b pairs succ) F) R0.2b/pairs/succ:))
	(export F)
	(begin
		(define F (unit "R0.2b/pairs/insert.mm1"))
		(import-unit F R0.2b/pairs/succ:F)
		(def F zInsert ((a k b set) (dummy i set)) wff #"A. i (i es. b <-> i es. a \/ i =s k)")
		(theorem F insFits ((a k t d set) (bound i set))
			#"(a es. d /\ t es. d /\ k es. t) -> A. i ((i es. a \/ i =s k) -> zUnionElt i d)"
			'(iald @ eord (exp @ Lsyl zUnionI @ iand anr (anwl anll))
				(exp @ Lsyl zUnionI @ iand (sylc memberFlip anr anlr) (anwl anlr))))
		(theorem F boundedInsert ((a k D set) (bound i b set))
			#"A. i ((i es. a \/ i =s k) -> i es. D) -> E. b zInsert a k b"
			'(mpi (! separate D b i #"i es. a \/ i =s k") @ !! eximd b @ !! al2imi i @ Lsyl (Lcom12 bitr)
				bian1a))
		(theorem F coverInsert ((a k t d D set) (bound i b set))
			#"(a es. d /\ t es. d /\ k es. t) -> A. i (zUnionElt i d -> i es. D) -> E. b zInsert a k b"
			'(exp @ Lsyl (!! boundedInsert i b) @ sylc (!! al2imi i (Lcom12 imim2)) (Lsyl insFits anl) anr))
		(theorem F insDomain ((a k t d set) (bound b set))
			#"(a es. d /\ t es. d /\ k es. t) -> E. b zInsert a k b"
			'(!! eex D (Lcom12 @ !! coverInsert i b) (!! ax_un D i w)))
		(theorem F insTag ((a k t set) (bound b set)) #"k es. t -> E. b zInsert a k b"
			'(!! eex d (exp @ Lsyl insDomain @ iand (iand (Lsyl upLeft anl) (Lsyl upRight anl)) anr)
				(!! pairExists d)))
		(theorem F pub insertExists ((a k set) (bound b set)) #"E. b zInsert a k b"
			'(!! eex t (Lsyl insTag anl) (!! ax_inf t y z)))
		(theorem F pub insertAt ((a k b i set)) #"zInsert a k b -> (i es. b <-> i es. a \/ i =s k)"
			'(!! get j @ bi1d @ bieqd elemEq (bitrd (oreq1d elemEq) (oreq2d eqeq1))))))
