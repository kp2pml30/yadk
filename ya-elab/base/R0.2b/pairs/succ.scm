# Transpiled from R0.2b/pairs/succ.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2b pairs succ)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2b pairs pairs) F) R0.2b/pairs/pairs:)
		(prefix (only (base R0.2b library omega) F) R0.2b/library/omega:))
	(export F)
	(begin
		(define F (unit "R0.2b/pairs/succ.mm1"))
		(import-unit F R0.2b/pairs/pairs:F)
		(import-unit F R0.2b/library/omega:F)
		(theorem F upAt ((a b d k set)) #"upair a b d -> (k es. d <-> k =s a \/ k =s b)"
			'(!! get i @ bi1d @ bieqd elemEq (bitrd (oreq1d eqeq1) (oreq2d eqeq1))))
		(theorem F upLeft ((a b d set)) #"upair a b d -> a es. d"
			'(mpbiri (orl eqid) upAt))
		(theorem F upRight ((a b d set)) #"upair a b d -> b es. d"
			'(mpbiri (orr eqid) upAt))
		(def F zUnionElt ((i d set) (dummy w set)) wff #"E. w (i es. w /\ w es. d)")
		(theorem F zUnionI ((i d t set)) #"(i es. t /\ t es. d) -> zUnionElt i d"
			'(!! put w @ exp @ iand (sylc (Lsyl ax_9 eqcom) anl anrl) (sylc memberFlip anl anrr)))
		(theorem F unionFits ((a t d set) (bound i set))
			#"(a es. d /\ t es. d /\ a es. t) -> A. i ((i es. a \/ i =s a) -> zUnionElt i d)"
			'(iald @ eord (exp @ Lsyl zUnionI @ iand anr (anwl anll))
				(exp @ Lsyl zUnionI @ iand (sylc memberFlip anr anlr) (anwl anlr))))
		(theorem F boundedSucc ((a D set) (bound i b set))
			#"A. i ((i es. a \/ i =s a) -> i es. D) -> E. b zSucc a b"
			'(mpi (! separate D b i #"i es. a \/ i =s a") @ !! eximd b @ !! al2imi i @ Lsyl (Lcom12 bitr)
				bian1a))
		(theorem F coverSucc ((a t d D set) (bound i b set))
			#"(a es. d /\ t es. d /\ a es. t) -> A. i (zUnionElt i d -> i es. D) -> E. b zSucc a b"
			'(exp @ Lsyl (!! boundedSucc i b) @ sylc (!! al2imi i (Lcom12 imim2)) (Lsyl unionFits anl) anr))
		(theorem F withDomain ((a t d set) (bound b set)) #"(a es. d /\ t es. d /\ a es. t) -> E. b zSucc a b"
			'(!! eex D (Lcom12 @ !! coverSucc i b) (!! ax_un D i w)))
		(theorem F withTag ((a t set) (bound b set)) #"a es. t -> E. b zSucc a b"
			'(!! eex d (exp @ Lsyl withDomain @ iand (iand (Lsyl upLeft anl) (Lsyl upRight anl)) anr)
				(!! pairExists d)))
		(theorem F pub successorExists ((a set) (bound b set)) #"E. b zSucc a b"
			'(!! eex t (Lsyl withTag anl) (!! ax_inf t y z)))))
