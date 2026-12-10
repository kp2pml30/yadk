# Transpiled from R0.2b/library/omega.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2b library omega)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2b library sets) F) R0.2b/library/sets:))
	(export F)
	(begin
		(define F (unit "R0.2b/library/omega.mm1"))
		(import-unit F R0.2b/library/sets:F)
		(def F zSucc ((a b set) (dummy i set)) wff #"A. i (i es. b <-> i es. a \/ i =s a)")
		(def F zInd ((D set) (dummy a b z set)) wff
			#"(A. z (zEmpty z -> z es. D)) /\ A. a A. b (a es. D -> zSucc a b -> b es. D)")
		(def F zNat ((n set) (dummy D set)) wff #"A. D (zInd D -> n es. D)")
		(def F zOmega ((O set) (dummy n set)) wff #"A. n (n es. O <-> zNat n)")
		(theorem F pub naturalZero ((bound z set)) #"zEmpty z -> zNat z"
			(fresh '(!! iald D @ Lcom12 @ Lsyl (!! eal z) anl)))
		(theorem F indStepAt ((bound a b set) (D set)) #"zInd D -> a es. D -> zSucc a b -> b es. D"
			(fresh '(Lsyl (!! eal b) @ Lsyl (!! eal a) anr)))
		(theorem F pub naturalStep ((bound a b set)) #"zSucc a b -> zNat a -> zNat b"
			(fresh
				'(exp @ !! iald D @ exp @ Lmpd anll @ Lmpd (Lmpd anr (Lsyl (!! eal D) anlr))
					(Lsyl (!! indStepAt a b) anr))))
		(theorem F pub naturalMinimal ((bound D set) (n set)) #"zInd D -> zNat n -> n es. D"
			'(Lcom12 eal))
		(theorem F pub omegaFromInductive ((bound D O set)) #"zInd D -> E. O zOmega O"
			(fresh
				'(mpi (! separate D O n (zNat n)) @ eximd @ alimd @ Lsyl (Lcom12 bitr) @ Lsyl bian1a
					naturalMinimal)))))
