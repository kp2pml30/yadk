# Transpiled from R0.2b/library/induction.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2b library induction)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2b library omega) F) R0.2b/library/omega:))
	(export F)
	(begin
		(define F (unit "R0.2b/library/induction.mm1"))
		(import-unit F R0.2b/library/omega:F)
		(def F zIndC ((P class) (dummy a b z set)) wff
			#"(A. z (zEmpty z -> z ec. P)) /\ A. a A. b (a ec. P -> zSucc a b -> b ec. P)")
		(def F local meet ((D U set) (P class) (dummy i set)) wff #"A. i (i es. U <-> i es. D /\ i ec. P)")
		(theorem F meetAt ((D U set) (P class) (bound i set))
			#"meet D U P -> (i es. U <-> i es. D /\ i ec. P)"
			'eal)
		(theorem F indBase ((bound z set) (D set)) #"zInd D -> zEmpty z -> z es. D"
			(fresh '(Lsyl (!! eal z) anl)))
		(theorem F indCBase ((bound z set) (P class)) #"zIndC P -> zEmpty z -> z ec. P"
			(fresh '(Lsyl (!! eal z) anl)))
		(theorem F indCStep ((bound a b set) (P class)) #"zIndC P -> a ec. P -> zSucc a b -> b ec. P"
			(fresh '(Lsyl (!! eal b) @ Lsyl (!! eal a) anr)))
		(def F local indPrem ((D U set) (P class)) wff #"zInd D /\ zIndC P /\ meet D U P")
		(theorem F meetBase ((bound z set) (D U set) (P class)) #"indPrem D U P -> zEmpty z -> z es. U"
			'(exp @ mpbird (Lsyl meetAt anlr) @ iand (Lmpd anr (Lsyl indBase an3l))
				(Lmpd anr (Lsyl indCBase anllr))))
		(theorem F meetStep ((bound a b set) (D U set) (P class))
			#"indPrem D U P -> a es. U -> zSucc a b -> b es. U"
			'(exp @ exp @ mpbird (Lsyl meetAt anllr) @ iand
				(Lmpd anr @ Lmpd (anld @ mpbid (Lsyl meetAt anllr) anlr) (Lsyl indStepAt an4l))
				(Lmpd anr @ Lmpd (anrd @ mpbid (Lsyl meetAt anllr) anlr) (Lsyl indCStep an3lr))))
		(theorem F meetInd ((bound D U set) (P class)) #"indPrem D U P -> zInd U"
			(fresh '(iand (!! iald z @ !! meetBase z) (!! iald a @ !! iald b @ !! meetStep a b))))
		(theorem F indApply ((bound D U n set) (P class)) #"indPrem D U P -> zNat n -> n ec. P"
			'(exp @ anrd @ mpbid (Lsyl meetAt anlr) (Lmpd anr @ Lsyl naturalMinimal @ anwl meetInd)))
		(theorem F pub omegaInduction ((bound D n set) (P class)) #"zInd D -> zIndC P -> zNat n -> n ec. P"
			(fresh
				'(exp @ mpi (! separate D U i (welc i P)) @ Lcom12 @ !! eex U @ Lcom12 @ exp @ !! indApply D U
					n)))))
