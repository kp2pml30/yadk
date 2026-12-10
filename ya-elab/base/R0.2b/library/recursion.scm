# Transpiled from R0.2b/library/recursion.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2b library recursion)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2b library induction) F) R0.2b/library/induction:)
		(prefix (only (base R0.2b pairs pairs) F) R0.2b/pairs/pairs:))
	(export F)
	(begin
		(define F (unit "R0.2b/library/recursion.mm1"))
		(import-unit F R0.2b/library/induction:F)
		(import-unit F R0.2b/pairs/pairs:F)
		(def F iterEdge ((a b set) (R class) (dummy p set)) wff #"E. p (zOp a b p /\ p ec. R)")
		(def F iterClosed ((C B set) (R class) (I set) (dummy a b i set)) wff
			#"(A. i (i es. C -> i es. B -> i es. I)) /\ A. a A. b (a es. I -> b es. C -> iterEdge a b R -> b es. I)")
		(def F iterAt ((C B set) (R class) (n set) (dummy I set)) wff
			#"n es. C /\ A. I (iterClosed C B R I -> n es. I)")
		(def F iterGraph ((C B set) (R class) (K set) (dummy n set)) wff #"A. n (n es. K <-> iterAt C B R n)")
		(theorem F iterGraphAt ((C B set) (R class) (K set) (bound n set))
			#"iterGraph C B R K -> (n es. K <-> iterAt C B R n)"
			'eal)
		(theorem F pub iterExists ((C B set) (R class) (bound K set)) #"E. K iterGraph C B R K"
			'(! separate C K n (wal I (wi (iterClosed C B R I) (wel n I)))))
		(theorem F closeBase ((C B set) (R class) (I set) (bound n set))
			#"iterClosed C B R I -> n es. C -> n es. B -> n es. I"
			(fresh '(Lsyl (!! eal n) anl)))
		(theorem F closeStep ((C B set) (R class) (I set) (bound a b set))
			#"iterClosed C B R I -> a es. I -> b es. C -> iterEdge a b R -> b es. I"
			(fresh '(Lsyl (!! eal b) @ Lsyl (!! eal a) anr)))
		(theorem F pub iterLeast ((C B set) (R class) (bound I set) (n set))
			#"iterAt C B R n -> iterClosed C B R I -> n es. I"
			'(Lsyl eal anr))
		(theorem F pub iterBase ((C B set) (R class) (bound n set)) #"n es. C -> n es. B -> iterAt C B R n"
			(fresh '(exp @ iand anl (!! iald I @ exp @ Lmpd anlr @ Lmpd anll (Lsyl closeBase anr)))))
		(theorem F pub iterStep ((C B set) (R class) (bound a b set))
			#"iterAt C B R a -> b es. C -> iterEdge a b R -> iterAt C B R b"
			(fresh
				'(exp @ exp @ iand anlr @ !! iald I @ exp @ Lmpd anlr @ Lmpd anllr @ Lmpd
					(Lmpd anr (Lsyl iterLeast an3l)) (Lsyl closeStep anr))))
		(def F iterGen ((C B set) (R class) (n set) (dummy a set)) wff
			#"n es. B \/ E. a (iterAt C B R a /\ iterEdge a n R)")
		(theorem F genIntro ((C B set) (R class) (bound n set))
			#"n es. C -> iterGen C B R n -> iterAt C B R n"
			(fresh '(eord iterBase (Lcom12 @ !! eex a @ imp @ com23 iterStep))))
		(def F local layer ((C B set) (R class) (U set) (dummy n set)) wff
			#"A. n (n es. U <-> n es. C /\ iterGen C B R n)")
		(theorem F layerAt ((C B set) (R class) (U set) (bound n set))
			#"layer C B R U -> (n es. U <-> n es. C /\ iterGen C B R n)"
			'eal)
		(theorem F layerExists ((C B set) (R class) (bound U set)) #"E. U layer C B R U"
			'(! separate C U n (iterGen C B R n)))
		(theorem F layerSub ((C B set) (R class) (U set) (bound n set))
			#"layer C B R U -> n es. U -> iterAt C B R n"
			'(syl6 (imp genIntro) @ bi1d layerAt))
		(theorem F layerBase ((C B set) (R class) (U set) (bound n set))
			#"layer C B R U -> n es. C -> n es. B -> n es. U"
			(fresh '(exp @ exp @ mpbird (Lsyl layerAt anll) @ iand anlr (orld anr))))
		(theorem F layerStep ((C B set) (R class) (U set) (bound a b set))
			#"layer C B R U -> a es. U -> b es. C -> iterEdge a b R -> b es. U"
			(fresh
				'(exp @ exp @ exp @ mpbird (Lsyl layerAt an3l) @ iand anlr
					(orrd @ Lsyl (!! iex a) @ iand (Lmpd anllr (Lsyl layerSub an3l)) anr))))
		(theorem F layerClosed ((C B set) (R class) (U set)) #"layer C B R U -> iterClosed C B R U"
			(fresh '(iand (!! iald i @ layerBase) (!! iald a @ !! iald b @ layerStep))))
		(theorem F layerOut ((C B set) (R class) (bound U n set))
			#"layer C B R U -> iterAt C B R n -> iterGen C B R n"
			'(exp @ anrd @ mpbid (Lsyl layerAt anl) (Lmpd (Lsyl layerClosed anl) (Lsyl iterLeast anr))))
		(theorem F pub iterUnfold ((C B set) (R class) (bound n set))
			#"iterAt C B R n <-> n es. C /\ iterGen C B R n"
			(fresh '(ibii (iand anl (!! eex U layerOut layerExists)) (imp genIntro))))))
