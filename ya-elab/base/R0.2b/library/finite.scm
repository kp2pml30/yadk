# Transpiled from R0.2b/library/finite.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2b library finite)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2b library induction) F) R0.2b/library/induction:)
		(prefix (only (base R0.2b pairs insert) F) R0.2b/pairs/insert:))
	(export F)
	(begin
		(define F (unit "R0.2b/library/finite.mm1"))
		(import-unit F R0.2b/library/induction:F)
		(import-unit F R0.2b/pairs/insert:F)
		(def F locallyInd ((C I set) (dummy a b z set)) wff
			#"(A. z (z es. C -> zEmpty z -> z es. I)) /\ A. a A. b (a es. I -> b es. C -> zSucc a b -> b es. I)")
		(def F finInside ((C n set) (dummy I set)) wff #"n es. C /\ A. I (locallyInd C I -> n es. I)")
		(def F finiteNat ((n set) (dummy C set)) wff #"E. C finInside C n")
		(def F local incl ((C D set) (dummy i set)) wff #"A. i (i es. C -> i es. D)")
		(theorem F localBase ((C I set) (bound z set)) #"locallyInd C I -> z es. C -> zEmpty z -> z es. I"
			(fresh '(Lsyl (!! eal z) anl)))
		(theorem F localStep ((C I set) (bound a b set))
			#"locallyInd C I -> a es. I -> b es. C -> zSucc a b -> b es. I"
			(fresh '(Lsyl (!! eal b) @ Lsyl (!! eal a) anr)))
		(theorem F finLeast ((C n set) (bound I set)) #"finInside C n -> locallyInd C I -> n es. I"
			'(Lsyl eal anr))
		(theorem F finBase ((C set) (bound z set)) #"z es. C -> zEmpty z -> finInside C z"
			(fresh '(exp @ iand anl (!! iald I @ exp @ Lmpd anlr @ Lmpd anll (Lsyl localBase anr)))))
		(theorem F finStep ((C set) (bound a b set)) #"finInside C a -> b es. C -> zSucc a b -> finInside C b"
			(fresh
				'(exp @ exp @ iand anlr @ !! iald I @ exp @ Lmpd anlr @ Lmpd anllr @ Lmpd
					(Lmpd anr (Lsyl finLeast an3l)) (Lsyl localStep anr))))
		(theorem F finIntro ((bound C set) (n set)) #"finInside C n -> finiteNat n"
			'iex)
		(theorem F pub finiteZero ((bound z set)) #"zEmpty z -> finiteNat z"
			(fresh '(!! eex C (Lsyl (syl6 (!! finIntro C) finBase) upLeft) (! pairExists z z C))))
		(theorem F inclAt ((C D set) (bound i set)) #"incl C D -> i es. C -> i es. D"
			'eal)
		(theorem F closedDown ((C D I set)) #"incl C D -> locallyInd D I -> locallyInd C I"
			(fresh
				'(exp @ iand (!! iald z @ exp @ Lmpd (sylc inclAt anll anr) (Lsyl localBase anlr))
					(!! iald a @ !! iald b @ exp @ exp @ Lmpd (sylc inclAt an3l anr)
						(Lmpd anlr (Lsyl localStep anllr))))))
		(theorem F finWiden ((bound C D n set)) #"incl C D -> finInside C n -> finInside D n"
			(fresh
				'(exp @ iand (sylc inclAt anl (Lsyl anl anr)) @ !! iald I @ exp @ Lmpd
					(sylc closedDown anll anr) (Lsyl finLeast anlr))))
		(theorem F hullExists ((C b set) (bound U set)) #"E. U (incl C U /\ b es. U)"
			(fresh
				'(eximi (iand (!! iald i @ syl5 orl @ bi2d insertAt) (mpbiri (orr eqid) insertAt))
					(! insertExists C b U))))
		(theorem F stepWiden ((bound C D a b set))
			#"(incl C D /\ b es. D) -> finInside C a -> zSucc a b -> finiteNat b"
			(fresh
				'(exp @ exp @ Lsyl (!! iex D) @ Lmpd anr @ Lmpd anllr (Lsyl finStep (sylc finWiden an3l anlr)))))
		(theorem F pub finiteStep ((bound a b set)) #"finiteNat a -> zSucc a b -> finiteNat b"
			(fresh '(!! eex C @ !! eex D stepWiden (!! hullExists D))))
		(theorem F boundedBase ((C U set) (P class) (bound z set))
			#"(meet C U P /\ zIndC P) -> z es. C -> zEmpty z -> z es. U"
			'(exp @ exp @ mpbird (Lsyl meetAt an3l) @ iand anlr (Lmpd anr (Lsyl indCBase anllr))))
		(theorem F boundedStep ((C U set) (P class) (bound a b set))
			#"(meet C U P /\ zIndC P) -> a es. U -> b es. C -> zSucc a b -> b es. U"
			'(exp @ exp @ exp @ mpbird (Lsyl meetAt an4l) @ iand anlr @ Lmpd anr @ Lmpd
				(anrd @ mpbid (Lsyl meetAt an4l) anllr) (Lsyl indCStep an3lr)))
		(theorem F boundedInd ((C U set) (P class)) #"(meet C U P /\ zIndC P) -> locallyInd C U"
			(fresh '(iand (!! iald z @ boundedBase) (!! iald a @ !! iald b @ boundedStep))))
		(theorem F localInduction ((bound C U n set) (P class))
			#"meet C U P -> zIndC P -> finInside C n -> n ec. P"
			'(exp @ exp @ anrd @ mpbid (Lsyl meetAt anll) (Lmpd (Lsyl boundedInd anl) (Lsyl finLeast anr))))
		(theorem F pub finiteInduction ((bound n set) (P class)) #"zIndC P -> finiteNat n -> n ec. P"
			(fresh '(Lcom12 @ !! eex C @ Lcom12 @ !! eex U localInduction (! separate C U i (welc i P)))))))
