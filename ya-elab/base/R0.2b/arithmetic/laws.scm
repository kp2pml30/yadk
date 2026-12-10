# Transpiled from R0.2b/arithmetic/laws.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2b arithmetic laws)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2b arithmetic arith) F) R0.2b/arithmetic/arith:))
	(export F)
	(begin
		(define F (unit "R0.2b/arithmetic/laws.mm1"))
		(import-unit F R0.2b/arithmetic/arith:F)
		(theorem F totalPlusEdge ((bound a set)) #"finiteNat a -> totalEdge (plusClass a)"
			(fresh '(!! iald x @ Lsyl (!! eximi y @ bi2i addendStep) plusTotal)))
		(theorem F uniquePlusEdge ((bound a set)) #"finiteNat a -> rightUnique (plusClass a)"
			(fresh
				'(!! iald x @ !! iald u @ !! iald v @ exp @ exp @ Lmpd (Lsyl (bi1i addendStep) anr)
					(Lmpd (Lsyl (bi1i addendStep) anlr) (Lsyl plusUnique anll)))))
		(theorem F foldAtEmpty ((bound e v set) (a n set))
			#"zEmpty e -> (zTimes a n v <-> foldVal e (plusClass a) n v)"
			(fresh
				'(ibid (Lcom12 @ !! eex d @ exp @ mpbid (Lsyl foldInit (sylc zEmptyUnique anll anr)) anlr)
					(exp @ !! iex e))))
		(theorem F pub timesTotal ((bound a b c set)) #"finiteNat a -> finiteNat b -> E. c zTimes a b c"
			(fresh
				'(!! eex e
					(exp @ exp @ Lmpd (sylc foldTotal (Lsyl totalPlusEdge anlr) anr)
						(Lsyl (!! eximd c @ bi2d foldAtEmpty) anll)) emptySet)))
		(theorem F fixedUnique ((bound e a n u v set))
			#"(zEmpty e /\ finiteNat a /\ finiteNat n) -> zTimes a n u -> zTimes a n v -> u =s v"
			'(exp @ exp @ Lmpd (mpbid (Lsyl foldAtEmpty an4l) anr)
				(Lmpd (mpbid (Lsyl foldAtEmpty an4l) anlr)
					(Lmpd anllr (Lsyl foldFunction (Lsyl uniquePlusEdge an3lr))))))
		(theorem F pub timesUnique ((bound a n u v set))
			#"finiteNat a -> finiteNat n -> zTimes a n u -> zTimes a n v -> u =s v"
			(fresh '(!! eex e (exp @ exp @ fixedUnique) emptySet)))
		(theorem F timesAtSucc ((bound e b d c r a set))
			#"zEmpty e -> zSucc b d -> (zTimes a d r <-> E. c (zTimes a b c /\ zPlus c a r))"
			(fresh
				'(exp @ bitrd (Lsyl foldAtEmpty anl) @ bitrd (Lsyl foldSuccEq anr) @ !! exeqd c @ aneqd
					(bicomd @ Lsyl foldAtEmpty anl) (La1i addendStep))))
		(theorem F pub timesSucc ((bound a b d r c set))
			#"zSucc b d -> (zTimes a d r <-> E. c (zTimes a b c /\ zPlus c a r))"
			(fresh '(!! eex e (!! timesAtSucc e b d c r a) emptySet)))))
