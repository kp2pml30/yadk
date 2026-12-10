# Transpiled from R0.2b/arithmetic/arith.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2b arithmetic arith)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2b library function) F) R0.2b/library/function:))
	(export F)
	(begin
		(define F (unit "R0.2b/arithmetic/arith.mm1"))
		(import-unit F R0.2b/library/function:F)
		(def F stepCode ((p set) (dummy a b set)) wff #"E. a E. b (zOp a b p /\ zSucc a b)")
		(def F stepClass ((dummy p set)) class #"{p | stepCode p}")
		(theorem F upOut ((x y a b set)) #"x =s y -> (upair a b x <-> upair a b y)"
			(fresh '(!! aleqd i @ bieq1d @ ibid ax_9 memberFrom)))
		(theorem F opOut ((x y a b set)) #"x =s y -> (zOp a b x <-> zOp a b y)"
			(fresh '(!! exeqd s @ !! exeqd t @ aneq2d upOut)))
		(theorem F stepBeta ((p set)) #"p ec. stepClass <-> stepCode p"
			(fresh '(!! foldBeta x @ !! exeqd a @ !! exeqd b @ aneq1d opOut)))
		(theorem F suL ((x y b set)) #"x =s y -> (zSucc x b <-> zSucc y b)"
			(fresh '(!! aleqd i @ bieq2d @ bitrd (oreq1d (ibid ax_9 memberFrom)) (oreq2d eqeq2))))
		(theorem F suR ((x y a set)) #"x =s y -> (zSucc a x <-> zSucc a y)"
			(fresh '(!! aleqd i @ bieq1d @ ibid ax_9 memberFrom)))
		(theorem F deStep
			((G wff) (a b c d p set) (h #"G -> zOp a b p") (j #"G -> zOp c d p") (s #"G -> zSucc c d"))
			#"G -> zSucc a b"
			'(mpbird (bitrd (Lsyl suL (anld @ sylc opInject h j)) (Lsyl suR (anrd @ sylc opInject h j))) s))
		(theorem F stepRead ((a b p set)) #"zOp a b p -> stepCode p -> zSucc a b"
			'(Lcom12 @ !! eex c @ !! eex d @ exp @ deStep anr anll anlr))
		(theorem F stepWrite ((bound a b set) (p set)) #"zOp a b p -> zSucc a b -> stepCode p"
			'(exp @ Lsyl (!! iex a) (!! iex b)))
		(theorem F makeStep ((bound a b p set)) #"zSucc a b -> zOp a b p -> iterEdge a b stepClass"
			'(exp @ Lsyl (!! iex p) @ iand anr (Lsyl (bi2i stepBeta) (sylc stepWrite anr anl))))
		(theorem F pub ordinalStep ((bound a b set)) #"iterEdge a b stepClass <-> zSucc a b"
			(fresh
				'(ibii (!! eex p @ sylc stepRead anl (Lsyl (bi1i stepBeta) anr))
					(!! eex p (Lcom12 @ !! makeStep a b p) (!! orderedPairExists p)))))
		(def F zPlus ((a b c set)) wff #"foldVal a stepClass b c")
		(theorem F pub plusZero ((a set) (bound e c set)) #"zEmpty e -> (zPlus a e c <-> c =s a)"
			'foldZeroEq)
		(theorem F pub plusSucc ((a set) (bound b d r c set))
			#"zSucc b d -> (zPlus a d r <-> E. c (zPlus a b c /\ zSucc c r))"
			(fresh '(syl6bb (!! exeqi c @ aneq2i ordinalStep) foldSuccEq)))
		(theorem F stepTotal () #"totalEdge stepClass"
			(fresh '(!! ax_gen a @ !! eximi b (bi2i ordinalStep) successorExists)))
		(theorem F stepUnique () #"rightUnique stepClass"
			(fresh
				'(!! ax_gen x @ !! ax_gen u @ !! ax_gen v @ exp @ sylc zSuccUnique
					(Lsyl (bi1i ordinalStep) anl) (Lsyl (bi1i ordinalStep) anr))))
		(theorem F pub plusTotal ((a set) (bound b c set)) #"finiteNat b -> E. c zPlus a b c"
			'(foldTotal stepTotal))
		(theorem F pub plusUnique ((a set) (bound b c d set))
			#"finiteNat b -> zPlus a b c -> zPlus a b d -> c =s d"
			'(foldFunction stepUnique))
		(def F plusCode ((a p set) (dummy b r set)) wff #"E. b E. r (zOp b r p /\ zPlus b a r)")
		(def F plusClass ((a set) (dummy p set)) class #"{p | plusCode a p}")
		(theorem F plusBeta ((a p set)) #"p ec. plusClass a <-> plusCode a p"
			(fresh '(!! foldBeta x @ !! exeqd b @ !! exeqd r @ aneq1d opOut)))
		(theorem F foldInit ((a b set) (R class) (n v set)) #"a =s b -> (foldVal a R n v <-> foldVal b R n v)"
			(fresh
				'(!! exeqd C @ aneq2d @ !! aleqd I @ imeq1d @ aneq1d @ !! aleqd e @ imeq2d @ imeqd cellR cellR)))
		(theorem F dePlus
			((G wff) (a x y b r p set) (h #"G -> zOp x y p") (j #"G -> zOp b r p") (s #"G -> zPlus b a r"))
			#"G -> zPlus x a y"
			'(mpbird
				(bitrd (Lsyl foldInit (anld @ sylc opInject h j)) (Lsyl foldR (anrd @ sylc opInject h j))) s))
		(theorem F plusRead ((a x y p set)) #"zOp x y p -> plusCode a p -> zPlus x a y"
			'(Lcom12 @ !! eex b @ !! eex r @ exp @ dePlus anr anll anlr))
		(theorem F plusWrite ((bound x y set) (a p set)) #"zOp x y p -> zPlus x a y -> plusCode a p"
			'(exp @ Lsyl (!! iex x) (!! iex y)))
		(theorem F makePlus ((bound x y p set) (a set))
			#"zPlus x a y -> zOp x y p -> iterEdge x y (plusClass a)"
			'(exp @ Lsyl (!! iex p) @ iand anr (Lsyl (bi2i plusBeta) (sylc plusWrite anr anl))))
		(theorem F pub addendStep ((bound x y set) (a set)) #"iterEdge x y (plusClass a) <-> zPlus x a y"
			(fresh
				'(ibii (!! eex p @ sylc plusRead anl (Lsyl (bi1i plusBeta) anr))
					(!! eex p (Lcom12 @ !! makePlus x y p) (!! orderedPairExists p)))))
		(def F zTimes ((a b c set) (dummy e set)) wff #"E. e (zEmpty e /\ foldVal e (plusClass a) b c)")
		(theorem F emptyArg ((x y set)) #"x =s y -> (zEmpty x <-> zEmpty y)"
			(fresh '(!! aleqd i @ noteqd @ ibid ax_9 memberFrom)))
		(theorem F timesZeroL ((a d set) (bound c e set))
			#"(zEmpty d /\ foldVal d (plusClass a) e c) -> zEmpty e -> zEmpty c"
			'(exp @ mpbird (Lsyl emptyArg (mpbid (Lsyl foldZeroEq anr) anlr)) anll))
		(theorem F pub timesZero ((a set) (bound e c set)) #"zEmpty e -> (zTimes a e c <-> zEmpty c)"
			(fresh
				'(ibid (Lcom12 @ !! eex d timesZeroL)
					(exp @ mpi (!! emptySet d) @ !! eximd d @ exp @ iand anr
						(mpbird (Lsyl foldZeroEq anll) (sylc zEmptyUnique anlr anr))))))))
