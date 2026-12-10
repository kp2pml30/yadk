# Transpiled from R2.5.1/quote/reach.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R2.5.1 quote reach)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R2.5.1 quote ast) F) R2.5.1/quote/ast:))
	(export F)
	(begin
		(define F (unit "R2.5.1/quote/reach.mm1"))
		(import-unit F R2.5.1/quote/ast:F)
		(def F local quote_shiftP ((z w set) (R class) (dummy m n v set)) class
			#"{n | A. v A. m (foldVal w R n v -> zSucc n m -> foldVal z R m v)}")
		(theorem F quote_shiftAt ((bound z w set) (R class) (n set) (bound v m set))
			#"n ec. quote_shiftP z w R <-> A. v A. m (foldVal w R n v -> zSucc n m -> foldVal z R m v)"
			(fresh '(!! foldBeta x @ !! aleqd v @ !! aleqd m @ imeqd foldL (imeq1d succEqL))))
		(theorem F quote_shiftGet ((bound z w set) (R class) (n set) (bound v m set))
			#"n ec. quote_shiftP z w R -> foldVal w R n v -> zSucc n m -> foldVal z R m v"
			'(Lsyl (!! eal m) @ Lsyl (!! eal v) @ bi1i quote_shiftAt))
		(theorem F quote_shiftBase ((bound z w set) (R class) (bound e set))
			#"iterEdge z w R -> zEmpty e -> e ec. quote_shiftP z w R"
			(fresh
				'(exp @ Lsyl (bi2i quote_shiftAt) @ !! iald v @ !! iald m @ exp @ exp @ mpbird
					(Lsyl foldSuccEq anr) @ Lsyl
					(!! put y @ exp @ iand (mpbird (Lsyl foldR anl) anrl) (mpbird (Lsyl edgeL anl) anrr)) @
					iand (Lsyl foldZero anllr) (mpbird (Lsyl edgeR @ mpbid (Lsyl foldZeroEq anllr) anlr) an3l))))
		(theorem F quote_shiftStep ((bound z w set) (R class) (bound a b set))
			#"a ec. quote_shiftP z w R -> zSucc a b -> b ec. quote_shiftP z w R"
			(fresh
				'(exp @ Lsyl (bi2i quote_shiftAt) @ !! iald v @ !! iald m @ exp @ exp @ !! opsUse u
					(mpbid (Lsyl foldSuccEq anllr) anlr) @ Lmpd anrr @ Lmpd (Lsyl anr anl) @ Lsyl foldSucc @
					Lmpd (Lsyl anllr anl) (sylc quote_shiftGet (Lsyl an3l anl) anrl))))
		(theorem F quote_shiftInd ((bound z w set) (R class)) #"iterEdge z w R -> zIndC (quote_shiftP z w R)"
			(fresh '(iand (!! iald e quote_shiftBase) (La1i @ !! ax_gen a @ !! ax_gen b quote_shiftStep))))
		# A first step in front of an `n`-step fold gives an `n + 1`-step fold
		(theorem F pub quote_foldCons ((bound z w set) (R class) (bound n m v set))
			#"iterEdge z w R -> finiteNat n -> foldVal w R n v -> zSucc n m -> foldVal z R m v"
			'(syl6 quote_shiftGet @ Lsyl finiteInduction quote_shiftInd))
		(def F local quote_predP ((dummy a n set)) class
			#"{n | finiteNat n /\ A. a (zSucc a n -> finiteNat a)}")
		(theorem F quote_predAt ((n set) (bound a set))
			#"n ec. quote_predP <-> finiteNat n /\ A. a (zSucc a n -> finiteNat a)"
			(fresh '(!! foldBeta x @ aneqd bFin (!! aleqd a @ imeq1d succEqR))))
		(theorem F quote_predBase ((bound e set)) #"zEmpty e -> e ec. quote_predP"
			(fresh
				'(Lsyl (bi2i quote_predAt) @ iand finiteZero @ !! iald a @ Lcom12 @ Lsyl absurd succNonzero)))
		(theorem F quote_predStep ((bound c b set)) #"c ec. quote_predP -> zSucc c b -> b ec. quote_predP"
			(fresh
				'(exp @ Lsyl (bi2i quote_predAt) @ iand
					(sylc finiteStep (Lsyl anl (Lsyl (bi1i quote_predAt) anl)) anr) @ !! iald a @ exp @ mpbird
					(Lsyl bFin @ sylc succInjective anr anlr) (Lsyl anl (Lsyl (bi1i quote_predAt) anll)))))
		(theorem F quote_predInd () #"zIndC quote_predP"
			(fresh '(iani (!! ax_gen e quote_predBase) (!! ax_gen c @ !! ax_gen b quote_predStep))))
		(theorem F pub quote_finPred ((bound n a set)) #"finiteNat n -> zSucc a n -> finiteNat a"
			'(Lsyl (!! eal a) @ Lsyl anr @ Lsyl (bi1i quote_predAt) @ finiteInduction quote_predInd))
		(theorem F quote_foldBaseEq ((a b set) (R class) (n v set))
			#"a =s b -> (foldVal a R n v <-> foldVal b R n v)"
			(fresh
				'(!! exeqd C @ aneq2d @ !! aleqd I @ imeq1d @ aneq1d @ !! aleqd e @ imeq2d @ imeqd cellR cellR)))
		(def F local quote_unconsP ((z set) (R class) (dummy m n v w set)) class
			#"{n | A. v A. m (foldVal z R m v -> zSucc n m -> E. w (iterEdge z w R /\ foldVal w R n v))}")
		(theorem F quote_unconsAt ((bound z set) (R class) (n set) (bound v m w set))
			#"n ec. quote_unconsP z R <-> A. v A. m (foldVal z R m v -> zSucc n m -> E. w (iterEdge z w R /\ foldVal w R n v))"
			(fresh
				'(!! foldBeta x @ !! aleqd v @ !! aleqd m @ imeq2d @ imeqd succEqL (!! exeqd w @ aneq2d foldL))))
		(theorem F quote_unconsGet ((bound z set) (R class) (n set) (bound v m w set))
			#"n ec. quote_unconsP z R -> foldVal z R m v -> zSucc n m -> E. w (iterEdge z w R /\ foldVal w R n v)"
			'(Lsyl (!! eal m) @ Lsyl (!! eal v) @ bi1i quote_unconsAt))
		(theorem F quote_unconsBase ((bound z set) (R class) (bound e set))
			#"zEmpty e -> e ec. quote_unconsP z R"
			(fresh
				'(Lsyl (bi2i quote_unconsAt) @ !! iald v @ !! iald m @ exp @ exp @ !! opsUse u
					(mpbid (Lsyl foldSuccEq anr) anlr) @ Lsyl
					(!! put w @ exp @ iand (mpbird (Lsyl edgeR anl) anrl)
						(mpbird (Lsyl quote_foldBaseEq anl) anrr)) @ iand
					(mpbid (Lsyl edgeL @ mpbid (Lsyl foldZeroEq (Lsyl anll anl)) anrl) anrr)
					(Lsyl foldZero (Lsyl anll anl)))))
		(theorem F quote_unconsStep ((bound z set) (R class) (bound c b set))
			#"c ec. quote_unconsP z R -> zSucc c b -> b ec. quote_unconsP z R"
			(fresh
				'(exp @ Lsyl (bi2i quote_unconsAt) @ !! iald v @ !! iald m @ exp @ exp @ !! opsUse u
					(mpbid (Lsyl foldSuccEq anr) anlr) @ Lmpd
					(Lmpd (Lsyl anllr anl) (sylc quote_unconsGet (Lsyl an3l anl) anrl)) @ !! eximd w @ exp @
					iand anrl (Lmpd (Lsyl anrr anl) @ Lmpd (Lsyl anllr @ Lsyl anl anl) @ Lsyl foldSucc anrr))))
		(theorem F quote_unconsInd ((bound z set) (R class)) #"zIndC (quote_unconsP z R)"
			(fresh '(iani (!! ax_gen e quote_unconsBase) (!! ax_gen c @ !! ax_gen b quote_unconsStep))))
		# The first step of an `n + 1`-step fold
		(theorem F pub quote_foldUncons ((bound z set) (R class) (bound n m v w set))
			#"finiteNat n -> zSucc n m -> foldVal z R m v -> E. w (iterEdge z w R /\ foldVal w R n v)"
			'(Lsyl (bi1i com12b) @ Lsyl quote_unconsGet @ finiteInduction quote_unconsInd))
		(theorem F pub quote_reachRefl ((bound z set) (R class)) #"quote_reach z R z"
			(fresh '(eximi (iand finiteZero foldZero) emptySet)))
		(theorem F pub quote_reachCons ((bound z w v set) (R class))
			#"iterEdge z w R -> quote_reach w R v -> quote_reach z R v"
			(fresh
				'(exp @ !! opsUse n anr @ !! opsUse m (La1i successorExists) @ Lsyl (!! iex m) @ iand
					(sylc finiteStep (Lsyl anrl anl) anr)
					(Lmpd anr @ Lmpd (Lsyl anrr anl) @ sylc quote_foldCons (Lsyl anll anl) (Lsyl anrl anl)))))
		(theorem F pub quote_reachCases ((bound z v set) (R class) (bound w set))
			#"quote_reach z R v -> v =s z \/ E. w (iterEdge z w R /\ quote_reach w R v)"
			(fresh
				'(!! eex n @ Lmpd (Lsyl (bi1i foldUnfold) anr) @ eord (La1i @ Lsyl orl anr) @ Lcom12 @ !! eex
					p @ !! eex q @ Lcom12 @ exp @ orrd @ Lmpd
					(Lmpd (Lsyl anr anl)
						(sylc quote_foldUncons (sylc quote_finPred (Lsyl anl anl) (Lsyl anlr anr))
							(Lsyl anlr anr))) @ !! eximd w @ exp @ iand anrl
					(Lsyl (!! iex p)
						(iand (Lsyl (sylc quote_finPred (Lsyl anl anl) (Lsyl anlr anr)) anl) anrr)))))))
