# Transpiled from R1.1.1/powproof/proof.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R1.1.1 powproof proof)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R1.1.1 power) F) R1.1.1/power:))
	(export F)
	(begin
		(define F (unit "R1.1.1/powproof/proof.mm1"))
		(import-unit F R1.1.1/power:F)
		(theorem F pub word_scaleEdge ((B class) (x y set))
			#"iterEdge x y (word_scaleGraph B) <-> word_scale B x y"
			(fresh
				'(!! relationAt a b @ exp @ Teqeqd (Lsyl (bi2i mSetEq) anr)
					(sylc pMulEq (Lsyl (bi2i mSetEq) anl) (La1i mEqId)))))
		(theorem F powSeedI ((B class) (bound u set) (i v set))
			#"u = ms mz -> foldVal u (word_scaleGraph B) i v -> word_power B i v"
			'(exp @ !! iex u))
		(theorem F powSeed ((B class) (bound u set) (i v set))
			#"u = ms mz -> (word_power B i v <-> foldVal u (word_scaleGraph B) i v)"
			(fresh
				'(ibid
					(Lcom12 @ !! eex t @ exp @ mpbid
						(Lsyl foldInit (Lsyl (bi1i mSetEq) (sylc Teqtr4 anll anr))) anlr) powSeedI)))
		(theorem F powOneNat () #"pNat (ms mz)"
			'(pSuccNat pZeroNat))
		(theorem F pub word_powerZeroEq ((B class) (bound i v set))
			#"zEmpty i -> (word_power B i v <-> v = ms mz)"
			(fresh
				'(ibid
					(Lcom12 @ !! eex u @ exp @ mEqTrd (Lsyl (bi2i mSetEq) (mpbid (Lsyl foldZeroEq anr) anlr))
						anll) word_powerZero)))
		(theorem F powScaleUnique ((B class)) #"rightUnique (word_scaleGraph B)"
			(fresh
				'(!! ax_gen x @ !! ax_gen u @ !! ax_gen v @ exp @ Lsyl (bi1i mSetEq) @ sylc Teqtr4
					(Lsyl (bi1i word_scaleEdge) anl) (Lsyl (bi1i word_scaleEdge) anr))))
		(theorem F pub word_powerUnique ((B class) (bound i v w set))
			#"finiteNat i -> word_power B i v -> word_power B i w -> v =s w"
			(fresh
				'(exp @ exp @ !! opsUseNat u (La1i powOneNat) @ Lmpd (mpbid (Lsyl (!! powSeed u) anrr) anlr) @
					Lmpd (mpbid (Lsyl (!! powSeed u) anrr) anllr) (Lsyl (foldFunction powScaleUnique) an3l))))
		(theorem F powAtSucc ((B class) (bound u i j w v set))
			#"(u = ms mz /\ zSucc i j) -> (word_power B j w <-> E. v (word_power B i v /\ word_scale B v w))"
			(fresh
				'(bitrd (Lsyl (!! powSeed u) anl) @ bitrd (Lsyl (!! foldSuccEq i j w v) anr) @ !! exeqd v @
					aneqd (bicomd (Lsyl (!! powSeed u) anl)) (La1i word_scaleEdge))))
		(theorem F pub word_powerSuccEq ((B class) (bound i j w v set))
			#"zSucc i j -> (word_power B j w <-> E. v (word_power B i v /\ word_scale B v w))"
			(fresh '(!! opsUseNat u (La1i powOneNat) @ Lsyl (!! powAtSucc u i j w v) (iand anrr anl))))
		(theorem F pub word_powerSucc ((B class) (bound i j v w set))
			#"word_power B i v -> zSucc i j -> w = pMul v B -> word_power B j w"
			'(exp @ exp @ mpbird (Lsyl (!! word_powerSuccEq i j w v) anlr) (Lsyl (!! iex v) (iand anll anr))))
		(def F local powReach ((R class) (z i set) (dummy v set)) wff
			#"E. v (finiteNat v /\ foldVal z R i v)")
		(def F local powDom ((R class) (z set) (dummy i set)) class #"{i | powReach R z i}")
		(theorem F powDomAt ((R class) (z i set)) #"i ec. powDom R z <-> powReach R z i"
			(fresh '(!! foldBeta n @ !! exeqd v @ aneq2d foldL)))
		(theorem F powReachBase ((R class) (bound z e set)) #"finiteNat z -> zEmpty e -> powReach R z e"
			(fresh '(exp @ Lsyl (!! put v @ bi2d (aneqd opsFiniteEq foldR)) @ iand anl (Lsyl foldZero anr))))
		(theorem F powReachStep
			((R class) (bound z n m v w set) (G (wff z))
				(k #"G -> finiteNat v -> E. w (finiteNat w /\ iterEdge v w R)"))
			#"G -> powReach R z n -> zSucc n m -> powReach R z m"
			(fresh
				'(Lcom12 @ !! eex v @ exp @ exp @ !! opsUse w (sylc k anlr an3l) @ Lsyl (!! iex w) @ iand anrl
					(Lmpd anrr (Lmpd anlr (Lsyl foldSucc (anw3l anr)))))))
		(theorem F pub foldFiniteTotal
			((R class) (bound z i v w r set) (G (wff z)) (h #"G -> finiteNat z")
				(k #"G -> finiteNat v -> E. w (finiteNat w /\ iterEdge v w R)"))
			#"G -> finiteNat i -> E. r (finiteNat r /\ foldVal z R i r)"
			(fresh
				'(syl6 (bi1i powDomAt) @ Lsyl finiteInduction @ iand
					(!! iald e @ exp @ Lsyl (bi2i powDomAt) @ sylc powReachBase (anwl h) anr)
					(!! iald n @ !! iald m @ exp @ exp @ Lsyl (bi2i powDomAt) @ Lmpd anr @ Lmpd
						(Lsyl (bi1i powDomAt) anlr) (Lsyl (!! powReachStep z n m v w k) anll)))))
		(theorem F powScaleNext ((B class) (bound v w set))
			#"pNat B -> finiteNat v -> E. w (finiteNat w /\ iterEdge v w (word_scaleGraph B))"
			'(exp @ Lsyl (!! eximi w @ iand anl (Lsyl (bi2i word_scaleEdge) anr)) @ sylc pMulNat
				(Lsyl bNatCv anr) anl))
		(theorem F pub word_powerFiniteTotal ((B class) (bound i v set))
			#"pNat B -> finiteNat i -> E. v (finiteNat v /\ word_power B i v)"
			(fresh
				'(exp @ !! opsUseNat z (La1i powOneNat) @ Lmpd
					(sylc (!! foldFiniteTotal z i a b v anr (Lsyl powScaleNext anl)) (iand anll anrl) anlr)
					(!! eximd v @ anim2d @ bi2d (Lsyl (!! powSeed z) anrr)))))
		(theorem F pub word_powerTotal ((B class) (bound i v set))
			#"pNat B -> finiteNat i -> E. v word_power B i v"
			'(syl6 (!! eximi v anr) (!! word_powerFiniteTotal i v)))
		(theorem F powScaleFin ((B class) (bound v w set))
			#"pNat B -> finiteNat v -> iterEdge v w (word_scaleGraph B) -> finiteNat w"
			(fresh
				'(exp @ exp @ !! opsUseNat t (sylc pMulNat (Lsyl bNatCv anlr) anll) @ mpbid
					(Lsyl opsFiniteEq
						(Lsyl (bi1i mSetEq) (sylc Teqtr4 anrr (Lsyl (bi1i word_scaleEdge) anlr)))) anrl)))
		(theorem F pub word_powerFinite ((B class) (bound i v set))
			#"pNat B -> word_power B i v -> finiteNat v"
			(fresh
				'(exp @ !! opsUseNat z (La1i powOneNat) @ Lmpd (mpbid (Lsyl (!! powSeed z) anrr) anlr)
					(finRangeInd @ !! finStable a b anrl (Lsyl powScaleFin anll)))))))
