# Transpiled once from R1.1.1/powproof/proof.mm1 at a6fb92bbe262; this is the source
(define-library (logic word power-law)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (logic word power) F) logic/word/power:))
	(export F)
	(begin
		(define F (unit "logic/word/power-law"))
		(import-unit F logic/word/power:F)
		(theorem F pub word_scaleEdge ((B class) (x y set))
			#"iterEdge x y (word_scaleGraph B) <-> word_scale B x y"
			'(!! relationAt a b @ exp @ Teqeqd (Lsyl (bi2i mSetEq) anr)
				(sylc pMulEq (Lsyl (bi2i mSetEq) anl) (La1i mEqId))))
		(theorem F powSeedI ((B class) (bound u set) (i v set))
			#"u = ms mz -> foldVal u (word_scaleGraph B) i v -> word_power B i v"
			'(exp @ !! iex u))
		(theorem F powSeed ((B class) (bound u set) (i v set))
			#"u = ms mz -> (word_power B i v <-> foldVal u (word_scaleGraph B) i v)"
			'(ibid
				(Lcom12 @ !! eex t @ exp @ mpbid
					(Lsyl foldInit (Lsyl (bi1i mSetEq) (sylc Teqtr4 anll anr))) anlr) powSeedI))
		(theorem F powOneNat () #"pNat (ms mz)"
			'(pSuccNat pZeroNat))
		(theorem F pub word_powerZeroEq ((B class) (bound i v set))
			#"zEmpty i -> (word_power B i v <-> v = ms mz)"
			'(ibid
				(Lcom12 @ !! eex u @ exp @ mEqTrd (Lsyl (bi2i mSetEq) (mpbid (Lsyl foldZeroEq anr) anlr))
					anll) word_powerZero))
		(theorem F powScaleUnique ((B class)) #"rightUnique (word_scaleGraph B)"
			'(!! ax_gen x @ !! ax_gen u @ !! ax_gen v @ exp @ Lsyl (bi1i mSetEq) @ sylc Teqtr4
				(Lsyl (bi1i word_scaleEdge) anl) (Lsyl (bi1i word_scaleEdge) anr)))
		(theorem F pub word_powerUnique ((B class) (bound i v w set))
			#"finiteNat i -> word_power B i v -> word_power B i w -> v =s w"
			'(exp @ exp @ !! opsUseNat u (La1i powOneNat) @ Lmpd (mpbid (Lsyl (!! powSeed u) anrr) anlr) @
				Lmpd (mpbid (Lsyl (!! powSeed u) anrr) anllr) (Lsyl (foldFunction powScaleUnique) an3l)))
		(theorem F powAtSucc ((B class) (bound u i j w v set))
			#"(u = ms mz /\ zSucc i j) -> (word_power B j w <-> E. v (word_power B i v /\ word_scale B v w))"
			'(bitrd (Lsyl (!! powSeed u) anl) @ bitrd (Lsyl (!! foldSuccEq i j w v) anr) @ !! exeqd v @
				aneqd (bicomd (Lsyl (!! powSeed u) anl)) (La1i word_scaleEdge)))
		(theorem F pub word_powerSuccEq ((B class) (bound i j w v set))
			#"zSucc i j -> (word_power B j w <-> E. v (word_power B i v /\ word_scale B v w))"
			'(!! opsUseNat u (La1i powOneNat) @ Lsyl (!! powAtSucc u i j w v) (iand anrr anl)))
		(theorem F pub word_powerSucc ((B class) (bound i j v w set))
			#"word_power B i v -> zSucc i j -> w = pMul v B -> word_power B j w"
			'(exp @ exp @ mpbird (Lsyl (!! word_powerSuccEq i j w v) anlr) (Lsyl (!! iex v) (iand anll anr))))
		(def F local powReach ((R class) (z i set) (dummy v set)) wff
			#"E. v (finiteNat v /\ foldVal z R i v)")
		(def F local powDom ((R class) (z set) (dummy i set)) class #"{i | powReach R z i}")
		(theorem F powDomAt ((R class) (z i set)) #"i ec. powDom R z <-> powReach R z i"
			'(!! foldBeta n @ !! exeqd v @ aneq2d foldL))
		(theorem F powReachBase ((R class) (bound z e set)) #"finiteNat z -> zEmpty e -> powReach R z e"
			'(exp @ Lsyl (!! put v @ bi2d (aneqd opsFiniteEq foldR)) @ iand anl (Lsyl foldZero anr)))
		(theorem F powReachStep
			((R class) (bound z n m v w set) (G (wff z))
				(k #"G -> finiteNat v -> E. w (finiteNat w /\ iterEdge v w R)"))
			#"G -> powReach R z n -> zSucc n m -> powReach R z m"
			'(Lcom12 @ !! eex v @ exp @ exp @ !! opsUse w (sylc k anlr an3l) @ Lsyl (!! iex w) @ iand anrl
				(Lmpd anrr (Lmpd anlr (Lsyl foldSucc (anw3l anr))))))
		(theorem F pub foldFiniteTotal
			((R class) (bound z i v w r set) (G (wff z)) (h #"G -> finiteNat z")
				(k #"G -> finiteNat v -> E. w (finiteNat w /\ iterEdge v w R)"))
			#"G -> finiteNat i -> E. r (finiteNat r /\ foldVal z R i r)"
			'(syl6 (bi1i powDomAt) @ Lsyl finiteInduction @ iand
				(!! iald e @ exp @ Lsyl (bi2i powDomAt) @ sylc powReachBase (anwl h) anr)
				(!! iald n @ !! iald m @ exp @ exp @ Lsyl (bi2i powDomAt) @ Lmpd anr @ Lmpd
					(Lsyl (bi1i powDomAt) anlr) (Lsyl (!! powReachStep z n m v w k) anll))))
		(theorem F powScaleNext ((B class) (bound v w set))
			#"pNat B -> finiteNat v -> E. w (finiteNat w /\ iterEdge v w (word_scaleGraph B))"
			'(exp @ Lsyl (!! eximi w @ iand anl (Lsyl (bi2i word_scaleEdge) anr)) @ sylc pMulNat
				(Lsyl bNatCv anr) anl))
		(theorem F pub word_powerFiniteTotal ((B class) (bound i v set))
			#"pNat B -> finiteNat i -> E. v (finiteNat v /\ word_power B i v)"
			'(exp @ !! opsUseNat z (La1i powOneNat) @ Lmpd
				(sylc (!! foldFiniteTotal z i a b v anr (Lsyl powScaleNext anl)) (iand anll anrl) anlr)
				(!! eximd v @ anim2d @ bi2d (Lsyl (!! powSeed z) anrr))))
		(theorem F pub word_powerTotal ((B class) (bound i v set))
			#"pNat B -> finiteNat i -> E. v word_power B i v"
			'(syl6 (!! eximi v anr) (!! word_powerFiniteTotal i v)))
		(theorem F powScaleFin ((B class) (bound v w set))
			#"pNat B -> finiteNat v -> iterEdge v w (word_scaleGraph B) -> finiteNat w"
			'(exp @ exp @ !! opsUseNat t (sylc pMulNat (Lsyl bNatCv anlr) anll) @ mpbid
				(Lsyl opsFiniteEq
					(Lsyl (bi1i mSetEq) (sylc Teqtr4 anrr (Lsyl (bi1i word_scaleEdge) anlr)))) anrl))
		(theorem F pub word_powerFinite ((B class) (bound i v set))
			#"pNat B -> word_power B i v -> finiteNat v"
			'(exp @ !! opsUseNat z (La1i powOneNat) @ Lmpd (mpbid (Lsyl (!! powSeed z) anrr) anlr)
				(finRangeInd @ !! finStable a b anrl (Lsyl powScaleFin anll))))

		# `word_pow B N` is `B` to the power of the number `N`
		(def F word_pow ((B N class) (dummy r n set)) class #"pThe (pAb r (E. n (n = N /\ word_power B n r)))")
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (seq-of p) (list 'Lsyl '(bi1i mSetEq) p))
		# `M` in the step of an induction on `N`, with `pNat B` and `pNat M` first
		(define nm3 '(Lsyl anr (Lsyl anl anl)))
		(theorem F powValue ((B class) (i v w set)) #"v =s w -> (word_power B i v <-> word_power B i w)"
			'(!! exeqd u @ aneq2d foldR))
		(theorem F powIndex ((B class) (i j v set)) #"i =s j -> (word_power B i v <-> word_power B j v)"
			'(!! exeqd u @ aneq2d foldL))
		(theorem F powIn ((B N class) (y set) (bound r n set))
			#"pEl y (pAb r (E. n (n = N /\ word_power B n r))) <-> finiteNat y /\ E. n (n = N /\ word_power B n y)"
			'(bitr bElCv (!! mBeta r @ aneqd bFin (!! exeqd n @ aneq2d powValue))))
		(theorem F powFin ((m set)) #"pNat m -> finiteNat m"
			'(!! eex x @ mpbid (Lsyl bFin (Lsyl (bi1i mSetEq) anr)) anl))
		(theorem F powThe ((C D class)) #"C = D -> pThe C = pThe D"
			'(!! mAbsCond aux1 @ !! exeqd y @ aneq1d @ aneq2d @ !! aleqd x @ imeq2d @ bieq1d @ !! exeqd z @ aneq2d
				bCEval))
		(theorem F pub word_powIdx ((B N K class)) #"N = K -> word_pow B N = word_pow B K"
			'(Lsyl powThe @ !! mAbsCond r @ aneq2d @ !! exeqd n @ aneq1d Teqeq2))
		(theorem F pub word_powNat ((B N class)) #"pNat (word_pow B N)" (with-dummies (r n) 'pTheNat))
		(theorem F pub word_powAt ((B N class) (bound k m set))
			#"pNat B -> pNat N -> m = N -> word_power B m k -> word_pow B N = k"
			(with-dummies (r) `(exp @ exp @ exp @ sylc (!! pTheid x) (Lsyl indNatCv (sylc word_powerFinite ,(up 3) anr)) @ !! iald y @ exp @
				bitrd
				(bitrd (La1i powIn)
					(ibid
						(syl5 anr @ Lcom12 @ !! eex n @ Lcom12 @ exp @ Lsyl (bi2i mSetEq) @ Lmpd ,(at 5 3) @ Lmpd
							(mpbid (Lsyl powIndex ,(seq-of `(mEqTrd (Lsyl anl anr) (opsSym ,(at 5 2))))) (Lsyl anr anr)) @
							Lsyl word_powerUnique (Lsyl powFin (mpbird (Lsyl bNatCong ,(at 5 2)) ,(at 5 1))))
						(exp @ iand ,(at 5 4) @ Lsyl (!! put n @ bi2d @ aneqd (Lsyl Teqeq1 (bi2i mSetEq)) powIndex) @
							iand ,(at 5 2) (mpbid (Lsyl powValue ,(seq-of `(opsSym ,(at 5 5)))) ,(at 5 3)))))
				(bicomd (Lsyl bSingleAt anr)))))
		(theorem F pub word_powZero ((B class)) #"pNat B -> word_pow B mz = ms mz"
			'(!! opsUse e (La1i emptySet) @ !! opsUseNat o (La1i powOneNat) @ mEqTrd
				(Lmpd (sylc word_powerZero (Lsyl anr anl) (Lsyl anr anr)) @ Lmpd (Lsyl mZeroBridge (Lsyl anr anl)) @ Lmpd
					(La1i pZeroNat) (Lsyl word_powAt (Lsyl anl anl)))
				(Lsyl anr anr)))
		(theorem F pub word_powSucc ((B N class)) #"pNat B -> pNat N -> word_pow B (ms N) = pMul (word_pow B N) B"
			`(exp @ !! opsUseNat m anr @ !! opsUse k (sylc word_powerFiniteTotal ,(up 2) (Lsyl anl anr)) @
				!! opsUse j (La1i (! successorExists m j)) @
				!! opsUseNat w (sylc pMulNat (Lsyl indNatCv (Lsyl anl ,(at 4 3))) ,(up 4)) @ mEqTrd
				(Lmpd (Lmpd (Lsyl anr anr) (sylc word_powerSucc (Lsyl anr ,(at 5 3)) ,(at 5 4))) @ Lmpd
					(mEqTrd (Lsyl mSuccBridge ,(at 5 4)) (Lsyl Tsuceq (Lsyl anr ,(at 5 2)))) @ Lmpd
					(Lsyl pSuccNat ,(at 5 1)) (Lsyl word_powAt ,(up 5)))
				(mEqTrd (Lsyl anr anr) @ Lsyl Tmuleq1 @ opsSym @ Lmpd (Lsyl anr ,(at 5 3)) @ Lmpd (Lsyl anr ,(at 5 2)) @
					Lmpd ,(at 5 1) (Lsyl word_powAt ,(up 5)))))
		(theorem F powAddC ((B M X Y class))
			#"X = Y -> (word_pow B (pAdd M X) = pMul (word_pow B M) (word_pow B X) <-> word_pow B (pAdd M Y) = pMul (word_pow B M) (word_pow B Y))"
			'(Teqeqd (Lsyl word_powIdx Taddeq2) (Tmuleq2d word_powIdx)))
		(theorem F pub word_powAdd ((B M N class))
			#"pNat B -> pNat M -> pNat N -> word_pow B (pAdd M N) = pMul (word_pow B M) (word_pow B N)"
			`(exp @ !! interpIndD x y powAddC powAddC powAddC powAddC
				(mEqTrd (Lsyl word_powIdx (Dadd02 anr)) @ opsSym @ mEqTrd (Tmuleq2d (Lsyl word_powZero anl))
					(Dmul12 (La1i word_powNat)))
				(exp @ mEqTrd (Lsyl word_powIdx (DaddS2 ,nm3 anlr)) @ mEqTrd
					(sylc word_powSucc an3l (sylc pAddNat ,nm3 anlr)) @ mEqTrd (Lsyl Tmuleq1 anr) @ mEqTrd
					(Dmulass (La1i word_powNat) (La1i word_powNat) an3l)
					(Tmuleq2d @ opsSym @ sylc word_powSucc an3l anlr))))
		(theorem F powMulC ((B M X Y class))
			#"X = Y -> (word_pow B (pMul M X) = word_pow (word_pow B M) X <-> word_pow B (pMul M Y) = word_pow (word_pow B M) Y)"
			'(Teqeqd (Lsyl word_powIdx Tmuleq2) word_powIdx))
		(theorem F pub word_powMul ((B M N class))
			#"pNat B -> pNat M -> pNat N -> word_pow B (pMul M N) = word_pow (word_pow B M) N"
			`(exp @ !! interpIndD x y powMulC powMulC powMulC powMulC
				(mEqTrd (Lsyl word_powIdx (Dmul02 anr)) @ mEqTrd (Lsyl word_powZero anl) @ opsSym
					(La1i (ax_mp word_powNat word_powZero)))
				(exp @ mEqTrd (Lsyl word_powIdx (DmulS2 ,nm3 anlr)) @ mEqTrd
					(Lmpd ,nm3 (Lmpd (sylc pMulNat ,nm3 anlr) (Lsyl word_powAdd an3l))) @ mEqTrd (Lsyl Tmuleq1 anr) @ opsSym
					(Lmpd anlr (La1i (ax_mp word_powNat word_powSucc))))))
		(theorem F powBaseC ((B C X Y class)) #"X = Y -> (word_pow B X = word_pow C X <-> word_pow B Y = word_pow C Y)"
			'(Teqeqd word_powIdx word_powIdx))
		(theorem F pub word_powBase ((B C N class)) #"pNat B -> B = C -> pNat N -> word_pow B N = word_pow C N"
			(let ((nc (λ (eq nb) `(mpbid (Lsyl bNatCong ,eq) ,nb))))
				`(exp @ !! interpIndD x y powBaseC powBaseC powBaseC powBaseC
					(mEqTrd (Lsyl word_powZero anl) (opsSym (Lsyl word_powZero ,(nc 'anr 'anl))))
					(exp @ mEqTrd (sylc word_powSucc an3l anlr) @ mEqTrd (sylc pMulEq anr ,nm3) @ opsSym
						(sylc word_powSucc ,(nc nm3 'an3l) anlr)))))))
