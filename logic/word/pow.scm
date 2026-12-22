# `word_pow B N` is `B` to the power of the number `N`: `word_power` as a function of classes, and its laws
(define-library (logic word pow)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (logic word power-law) F) logic/word/power-law:))
	(export F)
	(begin
		(define F (unit "logic/word/pow"))
		(import-unit F logic/word/power-law:F)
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
