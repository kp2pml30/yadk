# The masks of 32 bits, by which the runtime cuts and turns digits
(define-library (frontend lisp lower proof masks)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-add)
		(frontend sx baseline proof tac)
		(only (frontend lisp lower proof rows) lit)
		(only (frontend lisp lower proof answers) pow)
		(prefix (only (frontend lisp lower proof digitsum) F) frontend/lisp/lower/proof/digitsum:)
		(prefix (only (frontend lisp lower proof cuts) F) frontend/lisp/lower/proof/cuts:)
		(prefix (only (frontend lisp lower proof bitdigits) F) frontend/lisp/lower/proof/bitdigits:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/masks"))
		(import-unit F frontend/lisp/lower/proof/digitsum:F)
		(import-unit F frontend/lisp/lower/proof/cuts:F)
		(import-unit F frontend/lisp/lower/proof/bitdigits:F)
		(define mask (lit 4294967295))
		(define d32 (lit 32))
		(define (nat n) `(La1i ,(bkM-nat n)))
		(define nat-mask (nat 4294967295))
		(def F lz_lowMask () class mask)
		(def F lz_ones ((T Q class)) wff #"T = mz /\ Q = mz \/ T = u1 /\ Q = lz_lowMask")

		# -- The bits of the mask

		(theorem F lzPow32 () (str "pow2 " d32 " = lz_base") (named (pow 32)))
		(theorem F lzMaskSum () #"pAdd (ms mz) lz_lowMask = lz_base" (named `(Teqtr (ax_mp (Teqcom Tb10) Taddeq1) ,(bkM-add 1 4294967295))))
		(theorem F lzMaskBit ((I class)) (str #"pNat I /\ paLT I " d32 " -> yb_bit lz_lowMask I")
			`(mpbird (Lsyl con2b (Lsyl lboFlip (iand (iand (iand ,(nat 0) ,nat-mask) anl) (iand anr (La1i (Teqtr lzMaskSum (Teqcom lzPow32)))))))
				(Lsyl lbiNoBit anl)))
		(theorem F lzDigitHigh ((X I class)) (str #"((pNat X /\ paLT X lz_base) /\ pNat I) /\ ~ paLT I " d32 " -> ~ yb_bit X I")
			`(Lsyl lboHigh (iand (iand (iand ,(pth 'anl 'anl 'anl) ,(nat 32)) ,(snd 'anl)) (iand (mpbird (La1i (ax_mp lzPow32 ordLtCongR)) ,(pth 'anl 'anl 'anr)) anr))))
		(theorem F lzMaskHigh ((I class)) (str #"pNat I /\ ~ paLT I " d32 " -> ~ yb_bit lz_lowMask I")
			`(Lsyl lzDigitHigh (iand (iand (iand ,nat-mask (La1i ,(bkM-lt 4294967295 (expt 2 32)))) anl) anr)))

		# -- A bit Z by B and the bit M of the mask

		(theorem F lzAndOne ((z b m wff)) #"(z <-> b) /\ m -> (z <-> b /\ m)" '(bitrd anl (ibid (exp (iand anr anlr)) (exp (Lsyl anl anr)))))
		(theorem F lzAndNone ((z b m wff)) #"~ z /\ ~ m -> (z <-> b /\ m)" '(binthd anl (mtd anr (exp (Lsyl anr anr)))))
		(theorem F lzXorNone ((z b m wff)) #"(z <-> b) /\ ~ m -> (z <-> ~ (b <-> m))"
			`(bitrd anl (ibid (exp (mtd anlr (exp (mpbid anr anlr)))) (exp (casesda anr (sylc absurd anlr (binthd anr ,(snd (up 2)))))))))
		(theorem F lzXorOne ((z b m wff)) #"(b <-> ~ z) /\ m -> (z <-> ~ (b <-> m))"
			`(ibid
				(exp (mtd (mpbird (noteqd ,(fst 'anl)) (Lsyl notnot1 anr)) (exp (mpbird anr ,(snd (up 2))))))
				(exp (casesda anr (sylc absurd anlr (bithd (mpbird ,(fst (up 2)) anr) ,(snd (up 2))))))))

		# -- Digits

		(theorem F lzCutTurn ((X B Q R class)) #"(pNat B /\ (pNat Q /\ pNat R)) /\ X = pAdd (pMul B Q) R -> X = pAdd R (pMul Q B)"
			(let ((b (fst 'anl)) (q (pth 'anl 'anr 'anl)) (r (pth 'anl 'anr 'anr)))
				`(mEqTrd anr (mEqTrd (Daddcom (sylc pMulNat ,b ,q) ,r) (Lsyl Taddeq2 (Dmulcom ,b ,q))))))
		(theorem F lzBitSame ((X Y I class)) "X = Y -> (yb_bit X I <-> yb_bit Y I)" (proof (by congr)))
		(define i-nat `(Lsyl indNatCv ,(pth (up 1) 'anr 'anl)))
		(theorem F lzMaskAnd ((X Q R class) (bound i set)) #"(pNat Q /\ pNat R) /\ lz_cut X lz_base Q R -> abp_isAnd u40 X lz_lowMask R"
			(let ((q (pth (up 2) 'anl 'anl)) (r (pth (up 2) 'anl 'anr)) (is (pth (up 2) 'anr 'anl)) (less (pth (up 2) 'anr 'anr)))
				`(!! ialda i (casesda
					(Lsyl lzAndOne (iand
						(bicomd (bitrd (Lsyl lzBitSame (mEqTrd (Lsyl lzCutTurn (iand (iand (La1i lzBaseNat) (iand ,q ,r)) ,is)) (La1i (ax_mp (ax_mp (Teqcom lzPow32) Tmuleq2) Taddeq2))))
							(Lsyl lbdBitLow (iand (iand (iand ,r ,q) (iand ,(nat 32) ,i-nat)) anr))))
						(Lsyl lzMaskBit (iand ,i-nat anr))))
					(Lsyl lzAndNone (iand (Lsyl lzDigitHigh (iand (iand (iand ,r ,less) ,i-nat) anr)) (Lsyl lzMaskHigh (iand ,i-nat anr))))))))
		(theorem F pub lz_maskAnd ((X Q R class)) #"(pNat Q /\ pNat R) /\ lz_cut X lz_base Q R -> abp_isAnd u40 X lz_lowMask R" (named '(!! lzMaskAnd q1)))

		(theorem F lzXorMaskC ((B Q P X class)) "Q = P -> (abp_isXor u40 B Q X <-> abp_isXor u40 B P X)" (proof (by congr)))
		(theorem F lzXorZero ((B X class) (bound i set)) "X = B -> abp_isXor u40 B mz X"
			`(!! ialda i (Lsyl lzXorNone (iand (Lsyl lzBitSame anl) (Lsyl lbiNoBit (Lsyl indNatCv ,(fst 'anr)))))))
		(theorem F lzTurnLow ((B X M class)) #"(pNat B /\ pNat X) /\ ms (pAdd B X) = M -> paLT X M" (proof (by lia :cert ((0 1)))))
		(theorem F lzXorTurn ((B X class) (bound i set)) #"((pNat B /\ paLT B lz_base) /\ pNat X) /\ ms (pAdd B X) = lz_base -> abp_isXor u40 B lz_lowMask X"
			(let ((b (pth (up 2) 'anl 'anl)) (x (pth (up 2) 'anl 'anr)) (is (snd (up 2))))
				`(!! ialda i (casesda
					(Lsyl lzXorOne (iand
						(Lsyl lboFlip (iand (iand (iand ,(fst b) ,x) ,i-nat) (iand anr (mEqTrd (mEqTrd (DaddS1 ,(fst b) ,x) ,is) (La1i (Teqcom lzPow32))))))
						(Lsyl lzMaskBit (iand ,i-nat anr))))
					(Lsyl lzXorNone (iand
						(binthd (Lsyl lzDigitHigh (iand (iand (iand ,x (Lsyl lzTurnLow (iand (iand ,(fst b) ,x) ,is))) ,i-nat) anr)) (Lsyl lzDigitHigh (iand (iand ,b ,i-nat) anr)))
						(Lsyl lzMaskHigh (iand ,i-nat anr))))))))
		(theorem F pub lz_maskXor ((T Q B X class)) #"(pNat B /\ paLT B lz_base) /\ (lz_inverse T B lz_base X /\ lz_ones T Q) -> abp_isXor u40 B Q X"
			(let ((inv (λ (rule) `(Lsyl ,rule (iand ,(pth (up 1) 'anr 'anl) ,(fst 'anr))))))
				(named (split (pth 'anr 'anr)
					`(mpbird (Lsyl lzXorMaskC ,(snd 'anr)) (Lsyl (!! lzXorZero q1) ,(inv 'lzInverse0)))
					`(mpbird (Lsyl lzXorMaskC ,(snd 'anr)) (Lsyl (!! lzXorTurn q1) (iand (iand ,(fst 'anl) ,(pth (up 1) 'anr 'anl 'anl)) ,(inv 'lzInverse1))))))))

		(theorem F lzOnesNat ((T Q class)) "lz_ones T Q -> pNat Q" (split 'Lid `(mpbird (Lsyl bNatCong ,(snd 'anr)) ,(nat 0)) `(mpbird (Lsyl bNatCong ,(snd 'anr)) ,nat-mask)))
		(theorem F lzOnesSum () #"ms (pAdd mz lz_lowMask) = lz_base" `(Teqtr (Teqcom (ax_mp tru (DaddS1 (La1i ,(bkM-nat 0)) (La1i ,(bkM-nat 4294967295))))) lzMaskSum))
		(theorem F pub lz_onesDigit ((T Q class)) "lz_ones T Q -> lz_inverse T mz lz_base Q"
			(named `(iand lzOnesNat ,(split 'Lid `(orld anr) `(orrd (iand ,(fst 'anr) (mEqTrd (Lsyl Tsuceq (Lsyl Taddeq2 ,(snd 'anr))) (La1i lzOnesSum))))))))
))
