# The masks of 32 bits, by which the runtime cuts and turns digits
(define-library (frontend lisp lower proof masks)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-add bkM-mul)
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
		# M has the lowest K bits
		(theorem F lzMaskFull () (str "ms lz_lowMask = pow2 " d32) `(Teqtr (Teqcom (Teqtr (ax_mp tru (DaddS1 (La1i ,(bkM-nat 0)) (La1i ,(bkM-nat 4294967295)))) (Tsuceq ,(bkM-add 0 4294967295)))) (Teqtr lzMaskSum (Teqcom lzPow32))))
		(theorem F lzMaskOnSum ((M P class)) #"pNat M /\ ms M = P -> pAdd (ms mz) M = P" (proof (by lia :cert ((0 1)))))
		(theorem F lzMaskOn ((M K I class)) #"(pNat M /\ ms M = pow2 K) /\ (pNat I /\ paLT I K) -> yb_bit M I"
			`(mpbird (Lsyl con2b (Lsyl lboFlip (iand (iand (iand ,(nat 0) ,(pth 'anl 'anl)) ,(fst 'anr)) (iand ,(snd 'anr) (Lsyl lzMaskOnSum anl)))))
				(Lsyl lbiNoBit ,(fst 'anr))))
		(theorem F lzHighOff ((X K I class)) #"((pNat X /\ paLT X (pow2 K)) /\ (pNat K /\ pNat I)) /\ ~ paLT I K -> ~ yb_bit X I"
			`(Lsyl lboHigh (iand (iand (iand ,(pth 'anl 'anl 'anl) ,(pth 'anl 'anr 'anl)) ,(pth 'anl 'anr 'anr)) (iand ,(pth 'anl 'anl 'anr) anr))))
		(theorem F lzMaskBit ((I class)) (str #"pNat I /\ paLT I " d32 " -> yb_bit lz_lowMask I")
			`(Lsyl lzMaskOn (iand (La1i (iani ,(bkM-nat 4294967295) lzMaskFull)) Lid)))
		(theorem F lzDigitHigh ((X I class)) (str #"((pNat X /\ paLT X lz_base) /\ pNat I) /\ ~ paLT I " d32 " -> ~ yb_bit X I")
			`(Lsyl lzHighOff (iand (iand (iand ,(pth 'anl 'anl 'anl) (mpbird (La1i (ax_mp lzPow32 ordLtCongR)) ,(pth 'anl 'anl 'anr))) (iand ,(nat 32) ,(snd 'anl))) anr)))
		(theorem F lzMaskHigh ((I class)) (str #"pNat I /\ ~ paLT I " d32 " -> ~ yb_bit lz_lowMask I")
			`(Lsyl lzDigitHigh (iand (iand (iand ,nat-mask (La1i ,(bkM-lt 4294967295 (expt 2 32)))) anl) anr)))

		# -- A bit Z by B and the bit M of the mask

		(theorem F lzAndOne ((z b m wff)) #"(z <-> b) /\ m -> (z <-> b /\ m)" '(bitrd anl (ibid (exp (iand anr anlr)) (exp (Lsyl anl anr)))))
		(theorem F lzAndNone ((z b m wff)) #"~ z /\ ~ m -> (z <-> b /\ m)" '(binthd anl (mtd anr (exp (Lsyl anr anr)))))
		(theorem F lzAndFull ((z b m wff)) #"(z <-> m) /\ b -> (z <-> b /\ m)" '(bitrd anl (ibid (exp (iand anlr anr)) (exp (Lsyl anr anr)))))
		(theorem F lzAndLow ((z b m wff)) #"~ z /\ ~ b -> (z <-> b /\ m)" '(binthd anl (mtd anr (exp (Lsyl anl anr)))))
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
		(theorem F lzTurnLow2 ((B X M class)) #"(pNat B /\ pNat X) /\ ms (pAdd B X) = M -> paLT B M" (proof (by lia :cert ((0 1)))))
		(theorem F lzMaskLess ((M P class)) #"pNat M /\ ms M = P -> paLT M P" (proof (by lia :cert ((0 1)))))
		(theorem F lzXorLow ((B M X K class) (bound i set)) #"((pNat B /\ pNat X) /\ ms (pAdd B X) = pow2 K) /\ ((pNat M /\ ms M = pow2 K) /\ pNat K) -> abp_isXor u40 B M X"
			(let*
				((both (fst (up 2))) (b (pth both 'anl 'anl)) (x (pth both 'anl 'anr)) (is (snd both)) (mask (pth (up 2) 'anr 'anl))
					(high (λ (nat less) `(Lsyl lzHighOff (iand (iand (iand ,nat ,less) (iand ,(pth (up 2) 'anr 'anr) ,i-nat)) anr)))))
				`(!! ialda i (casesda
					(Lsyl lzXorOne (iand (Lsyl lboFlip (iand (iand (iand ,b ,x) ,i-nat) (iand anr (mEqTrd (DaddS1 ,b ,x) ,is)))) (Lsyl lzMaskOn (iand ,mask (iand ,i-nat anr)))))
					(Lsyl lzXorNone (iand
						(binthd ,(high x `(Lsyl lzTurnLow ,both)) ,(high b `(Lsyl lzTurnLow2 ,both)))
						,(high (fst mask) `(Lsyl lzMaskLess ,mask))))))))
		(theorem F lzXorTurn ((B X class)) #"((pNat B /\ paLT B lz_base) /\ pNat X) /\ ms (pAdd B X) = lz_base -> abp_isXor u40 B lz_lowMask X"
			(named `(Lsyl (!! lzXorLow q1)
				(iand (iand (iand ,(pth 'anl 'anl 'anl) ,(snd 'anl)) (mEqTrd anr (La1i (Teqcom lzPow32)))) (La1i (iani (iani ,(bkM-nat 4294967295) lzMaskFull) ,(bkM-nat 32)))))))

		(theorem F lzWholeRem ((bound q set)) "paRem word_mod64 (pow2 u40) mz"
			`(ax_mp (ax_mp (iani ,(bkM-lt 0 (expt 2 64)) (ax_mp tru ,(put-as 'q (num 1)
					`(iand (Lsyl lit_fin (mpbird (Lsyl bNatCong anr) (La1i ,(bkM-nat 1))))
						(mpbird (Lsyl lzQuoC anr) (La1i (Teqtr (Taddeq1 ,(bkM-mul 1 (expt 2 64))) ,(bkM-add (expt 2 64) 0))))))))
				(!! lzRemI q)) (lzRemPow ,(pow 64))))

		# 0 less the bit T has all bits or none, and `and` with the mask M gives M or 0
		(define M64 (lit (- (expt 2 64) 1)))
		(define sign-text (λ (d) (str "(((pNat " d #" /\ paLT " d #" word_mod64) /\ paRem (pAdd " d #" T) (pow2 u40) mz) /\ abp_isAnd u40 " d " M Q)")))
		(theorem F lzSignC ((T Q M D class) (d set)) (str "d = D -> (" (sign-text "d") " <-> " (sign-text "D") ")") (proof (by congr)))
		(theorem F lzPow64 () "pow2 u40 = word_mod64" (named (pow 64)))
		(theorem F lzMask64 () (str #"pNat " M64 #" /\ ms " M64 " = pow2 u40") `(iani ,(bkM-nat (- (expt 2 64) 1)) (Teqtr (Teqtr (Teqcom (Teqtr (ax_mp tru (DaddS1 (La1i ,(bkM-nat 0)) (La1i ,(bkM-nat (- (expt 2 64) 1))))) (Tsuceq ,(bkM-add 0 (- (expt 2 64) 1)))))
			(Teqtr (ax_mp (Teqcom Tb10) Taddeq1) ,(bkM-add 1 (- (expt 2 64) 1)))) (Teqcom lzPow64))))
		(define i-low (snd 'anr))
		(define i-fin `(Lsyl indNatCv ,(fst 'anr)))
		(theorem F lzSignNone ((T Q M class) (bound i set)) (str #"T = mz /\ Q = mz -> " (sign-text "mz"))
			`(iand (iand (La1i (iani ,(bkM-nat 0) ,(bkM-lt 0 (expt 2 64))))
					(mpbird (Lsyl skxRemC (mEqTrd (Lsyl Taddeq2 anl) (La1i ,(bkM-add 0 0)))) (La1i (ax_mp (iani ,(bkM-nat 0) ,(bkM-lt 0 (expt 2 64))) skxRemSelf))))
				(!! ialda i (Lsyl lzAndLow (iand (mpbird (noteqd (Lsyl lzBitSame (Lsyl anr anl))) (Lsyl lbiNoBit ,i-fin)) (Lsyl lbiNoBit ,i-fin))))))
		(theorem F lzSignFull ((T Q M class) (bound i q set)) (str #"T = u1 /\ Q = M -> " (sign-text M64))
			`(iand (iand (La1i (iani ,(bkM-nat (- (expt 2 64) 1)) ,(bkM-lt (- (expt 2 64) 1) (expt 2 64))))
					(mpbird (Lsyl skxRemC (mEqTrd (Lsyl Taddeq2 anl) (La1i ,(bkM-add (- (expt 2 64) 1) 1)))) (La1i (!! lzWholeRem q))))
				(!! ialda i (Lsyl lzAndFull (iand (Lsyl lzBitSame (Lsyl anr anl)) (Lsyl lzMaskOn (iand (La1i lzMask64) (iand ,i-fin ,i-low))))))))
		(theorem F lzSignMask ((T Q M class) (bound d i q set)) (str #"T = mz /\ Q = mz \/ T = u1 /\ Q = M -> E. d " (sign-text "d"))
			(split 'Lid
				(put-as 'd (num 0) '(mpbird (Lsyl lzSignC anr) (Lsyl (!! lzSignNone i) anlr)))
				(put-as 'd (num (- (expt 2 64) 1)) '(mpbird (Lsyl lzSignC anr) (Lsyl (!! lzSignFull i q) anlr)))))
		(theorem F pub lz_maskXor ((T Q B X class)) #"(pNat B /\ paLT B lz_base) /\ (lz_inverse T B lz_base X /\ lz_ones T Q) -> abp_isXor u40 B Q X"
			(let ((inv (λ (rule) `(Lsyl ,rule (iand ,(pth (up 1) 'anr 'anl) ,(fst 'anr))))))
				(named (split (pth 'anr 'anr)
					`(mpbird (Lsyl lzXorMaskC ,(snd 'anr)) (Lsyl (!! lzXorZero q1) ,(inv 'lzInverse0)))
					`(mpbird (Lsyl lzXorMaskC ,(snd 'anr)) (Lsyl lzXorTurn (iand (iand ,(fst 'anl) ,(pth (up 1) 'anr 'anl 'anl)) ,(inv 'lzInverse1))))))))

		(theorem F lzOnesNat ((T Q class)) "lz_ones T Q -> pNat Q" (split 'Lid `(mpbird (Lsyl bNatCong ,(snd 'anr)) ,(nat 0)) `(mpbird (Lsyl bNatCong ,(snd 'anr)) ,nat-mask)))
		(theorem F lzOnesSum () #"ms (pAdd mz lz_lowMask) = lz_base" `(Teqtr (Teqcom (ax_mp tru (DaddS1 (La1i ,(bkM-nat 0)) (La1i ,(bkM-nat 4294967295))))) lzMaskSum))
		(theorem F pub lz_onesDigit ((T Q class)) "lz_ones T Q -> lz_inverse T mz lz_base Q"
			(named `(iand lzOnesNat ,(split 'Lid `(orld anr) `(orrd (iand ,(fst 'anr) (mEqTrd (Lsyl Tsuceq (Lsyl Taddeq2 ,(snd 'anr))) (La1i lzOnesSum))))))))
))
