# The rows of the shifts of small integers, by the numbers of the runtime, and the powers of 2 below 2^30
(define-library (frontend lisp lower proof shifts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend lisp lower proof rows) lit)
		(prefix (only (frontend lisp lower proof low) F) frontend/lisp/lower/proof/low:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/shifts"))
		(import-unit F frontend/lisp/lower/proof/low:F)
		(define (nat n) `(La1i ,(bkM-nat n)))
		(define pow2n '(La1i word_powNat))
		(define (mul a b) `(sylc pMulNat ,a ,b))
		(define (add a b) `(sylc pAddNat ,a ,b))
		(define (tr a b) `(mEqTrd ,a ,b))
		(define (sym p) `(opsSym ,p))
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(La1i ,f) args))
		(define d30 (lit 30))
		(define half (nat (expt 2 29)))
		(define all (nat (expt 2 30)))

		# -- Powers

		(theorem F lbsDouble ((P class)) #"pNat P /\ paLT mz P -> paLT P (pMul P u2)" (proof (by lia :cert ((0 1)))))
		(theorem F lbsPowMono ((I N class)) #"(pNat I /\ pNat N) /\ paLT I N -> paLT (pow2 I) (pow2 N)"
			(uses '(d) '(Lsyl (!! lzLtE d) anr)
				(let ((i (pth (up 1) 'anl 'anl)) (d `(Lsyl indNatCv ,(fst 'anr))) (zero (nat 0)))
					`(mpbird (Lsyl ordLtCongR ,(tr `(Lsyl word_powIdx ,(sym (snd 'anr))) (tr (mps 'word_powAdd (nat 2) `(Lsyl pSuccNat ,i) d) `(Dmulcom ,pow2n ,pow2n))))
						(mpbid (Lsyl word_ltCongL ,(tr `(Lsyl Taddeq1 (Dmul01 ,pow2n)) `(Dadd01 ,pow2n)))
							(Lsyl lbiRoom (iand (iand (iand ,zero ,pow2n) (iand ,pow2n ,pow2n)) (iand (Lsyl abw_powPos ,d)
								(mpbird (Lsyl ordLtCongR ,(mps 'word_powSucc (nat 2) i)) (Lsyl lbsDouble (iand ,pow2n (Lsyl abw_powPos ,i))))))))))))
		(theorem F lbsPowLow ((C class)) (str "pNat C /\\ paLT C " d30 " -> paLT (pow2 C) u40000000")
			`(mpbid (La1i (ax_mp lboPow30 ordLtCongR)) (Lsyl lbsPowMono (iand (iand anl ,(nat 30)) anr))))
		(theorem F lbsPast ((C class)) (str "pNat C /\\ ~ paLT C " d30 " -> paLT " (lit 29) " C") (proof (by lia :cert ((0 1)))))
		(theorem F lbsPowHigh ((C class)) (str "pNat C /\\ ~ paLT C " d30 " -> paLT u20000000 (pow2 C)")
			`(mpbid (La1i (ax_mp lboPow29 word_ltCongL)) (Lsyl lbsPowMono (iand (iand ,(nat 29) anl) lbsPast))))

		# -- What the ops of the machine say

		(theorem F lbsShlC ((X Y Z K L class)) #"K = L -> ((pNat K /\ paRem Y u40 K) /\ paRem (pMul X (pow2 K)) (pow2 u40) Z <-> (pNat L /\ paRem Y u40 L) /\ paRem (pMul X (pow2 L)) (pow2 u40) Z)"
			(proof (by congr)))
		(theorem F lbsShrC ((X Y Z K L class)) #"K = L -> ((pNat K /\ paRem Y u40 K) /\ word_div X (pow2 K) Z <-> (pNat L /\ paRem Y u40 L) /\ word_div X (pow2 L) Z)"
			(proof (by congr)))
		(theorem F lbsShlFold ((X Y Z class) (bound k set)) #"E. k ((pNat k /\ paRem Y u40 k) /\ paRem (pMul X (pow2 k)) (pow2 u40) Z) -> abp_isShl u40 X Y Z" 'Lid)
		(theorem F lbsShrFold ((X Y Z class) (bound k set)) #"E. k ((pNat k /\ paRem Y u40 k) /\ word_div X (pow2 k) Z) -> abp_isLshr u40 X Y Z" 'Lid)
		(theorem F lbsInWord ((C class)) (str "pNat C /\\ paLT C " d30 " -> paLT C u40") (proof (by lia :cert ((0 1)))))
		(theorem F lbsWord ((C class)) #"pNat C /\ paLT C u40 -> paRem C u40 C" (mps 'word_remSmall (nat 64) 'anl 'anr))
		(define (by-count fold cong) `(!! opsUseNat k ,(fst 'anl) (Lsyl (!! ,fold k) ,(ex '(k) `(mpbird (Lsyl ,cong ,(snd 'anr)) (iand (iand ,(pth (up 1) 'anl 'anl) (Lsyl lbsWord ,(fst (up 1)))) ,(snd (up 1))))))))
		(theorem F lbsShlBy ((X C Z class)) #"(pNat C /\ paLT C u40) /\ paRem (pMul X (pow2 C)) (pow2 u40) Z -> abp_isShl u40 X C Z" (by-count 'lbsShlFold 'lbsShlC))
		(theorem F lbsShrBy ((X C Z class)) #"(pNat C /\ paLT C u40) /\ word_div X (pow2 C) Z -> abp_isLshr u40 X C Z" (by-count 'lbsShrFold 'lbsShrC))
		(define by-less '(iand (iand (Lsyl anl anl) (Lsyl lbsInWord anl)) anr))
		(theorem F lbsShlI ((X C Z class)) (str "(pNat C /\\ paLT C " d30 ") /\\ paRem (pMul X (pow2 C)) (pow2 u40) Z -> abp_isShl u40 X C Z") `(Lsyl lbsShlBy ,by-less))
		(theorem F lbsShrI ((X C Z class)) (str "(pNat C /\\ paLT C " d30 ") /\\ word_div X (pow2 C) Z -> abp_isLshr u40 X C Z") `(Lsyl lbsShrBy ,by-less))

		# -- The rows

		(define ints "((lp_diff A x u20000000 /\\ lp_diff B y u20000000) /\\ (pNat C /\\ pAdd C u20000000 = y)) /\\ ")
		(define diff-a (pth 'anl 'anl 'anl))
		(define diff-b (pth 'anl 'anl 'anr))
		(define nat-c (pth 'anl 'anr 'anl))
		(define (first-nat p) `(Lsyl anl (Lsyl lzDiffNats ,p)))
		(define (down k p) (if (= k 0) p `(Lsyl ,p ,(up k))))
		(define (row k p) `(Lsyl (bi2i lbiRowsOf) (Lsyl ,(if (= k 0) 'lbiRow0I 'lbiRow1I) (iand ,refl ,p))))
		(define (moved diff c d eq) `(Lsyl lz_diffShift (iand ,diff (iand (iand ,c ,d) ,eq))))
		(theorem F lbsTurn ((C Y class)) #"pNat C /\ pAdd C u20000000 = Y -> Y = pAdd u20000000 C" (proof (by lia :cert ((0 -1)))))
		(theorem F lbsCount ((B C y class)) #"(pNat C /\ pAdd C u20000000 = y) /\ lp_diff B y u20000000 -> B = lp_nat C"
			`(Lsyl lz_diffOnce (iand anr (Lsyl lbiDiffI (iand (iand (iand ,(first-nat 'anr) ,half) ,(fst 'anl)) (orld (iand ,refl (Lsyl lbsTurn anl))))))))
		(define count `(iand ,nat-c (Lsyl lbsCount (iand ,(snd 'anl) ,diff-b))))
		(theorem F pub lz_shlRow ((A B V C x y s class))
			(str ints "(lp_diff V s u40000000 /\\ pAdd s (pMul u20000000 (pow2 C)) = pAdd (pMul x (pow2 C)) u40000000) -> lp_bits lp_shl A B V")
			(let ((scaled (mul (first-nat diff-a) pow2n)))
				(row 0 `(Lsyl lbiLeftI (iand ,count (Lsyl lbiScaledI (iand ,diff-a
					,(moved (fst 'anr) (add scaled (nat 0)) (mul half pow2n) (tr (snd 'anr) `(Lsyl Taddeq1 ,(sym `(Dadd02 ,scaled))))))))))))
		(theorem F lbsDiffC ((Z A B C D class)) #"A = C /\ B = D -> (lp_diff Z A B <-> lp_diff Z C D)" (proof (by congr)))
		(theorem F pub lz_shrRow ((A B V C Q D R x y s class))
			(str ints #"((((pNat Q /\ pNat D) /\ (pNat R /\ paLT R (pow2 C))) /\ (x = pAdd (pMul Q (pow2 C)) R /\ u20000000 = pMul D (pow2 C))) /\ (lp_diff V s u40000000 /\ pAdd s D = pAdd Q u40000000)) -> lp_bits lp_shr A B V")
			(row 1 `(Lsyl lbiRightI (iand ,count (iand ,(pth 'anr 'anl 'anl 'anr) (Lsyl lbiScaledI (iand
				,(moved (pth 'anr 'anr 'anl) (pth 'anr 'anl 'anl 'anl 'anl) (pth 'anr 'anl 'anl 'anl 'anr) (pth 'anr 'anr 'anr))
				(mpbid (Lsyl lbsDiffC ,(pth 'anr 'anl 'anr)) ,diff-a))))))))
		# the rest is t where the sign bit A is 1, and 2^C - 2^29 + t where it is 0
		(define far #"(((pNat t /\ pNat D) /\ pNat a) /\ ((paLT t u20000000 /\ x = pAdd (pMul u20000000 a) t) /\ (pAdd (ms u20000000) D = P /\ pNat P))) /\ ")
		(theorem F lbsFar0 ((a t x D P class)) (str far "a = mz -> pAdd x (pMul u1 P) = pAdd (pAdd (pMul mz P) (ms (pAdd D t))) u20000000 /\\ paLT (ms (pAdd D t)) P") (proof (by lia :cert (((0 1) (1 -1) (2 536870912)) ((3 1) (1 1))))))
		(theorem F lbsFar1 ((a t x D P class)) (str far "a = u1 -> pAdd x (pMul u1 P) = pAdd (pAdd (pMul u1 P) t) u20000000 /\\ paLT t P") (proof (by lia :cert (((0 1) (2 536870912)) ((3 1) (1 1))))))
		(theorem F pub lz_shrFar ((A B V C a t x y s class))
			(str ints "((~ paLT C " d30 #" /\ ((pNat a /\ pNat t) /\ (paLT t u20000000 /\ x = pAdd (pMul u20000000 a) t))) /\ ((a = mz \/ a = u1) /\ (lp_diff V s u40000000 /\ pAdd s u1 = pAdd a u40000000))) -> lp_bits lp_shr A B V")
			(uses '(d) `(Lsyl (!! lzLtE d) (Lsyl lbsPowHigh (iand ,nat-c ,(pth 'anr 'anl 'anl))))
				(let*
					((g (λ path (apply pth (cons (up 2) path)))) (nat-d `(Lsyl indNatCv ,(fst 'anlr))) (nat-t (g 'anr 'anl 'anr 'anl 'anr)) (diff-v (g 'anr 'anr 'anr 'anl))
						(facts `(iand (iand (iand (iand ,nat-t ,nat-d) ,(g 'anr 'anl 'anr 'anl 'anl)) (iand ,(g 'anr 'anl 'anr 'anr) (iand ,(snd 'anlr) ,pow2n))) anr))
						(side (λ (k thm nat-r)
							(let ((is `(Lsyl ,thm ,facts)))
								(row 1 `(Lsyl lbiRightI (iand ,(down 2 count) (iand (iand ,nat-r ,(snd is)) (Lsyl lbiScaledI (iand
									,(moved diff-v (nat k) (nat 1) (tr (g 'anr 'anr 'anr 'anr) '(Lsyl Taddeq1 anr)))
									,(moved (down 2 diff-a) (add (mul (nat k) pow2n) nat-r) (mul (nat 1) pow2n) (fst is))))))))))))
					(split (pth (up 1) 'anr 'anr 'anl) (side 0 'lbsFar0 `(Lsyl pSuccNat ,(add nat-d nat-t))) (side 1 'lbsFar1 nat-t)))))
))
