# Quotients and rests of words
(define-library (frontend lisp lower proof rests)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(prefix (only (frontend lisp lower proof numbers) F) frontend/lisp/lower/proof/numbers:)
		(prefix (only (frontend lisp lower proof ready) F) frontend/lisp/lower/proof/ready:)
		(prefix (only (frontend lisp lower proof sums) F) frontend/lisp/lower/proof/sums:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/rests"))
		(import-unit F frontend/lisp/lower/proof/sums:F)
		(import-unit F frontend/lisp/lower/proof/numbers:F)
		(import-unit F frontend/lisp/lower/proof/ready:F)
		(define V 'xSetS)
		(def F lz_cut ((X M Q R class)) wff #"X = pAdd (pMul M Q) R /\ paLT R M")
		(theorem F lzRemOpen((X M R class) (bound q set)) #"paRem X M R -> paLT R M /\ E. q (finiteNat q /\ pAdd (pMul q M) R = X)" 'Lid)
		(theorem F lzTurn ((Q M R class)) #"pNat Q /\ pNat M -> pAdd (pMul Q M) R = pAdd (pMul M Q) R" '(Lsyl Taddeq1 (Dmulcom anl anr)))
		(theorem F pub lz_cutSome ((X M class) (bound q r set)) #"pNat X /\ (pNat M /\ paLT mz M) -> E. r E. q ((finiteNat q /\ finiteNat r) /\ lz_cut X M q r)"
			(map-ex '(r) `(Lmpd anl (Lmpd ,(snd 'anr) (Lmpd ,(fst 'anr) (La1i (!! word_remTotal r)))))
				(map-ex '(q) `(Lsyl anr (Lsyl (!! lzRemOpen q) ,(snd 'anr)))
					`(iand (iand ,(fst 'anr) ,(fst 'anlr))
						(iand (mEqTrd (opsSym ,(snd 'anr)) (Lsyl lzTurn (iand (Lsyl indNatCv ,(fst 'anr)) ,(pth (up 2) 'anr 'anl))))
							(Lsyl anl (Lsyl (!! lzRemOpen q) ,(snd 'anlr))))))))
		(define turned `(mEqTrd (Lsyl lzTurn (iand ,(pth 'anl 'anr 'anl) ,(fst 'anl))) (opsSym ,(fst 'anr))))
		(theorem F lzDivideI ((X K Q class) (bound r set)) #"E. r (finiteNat r /\ paLT r K /\ pAdd (pMul Q K) r = X) -> word_div X K Q" 'Lid)
		(theorem F lzRestC ((X M Q r s class)) #"r = s -> (pAdd (pMul Q M) r = X <-> pAdd (pMul Q M) s = X)" (proof (by congr)))
		(theorem F lzCutDiv ((X M Q class) (r set) (bound s set)) #"(pNat M /\ (pNat Q /\ finiteNat r)) /\ lz_cut X M Q r -> word_div X M Q"
			`(Lsyl (!! lzDivideI s) ,(put-as 's V
				`(iand (iand (Lsyl lit_fin (mpbird (Lsyl bNatCong anr) (Lsyl indNatCv ,(pth 'anl 'anl 'anr 'anr)))) (mpbird (Lsyl word_ltCongL anr) ,(pth 'anl 'anr 'anr)))
					(mpbird (Lsyl lzRestC anr) (Lsyl ,turned anl))))))
		(theorem F pub lz_cutDiv ((X M Q class) (r set)) #"(pNat M /\ (pNat Q /\ finiteNat r)) /\ lz_cut X M Q r -> word_div X M Q" (named 'lzCutDiv))
		(theorem F lzCutRem ((X M R class) (q set) (bound k set)) #"(pNat M /\ (finiteNat q /\ pNat R)) /\ lz_cut X M q R -> paRem X M R"
			`(Lsyl (!! lzRemI k) (iand ,(snd 'anr) ,(put-as 'k V
				`(iand (Lsyl lit_fin (mpbird (Lsyl bNatCong anr) (Lsyl indNatCv ,(pth 'anl 'anl 'anr 'anl))))
					(mpbird (Lsyl lzQuoC anr) (Lsyl (mEqTrd (Lsyl lzTurn (iand (Lsyl indNatCv ,(pth 'anl 'anr 'anl)) ,(fst 'anl))) (opsSym ,(fst 'anr))) anl)))))))
		(theorem F pub lz_cutRem ((X M R class) (q set)) #"(pNat M /\ (finiteNat q /\ pNat R)) /\ lz_cut X M q R -> paRem X M R" (named 'lzCutRem))

		(theorem F lzSubAdd ((x y z set)) #"word_subAt word_mod64 x y z -> (finiteNat z /\ paLT z word_mod64) /\ paRem (pAdd y z) word_mod64 x"
			`(iand ,(pth 'Lid 'anl 'anl 'anr) anr))
		(theorem F lzPlusTurn ((A B class)) #"pNat A /\ pNat B -> pAdd A B = pAdd B A" (proof (by lia)))
		(theorem F lzHalfEven ((V Q R class)) #"pNat Q /\ (V = pAdd (pMul u2 Q) R /\ R = mz) -> V = pMul u2 Q" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lzSumTurn ((y z set)) #"finiteNat z /\ finiteNat y -> pAdd y z = pAdd z y" '(Lsyl lzPlusTurn (iand (Lsyl indNatCv anr) (Lsyl indNatCv anl))))
		(theorem F lzSubSets ((x y set) (bound z set)) #"(finiteNat x /\ paLT x word_mod64) /\ (finiteNat y /\ paLT y word_mod64) -> E. z ((finiteNat z /\ paLT z word_mod64) /\ paRem (pAdd z y) (pow2 u40) x)"
			(map-ex '(z) `(Lmpd anr (Lmpd anl (La1i (ax_mp word_mod64Nat (!! word_subTotal z)))))
				(let ((facts '(Lsyl lzSubAdd anr)))
					`(iand ,(fst facts) (mpbird (La1i (ax_mp abp_pow64 sklRemBitC))
						(mpbid (Lsyl skxRemC (Lsyl lzSumTurn (iand ,(fst (fst facts)) ,(pth 'anl 'anr 'anl)))) ,(snd facts)))))))
		(define (some x y) (str "(pNat " x " /\\ paLT " x " word_mod64) /\\ (pNat " y " /\\ paLT " y " word_mod64)"))
		(define (difference x y) (str "E. z ((finiteNat z /\\ paLT z word_mod64) /\\ paRem (pAdd z " y ") (pow2 u40) " x ")"))
		(theorem F lzSubC ((X Y x y class) (bound z set)) (str "x = X /\\ y = Y -> (" (difference "x" "y") " <-> " (difference "X" "Y") ")") (proof (by congr)))
		(theorem F lzSubSome ((X Y class) (bound x y z set)) (str (some "X" "Y") " -> " (difference "X" "Y"))
			`(!! opsUse x (Lsyl abpD_natSet ,(fst 'anl)) (!! opsUse y (Lsyl abpD_natSet ,(pth 'anl 'anr 'anl))
				(mpbid (Lsyl lzSubC (iand anlr anr)) (Lsyl (!! lzSubSets z)
					,(let ((below (λ (eq p) `(iand (Lsyl lit_fin (mpbird (Lsyl bNatCong ,eq) ,(fst p))) (mpbird (Lsyl word_ltCongL ,eq) ,(snd p))))))
						`(iand ,(below 'anlr (fst (up 2))) ,(below 'anr (snd (up 2))))))))))
		(theorem F pub lz_subSome ((X Y class) (bound z set)) (str (some "X" "Y") " -> " (difference "X" "Y")) (named '(!! lzSubSome q1 q2 z)))

		(theorem F lzNatSmall1 ((Y class) (n set) (bound k m set)) #"finiteNat n /\ paLT n u20000000 -> lz_small Y (lp_nat n) (pMul u2 n)"
			`(Lsyl (!! lzSmallRow k m) (iand (Lsyl lzTwiceBelow (iand (Lsyl indNatCv anl) (Lsyl lzWider (iand (Lsyl indNatCv anl) anr))))
				(orrd ,(put-as 'k V `(iand (mpbird (Lsyl bNatCong anr) (Lsyl indNatCv ,(fst 'anl))) (orrd (iand (mpbird (Lsyl word_ltCongL anr) ,(snd 'anl))
					(orld (iand (opsSym (Lsyl lzNatC anr)) (opsSym (Lsyl lzTwiceC anr))))))))))))
		(theorem F lzNatSmall ((Y class) (n set)) #"finiteNat n /\ paLT n u20000000 -> lz_small Y (lp_nat n) (pMul u2 n)" (named 'lzNatSmall1))

		# -- The typed words of an environment, and how wide they are
		(theorem F lzTyped ((N X class) (h #"xSet N")) #"pNat X -> xSet (pr (yb_bv N) X)" (named `(Lsyl abpD_prSetS (iand (La1i (xSetP ,(num 0) h)) abpD_natSet))))
		(theorem F lzBits ((N M X class) (n #"(pNat N /\ paLT mz N) /\ ~ paLT u40 N") (p #"pow2 N = M")) #"pNat X /\ paLT X M -> yb_bits N X"
			'(iand (La1i n) (iand anl (mpbird (La1i (ordLtCongR p)) anr))))
		(theorem F lzDivBaseC ((A M N S class)) #"M = N -> (word_div A M S <-> word_div A N S)" (proof (by congr)))
		(theorem F lzDivPow((X N M Q class) (p #"pow2 N = M")) #"word_div X M Q -> word_div X (pow2 N) Q" '(bi2i (ax_mp p lzDivBaseC)))
		(theorem F lzRemPow ((X N M R class) (p #"pow2 N = M")) #"paRem X M R -> paRem X (pow2 N) R" '(bi2i (ax_mp p sklRemBitC)))
		(theorem F lzShlRem ((X N M T class) (p #"pow2 N = M")) #"pMul X M = T /\ (pNat T /\ paLT T word_mod64) -> paRem (pMul X (pow2 N)) (pow2 u40) T"
			'(mpbird (Lsyl skxRemC (mEqTrd (La1i (Tmuleq2 p)) anl)) (Lsyl skxRemSelf anr)))
))
