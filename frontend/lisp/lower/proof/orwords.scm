# The `or` of 2 words, by which `arithmetic` tests both at once: it is even, or small, just where both are
(define-library (frontend lisp lower proof orwords)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend lisp lower proof answers) pow)
		(prefix (only (frontend lisp lower proof digitbits) F) frontend/lisp/lower/proof/digitbits:)
		(prefix (only (frontend lisp lower proof cuts) F) frontend/lisp/lower/proof/cuts:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/orwords"))
		(import-unit F frontend/lisp/lower/proof/digitbits:F)
		(import-unit F frontend/lisp/lower/proof/cuts:F)
		(define V 'xSetS)
		(define (nat n) `(La1i ,(bkM-nat n)))
		(define (natv p) `(Lsyl indNatCv ,p))
		(define (add a b) `(sylc pAddNat ,a ,b))
		(def F lz_orOf ((R X Y class) (dummy i set)) wff #"A. i (finiteNat i -> (yb_bit R i <-> yb_bit X i \/ yb_bit Y i))")
		(theorem F lorC ((R X Y S A B class)) #"R = S /\ (X = A /\ Y = B) -> (lz_orOf R X Y <-> lz_orOf S A B)" (proof (by congr)))

		# -- That there is one, by the row for integers

		(theorem F lorSome ((x y set) (bound a b v n r i j set)) #"finiteNat x /\ finiteNat y -> E. r (finiteNat r /\ lz_orOf r x y)"
			(let*
				((x (λ (d) (natv (fst (up d))))) (y (λ (d) (natv (snd (up d))))) (n (λ (d) (natv (fst (at d 4)))))
					# the bit I of an integer that is the number of NAT by IS
					(bit (λ (is of nat) `(bitrd (Lsyl lbiIntC (iand ,is ,refl)) (Lsyl ,of ,nat))))
					(both (λ (d) `(oreqd ,(bit (at d 1) 'lbiNat (x d)) ,(bit (at d 2) 'lbiNat (y d)))))
					(all (λ (d fin i) `(bitrd (Lmpd ,fin (Lsyl (!! eal ,i) ,(snd (at d 3)))) ,(both d)))))
				`(!! opsUse a (La1i (xSetP ,(num 8) ,V)) (!! opsUse b (La1i (xSetP ,(num 8) ,V))
					,(uses '(v) `(Lsyl (!! lbiOrSome v) (iand (Lsyl lbiIntI (iand ,(x 2) (orld ,(at 2 1)))) (Lsyl lbiIntI (iand ,(y 2) (orld ,(at 2 2))))))
						(uses '(n) `(Lsyl lbiIntE ,(fst 'anr))
							(split (snd 'anr)
								(put-as 'r V
									(let ((nat-r (λ (d) `(mpbird (Lsyl bNatCong ,(at d 6)) ,(n d)))))
										`(iand (Lsyl lit_fin ,(nat-r 6)) (!! iald i (exp
											(bitrd (bicomd ,(bit `(mEqTrd ,(at 7 5) (Lsyl lzNatC (opsSym ,(at 7 6)))) 'lbiNat (nat-r 7))) ,(all 7 'anr 'i)))))))
								`(!! opsUseNat j ,(add (n 5) (add (x 5) (y 5)))
									,(let*
											((wide (λ (d) `(Lsyl ldbWide (iand (iand ,(n d) ,(x d)) ,(y d)))))
												(high (λ (d nat less) `(Lsyl lbiHigh (iand (iand ,nat ,(natv (fst (at d 6)))) (mpbird (Lsyl ordLtCongR (Lsyl word_powIdx ,(snd (at d 6)))) ,less)))))
												(on `(mpbird ,(bit (at 6 5) 'lbiNeg (n 6)) ,(high 6 (n 6) (pth (wide 6) 'anl 'anl)))))
										(split `(mpbid ,(all 6 (fst 'anr) 'j) ,on)
											`(sylc absurd ,(high 7 (x 7) (pth (wide 7) 'anl 'anr)) anr)
											`(sylc absurd ,(high 7 (y 7) (snd (wide 7))) anr)))))))))))
		(theorem F lorSomeOf ((X Y class) (bound x y r a b v n i j set)) #"pNat X /\ pNat Y -> E. r (finiteNat r /\ lz_orOf r X Y)"
			`(!! opsUseNat x anl (!! opsUseNat y (Lsyl anr anl)
				,(map-ex '(r) `(Lsyl (!! lorSome a b v n r i j) (iand ,(fst (at 2 1)) ,(fst (at 2 2))))
					`(iand ,(fst 'anr) (mpbid (Lsyl lorC (iand ,refl (iand ,(snd (at 3 1)) ,(snd (at 3 2))))) ,(snd 'anr)))))))
		(theorem F pub lz_orSome ((X Y class) (bound r set)) #"pNat X /\ pNat Y -> E. r (finiteNat r /\ lz_orOf r X Y)"
			(named '(!! lorSomeOf q1 q2 r q3 q4 q5 q6 q7 q8)))

		# -- What it says

		(theorem F lorIsOr ((R X Y class) (bound i set)) "lz_orOf R X Y -> abp_isOr u40 X Y R" '(!! ialda i (Lmpd (Lsyl anl anr) (Lsyl (!! eal i) anl))))
		(theorem F pub lz_orIs ((R X Y class)) "lz_orOf R X Y -> abp_isOr u40 X Y R" (named '(!! lorIsOr q1)))
		(define sized #"((pNat R /\ (pNat X /\ pNat Y)) /\ pNat K) /\ lz_orOf R X Y")
		(define (sizes d) (map (λ (path) (apply pth (cons (up d) path))) '((anl anl anl) (anl anl anr anl) (anl anl anr anr) (anl anr))))
		# the number I is below 2^K, by NONE that its bit j, from K on, is 0: at depth 3, by the row and that HIGH of others is 0
		(define (fits i none)
			(let*
				((s (sizes 3)) (j (natv (fst 'anr)))
					(past `(mpbird (noteqd (Lsyl word_ltCongL ,(snd 'anr))) (Lsyl ldbNotUnder (iand ,(natv (snd (up 1))) ,(list-ref s 3)))))
					(high (λ (i less) `(Lsyl lboHigh (iand (iand (iand ,(list-ref s i) ,(list-ref s 3)) ,j) (iand ,less ,past)))))
					(row `(Lmpd ,(fst 'anr) (Lsyl (!! eal j) ,(pth (up 3) 'anr)))))
				`(Lsyl lboSize (iand (iand ,(list-ref (sizes 1) i) ,(list-ref (sizes 1) 3)) (!! iald i (exp
					(!! opsUseNat j ,(add (natv 'anr) (list-ref (sizes 2) 3)) (mpbird (noteqd (Lsyl lbiBitC (iand ,refl (opsSym ,(snd 'anr))))) ,(none high row)))))))))
		(theorem F lorFits ((R X Y K class) (bound i j set)) (str sized #" /\ (paLT X (pow2 K) /\ paLT Y (pow2 K)) -> paLT R (pow2 K)")
			(fits 0 (λ (high row) `(mtd ,(high 1 (fst (at 3 1))) (exp ,(split `(mpbid (Lsyl ,row anl) anr) 'anr `(sylc absurd (Lsyl ,(high 2 (snd (at 3 1))) ,(up 2)) anr)))))))
		(define (part-fits i side) (fits i (λ (high row) `(mtd ,(high 0 (at 3 1)) (exp (mpbird (Lsyl ,row anl) (,side anr)))))))
		(theorem F lorFirst ((R X Y K class) (bound i j set)) (str sized #" /\ paLT R (pow2 K) -> paLT X (pow2 K)") (part-fits 1 'orld))
		(theorem F lorSecond ((R X Y K class) (bound i j set)) (str sized #" /\ paLT R (pow2 K) -> paLT Y (pow2 K)") (part-fits 2 'orrd))
		(theorem F lorFit ((R X Y K class)) (str sized #" -> (paLT R (pow2 K) <-> paLT X (pow2 K) /\ paLT Y (pow2 K))")
			(named '(ibid (exp (iand (!! lorFirst q1 q2) (!! lorSecond q1 q2))) (exp (!! lorFits q1 q2)))))
		(define (below n) (str #"(pNat R /\ (pNat X /\ pNat Y)) /\ lz_orOf R X Y -> (paLT R " n " <-> paLT X " n #" /\ paLT Y " n ")"))
		(define (fit k)
			(let ((c `(La1i (ax_mp ,(pow k) ordLtCongR)))) `(bitrd (bicomd ,c) (bitrd (Lsyl lorFit (iand (iand anl ,(nat k)) anr)) (aneqd ,c ,c)))))
		(theorem F pub lz_orWord ((R X Y class)) (below "word_mod64") (fit 64))
		(theorem F pub lz_orSmall ((R X Y class)) (below "u80000000") (fit 31))
		(theorem F lorTwice((X Q C class)) #"pNat Q /\ (X = pAdd (pMul u2 Q) C /\ C = mz) -> X = pMul u2 Q" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lorOdd ((X Q C class)) #"pNat Q /\ (X = pAdd (pMul u2 Q) C /\ C = u1) -> X = ms (pMul u2 Q)" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lorCutNat ((X Q C class)) #"(pNat Q /\ pNat C) /\ X = pAdd (pMul u2 Q) C -> pNat X"
			`(mpbird (Lsyl bNatCong anr) ,(add `(sylc pMulNat ,(nat 2) ,(fst 'anl)) (snd 'anl))))
		(theorem F lorLast ((X Q C class)) #"(pNat Q /\ pNat C) /\ lz_cut X u2 Q C -> (C = mz <-> ~ yb_bit X mz)"
			(let ((q (pth (up 1) 'anl 'anl)) (is (pth (up 1) 'anr 'anl)))
				`(bitrd ,(split `(Lsyl abw_two (iand ,(snd 'anl) ,(snd 'anr)))
					`(bithd anr (Lsyl abw_evenNot (iand ,q (Lsyl lorTwice (iand ,q (iand ,is anr))))))
					`(binthd (mtd (La1i ,(ne 1 0)) (exp (mEqTrd (opsSym anlr) anr)))
						(Lsyl notnot1 (mpbird (Lsyl abw_remBy (Lsyl lorOdd (iand ,q (iand ,is anr)))) (Lsyl abw_oddRem ,q)))))
					(noteqd (bicomd (Lsyl lbiLow (Lsyl lorCutNat (iand anl ,(fst 'anr)))))))))
		(theorem F lorZeroRow ((R X Y class) (bound i j set)) "lz_orOf R X Y -> (yb_bit R mz <-> yb_bit X mz \\/ yb_bit Y mz)"
			(let ((c `(Lsyl lbiBitC (iand ,refl ,(snd 'anr)))))
				`(!! opsUseNat j (La1i pZeroNat) (bitrd (bicomd ,c) (bitrd (Lmpd ,(fst 'anr) (Lsyl (!! eal j) anl)) (oreqd ,c ,c))))))
		(theorem F pub lz_orEven ((R X Y P Q S A B C class))
			#"(((pNat P /\ pNat A) /\ lz_cut R u2 P A) /\ (((pNat Q /\ pNat B) /\ lz_cut X u2 Q B) /\ ((pNat S /\ pNat C) /\ lz_cut Y u2 S C))) /\ lz_orOf R X Y -> (A = mz <-> B = mz /\ C = mz)"
			(named `(bitrd (Lsyl lorLast ,(pth 'anl 'anl)) (bitrd (noteqd (Lsyl (!! lorZeroRow q1 q2) anr)) (bitrd (La1i notor)
				(bicomd (aneqd (Lsyl lorLast ,(pth 'anl 'anr 'anl)) (Lsyl lorLast ,(pth 'anl 'anr 'anr)))))))))
))
