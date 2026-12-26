# Which of 2 integers is lower, or whether they are the same, by their signs and numbers and by their words
(define-library (frontend lisp lower proof compared)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(prefix (only (frontend lisp lower proof digitcmp) F) frontend/lisp/lower/proof/digitcmp:)
		(prefix (only (frontend lisp lower proof totals) F) frontend/lisp/lower/proof/totals:)
		(prefix (only (frontend lisp lower proof numbers) F) frontend/lisp/lower/proof/numbers:)
		(prefix (only (frontend lisp lower proof bigwide) F) frontend/lisp/lower/proof/bigwide:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/compared"))
		(import-unit F frontend/lisp/lower/proof/digitcmp:F)
		(import-unit F frontend/lisp/lower/proof/totals:F)
		(import-unit F frontend/lisp/lower/proof/numbers:F)
		(import-unit F frontend/lisp/lower/proof/bigwide:F)
		(define V 'xSetS)
		(define never `(La1i ,(ne 0 1)))
		(define (which k p) (case k ((0) `(orld (orld ,p))) ((1) `(orld (orrd ,p))) ((2) `(orrd (orld ,p))) (else `(orrd (orrd ,p)))))

		# -- `<`

		(def F lz_lessBy ((N P M Q class) (A wff)) wff
			#"((P = u1 /\ Q = mz) /\ A \/ (P = mz /\ Q = u1) /\ ~ A) \/ ((P = mz /\ Q = mz) /\ (A <-> paLT N M) \/ (P = u1 /\ Q = u1) /\ (A <-> paLT M N))")
		(define (parts-are a b c d) (str #"(pNat N /\ pNat M) /\ ((A = " a #" /\ B = " b #") /\ (C = " c #" /\ D = " d "))"))
		(define less "paLT (pAdd A D) (pAdd B C)")
		(theorem F lcmUp ((N M A B C D class)) (str (parts-are "mz" "ms N" "M" "mz") " -> " less) (proof (by lia :cert ((3 1) (0 1) (1 -1)))))
		(theorem F lcmDown ((N M A B C D class)) (str (parts-are "N" "mz" "mz" "ms M") " -> ~ " less) (proof (by lia :cert ((2 1) (1 1)))))
		(theorem F lcmPlus1 ((N M A B C D class)) (str "(" (parts-are "N" "mz" "M" "mz") #") /\ paLT N M -> " less) (proof (by lia :cert ((3 1) (0 1) (4 1) (2 -1)))))
		(theorem F lcmPlus2 ((N M A B C D class)) (str "(" (parts-are "N" "mz" "M" "mz") #") /\ " less " -> paLT N M") (proof (by lia :cert ((0 -1) (4 1) (2 1) (1 1)))))
		(theorem F lcmMinus1 ((N M A B C D class)) (str "(" (parts-are "mz" "ms N" "mz" "ms M") #") /\ paLT M N -> " less) (proof (by lia :cert ((3 1) (0 1) (4 1) (1 -1)))))
		(theorem F lcmMinus2 ((N M A B C D class)) (str "(" (parts-are "mz" "ms N" "mz" "ms M") #") /\ " less " -> paLT M N") (proof (by lia :cert ((3 -1) (4 1) (2 1) (1 1)))))
		(theorem F lcmTurn ((N P M Q A B C D class) (S wff)) (str #"((pNat N /\ pNat M) /\ (lz_parts N P A B /\ lz_parts M Q C D)) /\ lz_lessBy N P M Q S -> (S <-> " less ")")
			(let*
				((side (λ (low? half bit) `(Lsyl ,(if low? 'lzPartsLow 'lzPartsHigh) (iand ,(pth (up 2) 'anl 'anr half) ,(pth 'anr 'anl bit)))))
					(are (λ (p-low? q-low?) `(iand ,(pth (up 2) 'anl 'anl) (iand ,(side p-low? 'anl 'anl) ,(side q-low? 'anr 'anr)))))
					(iff (λ (p-low? there back)
						(let ((parts (are p-low? p-low?)))
							`(ibid (exp (Lsyl ,there (iand (Lsyl ,parts anl) (mpbid ,(pth 'anl 'anr 'anr) anr)))) (exp (mpbird ,(pth 'anl 'anr 'anr) (Lsyl ,back (iand (Lsyl ,parts anl) anr)))))))))
				(split 'anr
					(split 'anr `(bithd ,(snd 'anr) (Lsyl lcmUp ,(are #false #true))) `(binthd ,(snd 'anr) (Lsyl lcmDown ,(are #true #false))))
					(split 'anr (iff #true 'lcmPlus1 'lcmPlus2) (iff #false 'lcmMinus1 'lcmMinus2)))))
		(define signs #"((pNat N /\ pNat M) /\ (lz_signs X N P /\ lz_signs Y M Q))")
		(theorem F lcmLess ((N P M Q X Y V class) (A wff) (bound a b c d n set)) (str signs #" /\ (lp_says V A /\ lz_lessBy N P M Q A) -> lp_arith lp_less X Y V")
			(let ((nat (λ (side) (pth 'anl 'anl side))) (sign (λ (side) (pth 'anl 'anr side))))
				(uses '(a b) `(Lsyl (!! lzPartsSome a b n) (iand ,(nat 'anl) (Lsyl lzSignIsBit ,(sign 'anl))))
					(uses '(c d) `(Lsyl (!! lzPartsSome c d n) (iand (Lsyl ,(nat 'anr) anl) (Lsyl lzSignIsBit (Lsyl ,(sign 'anr) anl))))
						(let*
							((g (up 2)) (diff (λ (side k) `(Lsyl (!! lzSignsDiff n) (iand (iand ,(pth g 'anl 'anl side) ,(pth g 'anl 'anr side)) ,(at 2 k))))))
							`(Lsyl (!! lzArithI a b c d) (iand (iand ,(diff 'anl 1) ,(diff 'anr 2))
								,(dis 4 5 `(iand ,refl (mpbid (Lsyl lzSaysC (Lsyl lcmTurn (iand (iand ,(pth g 'anl 'anl) (iand ,(at 2 1) ,(at 2 2))) ,(pth g 'anr 'anr)))) ,(pth g 'anr 'anl)))))))))))
		(theorem F pub lz_lessBig ((N P M Q X Y V class) (A wff)) (str signs #" /\ (lp_says V A /\ lz_lessBy N P M Q A) -> lp_arith lp_less X Y V")
			(named '(!! lcmLess q1 q2 q3 q4 q5)))

		# the 4 cases of the bits that P and Q say, each with them as the facts at the depths D + 1 and D + 2
		(define (four p q d go)
			(let ((second (λ (i) (split `(Lsyl ,q anl) (go i 0) (go i 1)))))
				(split p (second 0) (second 1))))
		(define p-is (at 2 1))
		(define q-is (at 2 2))
		(define (not-one is) `(mtd ,never (exp (mEqTrd (opsSym (Lsyl ,is anl)) anr))))
		(define (not-zero is) `(mtd ,never (exp (mEqTrd (opsSym anr) (Lsyl ,is anl)))))
		(define (row k p) (which k `(iand (iand ,p-is ,q-is) ,p)))
		(define bits #"(lz_bit P /\ lz_bit Q)")
		(define nats #"(pNat N /\ pNat M)")
		(define (lower a b) `(Lsyl lcpNotBoth (iand (iand ,(pth (up 2) 'anl 'anr a) ,(pth (up 2) 'anl 'anr b)) ,(pth (up 2) 'anr))))
		(theorem F pub lz_lessUnder ((N P M Q class)) (str "(" bits #" /\ " nats #") /\ paLT N M -> lz_lessBy N P M Q (Q = mz)")
			(four (pth 'anl 'anl 'anl) (pth 'anl 'anl 'anr) 0 (λ (p q)
				(if (= p 0)
					(if (= q 0) (row 2 `(bithd ,q-is ,(pth (up 2) 'anr))) (row 1 (not-zero q-is)))
					(if (= q 0) (row 0 q-is) (row 3 `(binthd ,(not-zero q-is) ,(lower 'anl 'anr))))))))
		(theorem F pub lz_lessOver ((N P M Q class)) (str "(" bits #" /\ " nats #") /\ paLT M N -> lz_lessBy N P M Q (P = u1)")
			(four (pth 'anl 'anl 'anl) (pth 'anl 'anl 'anr) 0 (λ (p q)
				(if (= p 0)
					(if (= q 0) (row 2 `(binthd ,(not-one p-is) ,(lower 'anr 'anl))) (row 1 (not-one p-is)))
					(if (= q 0) (row 0 p-is) (row 3 `(bithd ,p-is ,(pth (up 2) 'anr))))))))
		(theorem F pub lz_lessSigns ((N P M Q class)) (str bits #" /\ ~ P = Q -> lz_lessBy N P M Q (P = u1)")
			(four (pth 'anl 'anl) (pth 'anl 'anr) 0 (λ (p q)
				(if (= p q) `(sylc absurd ,(pth (up 2) 'anr) ,(to p-is q-is)) (if (= p 0) (row 1 (not-one p-is)) (row 0 p-is))))))
		(theorem F pub lz_lessPlus ((N P M Q class)) #"(P = Q /\ lz_bit P) /\ ~ P = u1 -> lz_lessBy N P M Q (paLT N M)"
			(split (pth 'anl 'anr) (which 2 `(iand (iand anr (mEqTrd (opsSym ,(pth 'anl 'anl 'anl)) anr)) (La1i Lbiid))) `(sylc absurd ,(pth 'anl 'anr) anr)))
		(theorem F pub lz_lessMinus ((N P M Q class)) #"P = Q /\ P = u1 -> lz_lessBy N P M Q (paLT M N)"
			(which 3 '(iand (iand anr (mEqTrd (opsSym anl) anr)) (La1i Lbiid))))

		# -- `=`

		(theorem F lcmIntE ((Z class) (bound a b set)) "lp_isInt Z -> E. a E. b lp_diff Z a b" 'Lid)
		(theorem F lcmEqual ((X Y V class) (bound a b c d set)) #"(lp_isInt X /\ lp_isInt Y) /\ lp_says V (X = Y) -> lp_arith lp_equal X Y V"
			(uses '(a b) `(Lsyl (!! lcmIntE a b) ,(pth 'anl 'anl)) (uses '(c d) `(Lsyl (!! lcmIntE c d) ,(pth (up 1) 'anl 'anr))
				`(Lsyl (!! lzArithI a b c d) (iand (iand ,(at 2 1) ,(at 2 2)) ,(dis 3 5 `(iand ,refl ,(pth (up 2) 'anr))))))))
		(theorem F pub lz_equalInts ((X Y V class)) #"(lp_isInt X /\ lp_isInt Y) /\ lp_says V (X = Y) -> lp_arith lp_equal X Y V" (named '(!! lcmEqual q1 q2 q3 q4)))

		(theorem F lcmSignsN ((X N M P class)) "N = M -> (lz_signs X N P <-> lz_signs X M P)" (proof (by congr)))
		(theorem F lcmSignsX ((X Y N P class)) "X = Y -> (lz_signs X N P <-> lz_signs Y N P)" (proof (by congr)))
		(theorem F lcmSetsOnce ((X P Q class) (n m set)) #"lz_signs X n P /\ lz_signs X m Q -> n = m /\ P = Q"
			(let*
				((one (at 2 1)) (other (at 2 2)) (same (λ (thm) `(iand (Lsyl ,thm (iand ,(snd one) ,(snd other))) ,(to (fst one) (fst other))))))
				(split 'anl
					(split (snd 'anl) (same 'lzNatOnce) `(Lsyl lzSignSame (iand ,(snd one) ,(snd other))))
					(split (snd 'anl) `(Lsyl lzSignSame (iand ,(snd other) ,(snd one))) (same 'lzNegSame)))))
		(theorem F lcmSignsOnce ((X N M P Q class) (bound n m set)) #"(pNat N /\ pNat M) /\ (lz_signs X N P /\ lz_signs X M Q) -> N = M /\ P = Q"
			`(!! opsUseNat n ,(pth 'anl 'anl) (!! opsUseNat m ,(pth (up 1) 'anl 'anr)
				,(let*
					((is (λ (k) (snd (at 2 k)))) (sign (λ (side k) `(mpbird (Lsyl lcmSignsN ,(is k)) ,(pth (up 2) 'anr side)))) (once `(Lsyl lcmSetsOnce (iand ,(sign 'anl 1) ,(sign 'anr 2)))))
					`(iand (mEqTrd (opsSym ,(is 1)) (mEqTrd ,(fst once) ,(is 2))) ,(snd once))))))
		(theorem F lcmSignsIs ((X Y N M P Q class)) #"(lz_signs X N P /\ lz_signs Y M Q) /\ (N = M /\ P = Q) -> X = Y"
			(let*
				((one (at 2 1)) (other (at 2 2)) (eqs (pth (up 2) 'anr)) (same (λ (cong) `(mEqTrd ,(snd one) (mEqTrd (Lsyl ,cong ,(fst eqs)) (opsSym ,(snd other)))))))
				(split (pth 'anl 'anl)
					(split (pth 'anl 'anl 'anr) (same 'lzNatC) `(sylc absurd ,never (mEqTrd (opsSym ,(fst one)) (mEqTrd ,(snd eqs) ,(fst other)))))
					(split (pth 'anl 'anl 'anr) `(sylc absurd ,never (mEqTrd (opsSym ,(fst other)) (mEqTrd (opsSym ,(snd eqs)) ,(fst one)))) (same 'lzNegC)))))

		(theorem F lcmNumberE ((V W class) (bound n set)) (str #"lz_number V W -> E. n ((pNat n /\ paLT n u20000000) /\ "
				#"(V = lp_nat n /\ W = pMul u2 n \/ V = lp_neg n /\ pAdd W (pMul u2 (ms n)) = u80000000))") 'Lid)
		(define small-parts #"E. n E. p (((pNat n /\ paLT n u20000000) /\ lz_bit p) /\ lz_signs V n p)")
		(theorem F pub lz_smallParts ((V W class) (bound n p set)) (str "lz_number V W -> " small-parts)
			(let ((case (λ (bit side) (put-as 'p (num bit) `(iand (iand ,(pth (up 2) 'anr 'anl) (,side anr)) (,side (iand anr ,(fst (at 2 1)))))))))
				(map-ex '(n) '(!! lcmNumberE n) (split (snd 'anr) (case 0 'orld) (case 1 'orrd)))))
		# that X and Y, with the numbers and signs at NUMBERS and SIGNS under 1 fact more, are the same makes the numbers and signs so
		(define (once numbers signs)
			(let ((one (λ (side) `(Lsyl (Lsyl ,side ,signs) anl))))
				`(Lsyl (!! lcmSignsOnce u v) (iand (Lsyl ,numbers anl) (iand (mpbid (Lsyl lcmSignsX anr) ,(one 'anl)) ,(one 'anr))))))
		(define (wide-row h x v w n m b p d) (str "(((lz_hasOctets " h " " x " " d #" /\ mem_raw_loadRel " d " mz u8 " w #") /\ (lz_digits " d " " n " " b #" /\ lz_signs " v " " b " " p #")) /\ "
			"((paLT " n #" u8000000 /\ " w " = lz_isWide " n " " p #") /\ (~ paLT " b #" u20000000 /\ (" n " = ms " m #" /\ ~ paLT " b " (lz_weight " m ")))))"))
		(define (number-of row) `(Lsyl lz_digitsNat ,(pth row 'anl 'anr 'anl)))
		(define (value-of row) (pth (number-of row) 'anr 'anl))
		(theorem F lcmSmall ((H B X Y V W class) (bound n p k m b q d u v set)) #"lz_number X V /\ lz_wide H B Y W -> ~ X = Y"
			(uses '(n p) '(Lsyl (!! lz_smallParts n p) anl) (uses '(k m b q d) `(Lsyl (!! lzWideParts k m b q d) ,(snd (up 1)))
				(let ((small (at 2 1)) (wide (at 2 2)))
					`(mtd ,(pth wide 'anr 'anr 'anl) (exp (mpbid
						(Lsyl word_ltCongL ,(fst (once `(iand ,(pth small 'anl 'anl 'anl) ,(value-of wide)) `(iand ,(snd small) ,(pth wide 'anl 'anr 'anr)))))
						(Lsyl ,(pth small 'anl 'anl 'anr) anl))))))))
		(theorem F pub lz_smallNotWide ((H B X Y V W class)) #"lz_number X V /\ lz_wide H B Y W -> ~ X = Y" (named '(!! lcmSmall q1 q2 q3 q4 q5 q6 q7 q8 q9)))

		# the highest digit is not 0, so the number of digits is of the value
		(define (top d n m x) (str "((lz_digits " d " " n " " x #" /\ pNat " m #") /\ (" n " = ms " m #" /\ ~ paLT " x " (lz_weight " m ")))"))
		(theorem F lcmNotLonger ((D N Q X E M R Y class) (bound k set)) (str "((" (top "D" "N" "Q" "X") #" /\ " (top "E" "M" "R" "Y") #") /\ X = Y) -> ~ paLT N M")
			(let ((one (λ path (apply pth (append '(anl anl) path)))) (other (λ path (apply pth (append '(anl anr) path)))))
				`(mtd (Lsyl lcpNotSame (iand (iand ,(pth `(Lsyl lz_digitsNat ,(one 'anl 'anl)) 'anr 'anl) ,(pth `(Lsyl lz_digitsNat ,(other 'anl 'anl)) 'anr 'anl)) anr))
					(exp (Lsyl (!! lcpShort k) (iand (Lsyl (iand (iand ,(one 'anl 'anl) ,(pth `(Lsyl lz_digitsNat ,(other 'anl 'anl)) 'anr 'anl))
						(iand (iand ,(other 'anl 'anr) ,(other 'anr 'anl)) ,(other 'anr 'anr))) anl) anr))))))
		(theorem F lcmSameLength ((D N Q X E M R Y class) (bound k set)) (str "((" (top "D" "N" "Q" "X") #" /\ " (top "E" "M" "R" "Y") #") /\ X = Y) -> N = M")
			(let ((count (λ (side) `(Lsyl anl (Lsyl lz_digitsNat ,(pth 'anl side 'anl 'anl))))))
				`(Lsyl lzEqual (iand (iand ,(count 'anl) ,(count 'anr))
					(iand (!! lcmNotLonger k) (Lsyl (!! lcmNotLonger k) (iand (iand (Lsyl anr anl) (Lsyl anl anl)) (opsSym anr))))))))
		(theorem F lcmPredNat ((N class) (m set)) #"pNat N /\ N = ms m -> pNat m" `(sylc sxuPred (La1i ,V) (mpbid (Lsyl bNatCong anr) anl)))
		(theorem F lcmWideC ((N M P Q class)) #"N = M /\ P = Q -> lz_isWide N P = lz_isWide M Q" (proof (by congr)))
		(theorem F lcmWideOnce ((H G A B X Y V W class) (bound n m b p d n1 m1 b1 p1 d1 k u v set)) #"(lz_wide H A X V /\ lz_wide G B Y W) /\ ~ V = W -> ~ X = Y"
			(uses '(n m b p d) '(Lsyl (!! lzWideParts n m b p d) (Lsyl anl anl)) (uses '(n1 m1 b1 p1 d1) `(Lsyl (!! lzWideParts n1 m1 b1 p1 d1) ,(pth (up 1) 'anl 'anr))
				(let*
					((one (at 2 1)) (other (at 2 2)) (same (once `(iand ,(value-of one) ,(value-of other)) `(iand ,(pth one 'anl 'anr 'anr) ,(pth other 'anl 'anr 'anr))))
						(is (λ (row) (pth row 'anr 'anl 'anr))) (length (λ (row) (pth row 'anr 'anr 'anr 'anl)))
						(top (λ (row) `(iand (iand ,(pth row 'anl 'anr 'anl) (Lsyl lcmPredNat (iand (Lsyl anl ,(number-of row)) ,(length row)))) ,(pth row 'anr 'anr 'anr)))))
					`(mtd ,(snd (up 2)) (exp (mEqTrd (Lsyl ,(is one) anl) (mEqTrd
						(Lsyl lcmWideC (iand (Lsyl (!! lcmSameLength k) (iand (Lsyl (iand ,(top one) ,(top other)) anl) ,(fst same))) ,(snd same)))
						(opsSym (Lsyl ,(is other) anl))))))))))
		(theorem F pub lz_wideNotSame ((H G A B X Y V W class)) #"(lz_wide H A X V /\ lz_wide G B Y W) /\ ~ V = W -> ~ X = Y"
			(with-dummies (c1 c2 c3 c4 c5 c6 c7 c8 c9 d1 d2 d3 d4) 'lcmWideOnce))

		# the word says the number of digits and the sign
		(theorem F lcmCountPart ((N M class)) #"(pNat N /\ pNat M) /\ pAdd u8000000 N = pAdd u8000000 M -> N = M" (proof (by lia :cert ((0 1)))))
		(theorem F lcmSignPart ((N P M Q class)) #"(((pNat N /\ pNat M) /\ (pNat P /\ pNat Q)) /\ N = M) /\ pAdd u10000000 (pAdd (pMul u2 N) P) = pAdd u10000000 (pAdd (pMul u2 M) Q) -> P = Q"
			(proof (by lia :cert ((1 1) (0 -2)))))
		(define word-side (λ (n x b p w) (str "((pNat " n #" /\ paLT " n #" u8000000) /\ (lz_signs " x " " b " " p #" /\ " w " = lz_isWide " n " " p "))")))
		(define same-given (str "(" (word-side "N" "X" "B" "P" "V") #" /\ " (word-side "M" "Y" "C" "Q" "W") #") /\ ((pNat B /\ pNat C) /\ V = W)"))
		(theorem F lcmWordParts ((N P M Q B C X Y V W class)) (str same-given #" -> N = M /\ P = Q")
			(let*
				((sign (λ (side) `(Lsyl lzTrimSign ,(pth 'anl side 'anr 'anl)))) (count (λ (side) (pth 'anl side 'anl 'anl)))
					(both (λ (f) `(iand ,(f 'anl) ,(f 'anr)))) (p (λ (side) (fst (sign side)))) (num-of (λ (n) `(La1i ,(bkM-nat n)))) (plus (λ (a b) `(sylc pAddNat ,a ,b)))
					(is (λ (side) (let ((is (pth 'anl side 'anr 'anr))) (if (eq? side 'anl) is `(mEqTrd ,(pth 'anr 'anr) ,is)))))
					(once (λ (thm m part) `(Lsyl abw_divOne (iand (iand ,(num-of m) ,(both part))
						,(both (λ (side) `(Lsyl anl (Lsyl ,thm (iand (iand ,(pth 'anl side 'anl) ,(sign side)) ,(is side))))))))))
					(same `(Lsyl lcmCountPart (iand ,(both count) ,(once 'lz_wideCount 16 (λ (side) (plus (num-of (expt 2 27)) (count side))))))))
				`(iand ,same (Lsyl lcmSignPart (iand (iand (iand ,(both count) ,(both p)) ,same)
					,(once 'lz_wideSign 8 (λ (side) (plus (num-of (expt 2 28)) (plus `(sylc pMulNat ,(num-of 2) ,(count side)) (p side))))))))))
		(theorem F lcmWideSame ((N P M Q B C X Y V W class) (bound u v set)) (str same-given #" -> (N = M /\ P = Q) /\ (X = Y <-> B = C)")
			(let ((signs `(iand ,(pth 'anl 'anl 'anr 'anl) ,(pth 'anl 'anr 'anr 'anl))))
				`(iand lcmWordParts (ibid (exp ,(fst (once (pth 'anr 'anl) signs)))
					(exp (Lsyl lcmSignsIs (iand (Lsyl ,signs anl) (iand anr (Lsyl anr (Lsyl lcmWordParts anl))))))))))
		(theorem F pub lz_wideSame ((N P M Q B C X Y V W class)) (str same-given #" -> (N = M /\ P = Q) /\ (X = Y <-> B = C)") (named '(!! lcmWideSame q1 q2)))
))
