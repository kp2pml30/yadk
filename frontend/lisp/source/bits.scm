# Shifts and the ops of each bit: every 2 integers have 1 result
(define-library (frontend lisp source bits)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) assert-text def-text)
		(frontend sx text terms)
		(prefix (only (backend amd64-bootstrap proof sim signs) F) backend/amd64-bootstrap/proof/sim/signs:)
		(prefix (only (frontend lisp source facts) F) frontend/lisp/source/facts:)
		(prefix (only (frontend lisp source primitives) F) frontend/lisp/source/primitives:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/bits"))
		(import-unit F frontend/lisp/source/primitives:F)
		(import-unit F frontend/lisp/source/facts:F)
		(import-unit F backend/amd64-bootstrap/proof/sim/signs:F)
		(define (natv p) `(Lsyl indNatCv ,p))
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))
		(define two `(La1i ,(nat 2)))
		(define pow '(La1i word_powNat))
		(define zero '(La1i pZeroNat))
		(define (mul a b) `(sylc pMulNat ,a ,b))
		(define (add a b) `(sylc pAddNat ,a ,b))
		(define (name . l) (string->symbol (apply str l)))
		(define (add-theorem u name binders stmt proof)
			(put u 'decls (cons (list 'theorem name 'local (assert-text "theorem" name binders stmt) (cons proof binders)) (get u 'decls '()))))
		(define (add-def u name binders value) (put u 'decls (cons (list 'def name 'local (def-text name binders 'wff value) #false) (get u 'decls '()))))

		# -- The bits of a number: those of A from N on are those of A 2^N + R
		(theorem F lbBitC ((X Y I J class)) #"X = Y /\ I = J -> (yb_bit X I <-> yb_bit Y J)" (proof (by congr)))
		(theorem F lbRoomSum ((A P R D T class)) #"(((pNat A /\ pNat P) /\ (pNat R /\ pNat D)) /\ paLT R P) /\ T = pAdd (pAdd A P) D -> paLT (pAdd A R) T"
			(proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F lbRoom ((S P K R class)) #"((pNat S /\ pNat P) /\ (pNat K /\ pNat R)) /\ (paLT S K /\ paLT R P) -> paLT (pAdd (pMul S P) R) (pMul K P)"
			(lets ((g (up 1)) (s (fst (fst (fst g)))) (p (snd (fst (fst g)))) (r (snd (snd (fst g)))) (d (natv (fst 'anr))))
				`(!! opsUse d ,(fst 'anr) (Lsyl lbRoomSum (iand
					(iand (iand (iand ,(mul s p) ,p) (iand ,r ,(mul d p))) ,(snd (snd g)))
					,(tr `(Lsyl Tmuleq1 ,(sym (snd 'anr))) (tr `(Daddmul (Lsyl pSuccNat ,s) ,d ,p) `(Lsyl Taddeq1 (DmulS1 ,s ,p)))))))))
		(theorem F lbDiv ((X I class) (bound s set)) #"pNat X /\ pNat I -> E. s (finiteNat s /\ paRem X (pow2 I) s)"
			(mps '(!! word_remTotal s) pow '(Lsyl abw_powPos anr) 'anl))
		(theorem F lbShiftSum ((Q K P S R X A class))
			#"((((pNat Q /\ pNat K) /\ (pNat P /\ pNat S)) /\ pNat R) /\ (pAdd (pMul Q K) S = A /\ X = pAdd (pMul A P) R)) -> pAdd (pMul Q (pMul K P)) (pAdd (pMul S P) R) = X"
			(lets ((q (fst (fst (fst 'anl)))) (k (snd (fst (fst 'anl)))) (p (fst (snd (fst 'anl)))) (s (snd (snd (fst 'anl)))) (r (snd 'anl)))
				(to (tr (sym `(Daddass ,(mul q (mul k p)) ,(mul s p) ,r)) `(Lsyl Taddeq1 (Lsyl Taddeq1 ,(sym `(Dmulass ,q ,k ,p)))))
					(tr (snd 'anr) `(Lsyl Taddeq1 ,(tr `(Lsyl Tmuleq1 ,(sym (fst 'anr))) `(Daddmul ,(mul q k) ,s ,p)))))))
		(theorem F lbShift ((A N I R X class))
			#"((pNat A /\ pNat N) /\ (pNat I /\ pNat R)) /\ (paLT R (pow2 N) /\ X = pAdd (pMul A (pow2 N)) R) -> (yb_bit X (pAdd I N) <-> yb_bit A I)"
			(lets ((g (up 2)) (n (snd (fst (fst g)))) (i (fst (snd (fst g)))) (r (snd (snd (fst g)))) (s (natv (fst (at 2 1)))) (q (natv (fst 'anr)))
					(sum (mps 'word_powAdd two i n)))
				(open `(Lsyl (!! lbDiv s) (iand ,(fst (fst 'anl)) ,(fst (snd 'anl)))) (list '(s)
					(open (snd (snd 'anr)) (list '(q)
						`(bitrd
							(Lsyl abw_bitAt (iand (iand ,q ,(add (mul s pow) r))
								(iand (mpbird (Lsyl ordLtCongR ,sum) (Lsyl lbRoom (iand (iand (iand ,s ,pow) (iand ,pow ,r)) (iand ,(fst (snd (at 2 1))) ,(fst (snd g))))))
									,(tr `(Lsyl Taddeq1 (Lsyl Tmuleq2 ,sum)) `(Lsyl lbShiftSum (iand (iand (iand (iand ,q ,pow) (iand ,pow ,s)) ,r) (iand ,(snd 'anr) ,(snd (snd g)))))))))
							(bicomd (Lsyl abw_bitAt (iand (iand ,q ,s) (iand ,(fst (snd (at 2 1))) ,(snd 'anr))))))))))))
		(theorem F lbHigh ((X I class)) #"(pNat X /\ pNat I) /\ paLT X (pow2 I) -> ~ yb_bit X I"
			`(mpbird (noteqd (Lsyl abw_bitAt (iand (iand ,zero ,(fst 'anl)) (iand anr ,(tr `(Lsyl Taddeq1 (Dmul01 ,pow)) `(Dadd01 ,(fst 'anl)))))))
				(La1i (ax_mp (iani pZeroNat (Teqcom (ax_mp tru (Dmul02 ,two)))) abw_evenNot))))
		(theorem F lbLow ((X class)) #"pNat X -> (yb_bit X mz <-> paRem X u2 u1)"
			`(Lsyl abw_bitAt (iand (iand Lid ,zero) (iand (La1i (ax_mp pZeroNat abw_powPos))
				,(tr `(Dadd02 ,(mul 'Lid pow)) (tr `(Lsyl Tmuleq2 (La1i (ax_mp ,(nat 2) word_powZero))) '(Dmul12 Lid)))))))
		(theorem F lbTwice0 ((A class)) #"pNat A -> Tb0 A = pMul u2 A" (proof (by lia)))
		(theorem F lbTwice1 ((A class)) #"pNat A -> Tb1 A = ms (pMul u2 A)" (proof (by lia)))
		(theorem F lbLow0 ((A class)) #"pNat A -> ~ yb_bit (Tb0 A) mz" '(mpbird (noteqd (Lsyl lbLow Tb0Nat)) (Lsyl abw_evenNot (iand Lid lbTwice0))))
		(theorem F lbLow1 ((A class)) #"pNat A -> yb_bit (Tb1 A) mz"
			'(mpbird (Lsyl lbLow (Lsyl pSuccNat Tb0Nat)) (mpbird (Lsyl abw_remBy lbTwice1) abw_oddRem)))
		(theorem F lbPowOne () #"pow2 (ms mz) = u2"
			`(ax_mp tru ,(tr (mps 'word_powSucc two zero) (tr `(Lsyl Tmuleq1 (Lsyl word_powZero ,two)) `(Dmul11 ,two)))))
		(theorem F lbSum0 ((A class)) #"pNat A -> Tb0 A = pAdd (pMul A u2) mz" (proof (by lia)))
		(theorem F lbSum1 ((A class)) #"pNat A -> Tb1 A = pAdd (pMul A u2) u1" (proof (by lia)))
		(theorem F lbNextIs ((I class)) #"pNat I -> ms I = pAdd I (ms mz)" (proof (by lia)))
		(define (next sum r)
			`(bitrd (Lsyl lbBitC (iand ,refl (Lsyl lbNextIs anr)))
				(Lsyl lbShift (iand (iand (iand anl (La1i (pSuccNat pZeroNat))) (iand anr (La1i ,(nat r))))
					(iand (mpbird (La1i (ax_mp lbPowOne ordLtCongR)) (La1i ,(lt r 2)))
						,(tr `(Lsyl ,sum anl) '(Lsyl Taddeq1 (Lsyl Tmuleq2 (La1i (Teqcom lbPowOne))))))))))
		(theorem F lbNext0 ((A I class)) #"pNat A /\ pNat I -> (yb_bit (Tb0 A) (ms I) <-> yb_bit A I)" (next 'lbSum0 0))
		(theorem F lbNext1 ((A I class)) #"pNat A /\ pNat I -> (yb_bit (Tb1 A) (ms I) <-> yb_bit A I)" (next 'lbSum1 1))

		# -- The bits of an integer
		(theorem F lbIntC ((X Y I J class)) #"X = Y /\ I = J -> (lp_bit X I <-> lp_bit Y J)" (proof (by congr)))
		(define (inj side a b p) `(Lsyl ,side (xInjD ,(num-set a) xSetS ,(num-set b) xSetS ,p)))
		(define (none a b p) `(sylc absurd (La1i ,(ne a b)) ,(inj 'anl a b p)))
		(define (tag p) `(sylc xPairEq ,refl ,p))
		(define (same-bit p) `(Lsyl lbBitC (iand ,p ,refl)))
		(define (id p) p)
		(define (inverted p) (list 'noteqd p))
		(theorem F lbNatE ((x set) (I class)) #"lp_bit (lp_nat x) I -> yb_bit x I"
			(open 'Lid (list '(n) (cases* (snd 'anr) `(mpbird ,(same-bit (inj 'anr 8 8 (fst 'anr))) ,(snd 'anr)) (none 8 9 (fst 'anr))))))
		(theorem F lbNegE ((x set) (I class)) #"lp_bit (lp_neg x) I -> ~ yb_bit x I"
			(open 'Lid (list '(n) (cases* (snd 'anr) (none 9 8 (fst 'anr)) `(mpbird (noteqd ,(same-bit (inj 'anr 9 9 (fst 'anr)))) ,(snd 'anr))))))
		(define (made side not)
			`(!! xPut n xSetS (iand (Lsyl lit_fin (mpbird (Lsyl bNatCong anr) ,(natv (fst 'anl))))
				(,side (iand ,(tag (sym 'anr)) (mpbird ,(not (same-bit 'anr)) ,(snd 'anl)))))))
		(theorem F lbNatI ((x set) (I class)) #"finiteNat x /\ yb_bit x I -> lp_bit (lp_nat x) I" (made 'orld id))
		(theorem F lbNegI ((x set) (I class)) #"finiteNat x /\ ~ yb_bit x I -> lp_bit (lp_neg x) I" (made 'orrd inverted))
		(define (by-number e i not)
			`(!! opsUseNat x Lid (bitrd (Lsyl lbIntC (iand ,(tag (sym (snd 'anr))) ,refl))
				(bitrd (ibid (exp (Lsyl ,e anr)) (exp (Lsyl ,i (iand ,(fst (snd 'anl)) anr)))) ,(not (same-bit (snd 'anr)))))))
		(theorem F lbNat ((A I class)) #"pNat A -> (lp_bit (lp_nat A) I <-> yb_bit A I)" (by-number 'lbNatE 'lbNatI id))
		(theorem F lbNeg ((A I class)) #"pNat A -> (lp_bit (lp_neg A) I <-> ~ yb_bit A I)" (by-number 'lbNegE 'lbNegI inverted))

		# -- W is 2 Z, or 1 more if B
		(def F local lbTwice ((Z W class) (B wff) (dummy i set)) wff #"(lp_bit W mz <-> B) /\ A. i (finiteNat i -> (lp_bit W (ms i) <-> lp_bit Z i))")
		(theorem F lbTwiceC ((Z W X Y class) (B wff)) #"Z = X /\ W = Y -> (lbTwice Z W B <-> lbTwice X Y B)" (proof (by congr)))
		(theorem F lbTwiceLow ((Z W class) (B wff)) #"lbTwice Z W B -> (lp_bit W mz <-> B)" (with-dummies (d1) 'anl))
		(theorem F lbTwiceHigh ((Z W class) (B wff) (bound j set)) #"lbTwice Z W B /\ finiteNat j -> (lp_bit W (ms j) <-> lp_bit Z j)"
			`(Lmpd anr (Lsyl (!! eal j) ,(snd 'anl))))
		(theorem F lbTrue ((G P wff) (h #"G -> P")) #"G -> (P <-> T.)" '(ibid (La1i (La1i tru)) (a1d h)))
		(theorem F lbFalse ((G P wff) (h #"G -> ~ P")) #"G -> (P <-> mz = u1)" `(ibid (Lsyl absurd h) (La1i (ax_mp ,(ne 0 1) absurd))))
		(define (twice of low next not)
			`(iand ,low (!! iald i (exp (bitrd (Lsyl ,of ,(if (eq? next 'lbNext0) '(Lsyl Tb0Nat anl) '(Lsyl pSuccNat (Lsyl Tb0Nat anl))))
				(bitrd ,(not `(Lsyl ,next (iand anl ,(natv 'anr)))) (bicomd (Lsyl ,of anl))))))))
		(theorem F lbNat0 ((A class)) #"pNat A -> lbTwice (lp_nat A) (lp_nat (Tb0 A)) (mz = u1)"
			(twice 'lbNat '(lbFalse (mpbird (noteqd (Lsyl lbNat Tb0Nat)) lbLow0)) 'lbNext0 id))
		(theorem F lbNat1 ((A class)) #"pNat A -> lbTwice (lp_nat A) (lp_nat (Tb1 A)) T."
			(twice 'lbNat '(lbTrue (mpbird (Lsyl lbNat (Lsyl pSuccNat Tb0Nat)) lbLow1)) 'lbNext1 id))
		(theorem F lbNeg0 ((A class)) #"pNat A -> lbTwice (lp_neg A) (lp_neg (Tb0 A)) T."
			(twice 'lbNeg '(lbTrue (mpbird (Lsyl lbNeg Tb0Nat) lbLow0)) 'lbNext0 inverted))
		(theorem F lbNeg1 ((A class)) #"pNat A -> lbTwice (lp_neg A) (lp_neg (Tb1 A)) (mz = u1)"
			(twice 'lbNeg '(lbFalse (mpbird (noteqd (Lsyl lbNeg (Lsyl pSuccNat Tb0Nat))) (Lsyl notnot1 lbLow1))) 'lbNext1 inverted))
		# all bits of 0 and of -1
		(def F local lbAll ((X class) (B wff) (dummy i set)) wff #"A. i (finiteNat i -> (lp_bit X i <-> B))")
		(theorem F lbAllC ((X Y class) (B wff)) #"X = Y -> (lbAll X B <-> lbAll Y B)" (proof (by congr)))
		(theorem F lbNoBit ((I class)) #"pNat I -> ~ yb_bit mz I" `(Lsyl lbHigh (iand (iand ,zero Lid) abw_powPos)))
		(theorem F lbAll0 () #"lbAll (lp_nat mz) (mz = u1)"
			`(ax_mp tru (!! iald i (exp (lbFalse (mpbird (noteqd (La1i (ax_mp pZeroNat lbNat))) (Lsyl lbNoBit ,(natv 'anr))))))))
		(theorem F lbAll1 () #"lbAll (lp_neg mz) T."
			`(ax_mp tru (!! iald i (exp (lbTrue (mpbird (La1i (ax_mp pZeroNat lbNeg)) (Lsyl lbNoBit ,(natv 'anr))))))))

		# -- The integers, by their numbers
		(theorem F lbSignC ((Z A B N M class)) #"N = M -> (Z = lp_nat N /\ A = pAdd B N \/ Z = lp_neg N /\ B = pAdd A (ms N) <-> Z = lp_nat M /\ A = pAdd B M \/ Z = lp_neg M /\ B = pAdd A (ms M))"
			(proof (by congr)))
		(theorem F lbDiffI ((Z A B N class))
			#"((pNat A /\ pNat B) /\ pNat N) /\ (Z = lp_nat N /\ A = pAdd B N \/ Z = lp_neg N /\ B = pAdd A (ms N)) -> lp_diff Z A B"
			`(!! opsUseNat n ,(snd 'anl) (iand ,(fst (fst 'anl)) (Lsyl (!! iex n) (iand ,(fst 'anr) (mpbird (Lsyl lbSignC ,(snd 'anr)) ,(snd 'anl)))))))
		(theorem F lbDiffC ((Z W A B C D class)) #"Z = W /\ (A = C /\ B = D) -> (lp_diff Z A B <-> lp_diff W C D)" (proof (by congr)))
		(theorem F lbIntOf ((Z A B class)) #"lp_diff Z A B -> lp_isInt Z"
			`(!! opsUseNat a (Lsyl anl luDiffNat) (!! opsUseNat b (Lsyl anr (Lsyl luDiffNat anl))
				,(ex '(a b) `(mpbird (Lsyl lbDiffC (iand ,refl (iand ,(snd (at 2 1)) ,(snd 'anr)))) ,(up 2))))))
		(theorem F lbNatDiff ((A class)) #"pNat A -> lp_diff (lp_nat A) A mz"
			`(Lsyl lbDiffI (iand (iand (iand Lid ,zero) Lid) (orld (iand ,refl ,(sym '(Dadd01 Lid)))))))
		(theorem F lbNegDiff ((A class)) #"pNat A -> lp_diff (lp_neg A) mz (ms A)"
			`(Lsyl lbDiffI (iand (iand (iand ,zero pSuccNat) Lid) (orrd (iand ,refl ,(sym '(Dadd01 pSuccNat)))))))
		(theorem F lbNumC ((X N M class)) #"N = M -> (X = lp_nat N \/ X = lp_neg N <-> X = lp_nat M \/ X = lp_neg M)" (proof (by congr)))
		(theorem F lbIntIs ((X Y class)) #"X = Y -> (lp_isInt X <-> lp_isInt Y)" (proof (by congr)))
		(theorem F lbIntI ((A X class)) #"pNat A /\ (X = lp_nat A \/ X = lp_neg A) -> lp_isInt X"
			(let ((case (λ (l) `(mpbird (Lsyl lbIntIs anr) (Lsyl lbIntOf (Lsyl ,l ,(fst 'anl))))))) (cases* 'anr (case 'lbNatDiff) (case 'lbNegDiff))))
		(def F local lbNumber ((X class) (dummy n set)) wff #"E. n (finiteNat n /\ (X = lp_nat n \/ X = lp_neg n))")
		(theorem F lbIntE ((X class)) #"lp_isInt X -> lbNumber X"
			(open 'Lid (list '(a b) (open (snd 'anr) (list '(n) `(Lsyl (!! iex n) (iand ,(fst 'anr) ,(cases* (snd 'anr) `(orld ,(fst 'anr)) `(orrd ,(fst 'anr))))))))))

		# X is from -2^W to 2^W - 1
		(def F local lbSmall ((W X class) (dummy n set)) wff #"E. n (finiteNat n /\ (paLT n (pow2 W) /\ (X = lp_nat n \/ X = lp_neg n)))")
		(theorem F lbSmallI ((A W X class)) #"(pNat A /\ paLT A (pow2 W)) /\ (X = lp_nat A \/ X = lp_neg A) -> lbSmall W X"
			`(!! opsUseNat n ,(fst 'anl) (Lsyl (!! iex n) (iand ,(fst 'anr)
				(iand (mpbird (Lsyl word_ltCongL ,(snd 'anr)) ,(snd (fst 'anl))) (mpbird (Lsyl lbNumC ,(snd 'anr)) ,(snd 'anl)))))))
		(theorem F lbSmall0 ((X class)) #"lbSmall mz X -> X = lp_nat mz \/ X = lp_neg mz"
			(open 'Lid (list '(n) `(mpbid (Lsyl lbNumC (sylc ordLtOne ,(natv (fst 'anr)) (mpbid (La1i (ax_mp (ax_mp ,(nat 2) word_powZero) ordLtCongR)) ,(fst (snd 'anr)))))
				,(snd (snd 'anr))))))
		(theorem F lbHalfNot ((A P class)) #"(pNat A /\ pNat P) /\ ~ paLT A P -> ~ paLT (pMul u2 A) (pMul P u2) /\ ~ paLT (ms (pMul u2 A)) (pMul P u2)"
			(proof (by lia :cert (((0 2)) ((0 2))))))
		(theorem F lbHalfLt ((A P N class)) #"(pNat A /\ pNat P) /\ (paLT N (pMul P u2) /\ (N = pMul u2 A \/ N = ms (pMul u2 A))) -> paLT A P"
			(let ((case (λ (side) `(sylc absurd (Lsyl ,side (Lsyl lbHalfNot (iand ,(fst (up 2)) ,(at 2 1)))) (mpbid (Lsyl word_ltCongL anr) ,(fst (snd (up 2))))))))
				(cases* '(La1i (! em (paLT A P))) 'anr (cases* (snd (snd 'anl)) (case 'anl) (case 'anr)))))
		(def F local lbHalved ((W X class) (dummy z set)) wff #"E. z (lbSmall W z /\ (lbTwice z X T. \/ lbTwice z X (mz = u1)))")
		(theorem F lbSmallC ((W X Y class)) #"X = Y -> (lbSmall W X <-> lbSmall W Y)" (proof (by congr)))
		(theorem F lbHalf ((W X class)) #"pNat W /\ lbSmall (ms W) X -> lbHalved W X"
			(let ((case
						(λ (t of side odd)
							(lets ((na (fst (snd (up 2)))) (n= (tr 'anr (sym `(Lsyl ,(if odd 'lbTwice1 'lbTwice0) ,na)))))
								`(!! xPut z (xSetP ,(num-set t) xSetS) (iand
									(mpbird (Lsyl lbSmallC anr) (Lsyl lbSmallI (iand (iand ,(down na)
										(Lsyl lbHalfLt (iand (iand ,(down na) ,pow)
											(iand (mpbid (Lsyl ordLtCongR ,(mps 'word_powSucc two `(Lsyl anl ,(up 5)))) ,(fst (snd (at 5 1)))) ,(snd (at 5 2))))))
										(,(if (= t 8) 'orld 'orrd) ,refl))))
									(,side (mpbird (Lsyl lbTwiceC (iand anr ,(down (tr (at 2 1) (tag n=))))) (Lsyl ,of ,(down na))))))))))
				(open 'anr (list '(n) (open `(Lsyl (!! abw_half a) ,(natv (fst 'anr))) (list '(a)
					(cases* (snd (snd (at 2 1)))
						(cases* (snd (at 2 1)) (case 8 'lbNat0 'orrd #false) (case 8 'lbNat1 'orld #true))
						(cases* (snd (at 2 1)) (case 9 'lbNeg0 'orld #false) (case 9 'lbNeg1 'orrd #true)))))))))
		(def F local lbDoubled ((Z class) (B wff) (dummy w set)) wff #"E. w (lp_isInt w /\ lbTwice Z w B)")
		(define (doubled nat-of nat-odd neg-of neg-odd)
			(let ((case
						(λ (t of side odd)
							(let ((n (λ (d) (natv (fst (snd (up d)))))))
								`(!! opsUseNat m ,(if odd `(Lsyl pSuccNat (Lsyl Tb0Nat ,(n 1))) `(Lsyl Tb0Nat ,(n 1)))
									(!! xPut w (xSetP ,(num-set t) xSetS) (iand
										(Lsyl lbIntI (iand ,(natv (fst (at 2 1))) (,side anr)))
										(mpbird (Lsyl lbTwiceC (iand ,(at 3 1) ,(tr 'anr (tag (snd (at 2 1)))))) (Lsyl ,of ,(n 3))))))))))
				(open 'lbIntE (list '(n) (cases* (snd 'anr) (case 8 nat-of 'orld nat-odd) (case 9 neg-of 'orrd neg-odd))))))
		(theorem F lbDouble1 ((z set)) #"lp_isInt z -> lbDoubled z T." (doubled 'lbNat1 #true 'lbNeg0 #false))
		(theorem F lbDouble0 ((z set)) #"lp_isInt z -> lbDoubled z (mz = u1)" (doubled 'lbNat0 #false 'lbNeg1 #true))

		# -- Integers with the same bits are equal
		(theorem F lbBelowNext ((N P class)) #"(pNat N /\ pNat P) /\ paLT N P -> paLT (ms N) (pMul P u2)" (proof (by lia :cert ((0 2)))))
		(theorem F lbBelowC ((N M class)) #"N = M -> (paLT N (pow2 N) <-> paLT M (pow2 M))" (proof (by congr)))
		(theorem F lbBelow ((N class)) #"pNat N -> paLT N (pow2 N)"
			`(!! interpInd k m lbBelowC lbBelowC lbBelowC lbBelowC (ax_mp pZeroNat abw_powPos)
				(exp (mpbird (Lsyl ordLtCongR ,(mps 'word_powSucc two 'anl)) (Lsyl lbBelowNext (iand (iand anl ,pow) anr))))))
		(theorem F lbWideSum ((N M P class)) #"((pNat N /\ pNat M) /\ pNat P) /\ paLT (pAdd N M) P -> paLT N P /\ paLT M P" (proof (by lia :cert (((0 1)) ((0 1))))))
		(theorem F lbWide ((N M class)) #"pNat N /\ pNat M -> paLT N (pow2 (pAdd N M)) /\ paLT M (pow2 (pAdd N M))"
			`(Lsyl lbWideSum (iand (iand Lid ,pow) (Lsyl lbBelow (sylc pAddNat anl anr)))))
		(def F local lbSameBits ((X Y class) (dummy i set)) wff #"A. i (finiteNat i -> (lp_bit X i <-> lp_bit Y i))")
		(theorem F lbSameBitsC ((X Y Z W class)) #"X = Z /\ Y = W -> (lbSameBits X Y <-> lbSameBits Z W)" (proof (by congr)))
		(theorem F lbSameSym ((X Y class)) #"lbSameBits X Y -> lbSameBits Y X" '(!! iald i (exp (bicomd (Lmpd anr (Lsyl (!! eal i) anl))))))
		(theorem F lbNotIff ((P Q wff)) #"(~ P <-> ~ Q) -> (P <-> Q)" '(ibid (Lsyl ax_3 Lbi2) (Lsyl ax_3 Lbi1)))
		(theorem F lbApart ((n m set) (Q wff)) #"(finiteNat n /\ finiteNat m) /\ lbSameBits (lp_nat n) (lp_neg m) -> Q"
			(lets ((of (λ (side) (natv `(Lsyl ,side (Lsyl anl anl))))) (n (of 'anl)) (m (of 'anr))
					(high (λ (x side) `(Lsyl lbHigh (iand (iand ,x ,(natv (fst 'anr)))
						(mpbird (Lsyl ordLtCongR (Lsyl word_powIdx ,(snd 'anr))) (Lsyl ,side (Lsyl lbWide (iand ,n ,m)))))))))
				`(!! opsUseNat j ,(add (natv '(Lsyl anl anl)) (natv '(Lsyl anr anl)))
					(sylc absurd (mpbird (noteqd (Lsyl lbNat ,n)) ,(high n 'anl))
						(mpbird (Lmpd ,(fst 'anr) (Lsyl (!! eal j) ,(snd 'anl))) (mpbird (Lsyl lbNeg ,m) ,(high m 'anr)))))))
		(define (numbers-equal of not)
			(let ((n (natv '(Lsyl anl anl))) (m (natv '(Lsyl anr anl))))
				`(Lmpd (!! iald i (exp ,(not `(bitrd (bicomd (Lsyl ,of ,(down n))) (bitrd (Lmpd ,(fst 'anr) (Lsyl (!! eal i) ,(snd 'anl))) (Lsyl ,of ,(down m)))))))
					(Lsyl abp_bitsEq (iand (iand ,(add n m) (iand ,n ,m)) (Lsyl lbWide (iand ,n ,m)))))))
		(define (sames f) (str #"(finiteNat n /\ finiteNat m) /\ lbSameBits (" f " n) (" f " m) -> n = m"))
		(theorem F lbNatSame ((n m set)) (sames "lp_nat") (numbers-equal 'lbNat id))
		(theorem F lbNegSame ((n m set)) (sames "lp_neg") (numbers-equal 'lbNeg (λ (p) `(Lsyl lbNotIff ,p))))
		(theorem F lbIntSame ((V W class)) #"(lp_isInt V /\ lp_isInt W) /\ lbSameBits V W -> V = W"
			(lets ((v (at 2 1)) (w 'anr) (n (fst (at 4 1))) (m (fst (at 4 2))) (same `(mpbid (Lsyl lbSameBitsC (iand ,v ,w)) ,(snd (up 4))))
					(equal (λ (l) (to (tr v (tag `(Lsyl ,l (iand (iand ,n ,m) ,same)))) w))))
				(open `(Lsyl lbIntE ,(fst 'anl)) (list '(n) (open `(Lsyl lbIntE ,(snd (fst (up 1)))) (list '(m)
					(cases* (snd (at 2 1))
						(cases* (snd (at 2 1)) (equal 'lbNatSame) `(Lsyl lbApart (iand (iand ,n ,m) ,same)))
						(cases* (snd (at 2 1)) `(Lsyl lbApart (iand (iand ,m ,n) (Lsyl lbSameSym ,same))) (equal 'lbNegSame)))))))))

		# -- The 3 ops: name, a bit from those of X and Y as a text, its congruence, and as a value
		(define ops
			(list
				(list "And" (λ (x y) (str "(" x #" /\ " y ")")) (λ (p q) `(aneqd ,p ,q)) (λ (x y) (and x y)))
				(list "Or" (λ (x y) (str "(" x #" \/ " y ")")) (λ (p q) `(oreqd ,p ,q)) (λ (x y) (or x y)))
				(list "Xor" (λ (x y) (str "(~ (" x " <-> " y "))")) (λ (p q) `(noteqd (bieqd ,p ,q))) (λ (x y) (not (eq? x y))))))
		(theorem F lbNeither ((P Q wff) (hp #"~ P") (hq #"~ Q")) #"P <-> Q" '(ibii (absurd hp) (absurd hq)))
		(define (bit-proof b) (if b 'tru (ne 0 1)))
		# that B, `T.` or `mz = u1`, is what the op K makes of C and D
		(define (value-proof k c d)
			(lets ((p (bit-proof c)) (q (bit-proof d))
					(row
						(case k
							((0) (if c (if d `(iani ,p ,q) `(mt anr ,q)) `(mt anl ,p)))
							((1) (if c `(ax_mp ,p orl) (if d `(ax_mp ,q orr) `(mt (eori Lid (absurd ,q)) ,p))))
							(else
								(cond
									((and c d) `(ax_mp (ibii (La1i ,q) (La1i ,p)) notnot1))
									((or c d) (if c `(mt (mpbid Lid (La1i ,p)) ,q) `(mt (mpbird Lid (La1i ,q)) ,p)))
									(else `(ax_mp (lbNeither ,p ,q) notnot1)))))))
				(if ((cadddr (list-ref ops k)) c d) `(ibii (La1i ,row) (La1i tru)) `(lbNeither ,(ne 0 1) ,row))))

		# G -> E. X Q from P : G -> E. X R, and G /\ R -> Q
		(define (within-ex x p body) `(Lmpd ,p (!! eximd ,x (exp ,body))))
		# for the op K: `lbOP V X Y`, that it holds of 2 V + B, .. if of V, .., that it holds of 0 and -1, and that there is 1 V
		(define (add-op u k)
			(lets ((op (list-ref ops k)) (is (name "lb" (car op))) (f (cadr op)) (cong (caddr op)) (is? (cadddr op)) (n (λ (s) (name is s)))
					(value (λ (c d) `(La1i ,(value-proof k c d)))) (c (n "ToC")))
				(define (step u)
					(lets ((g (fst (fst (up 2)))) (tw (λ (i) (list-ref (list (fst g) (fst (snd g)) (snd (snd g))) i)))
							(low (λ (i) `(bitrd (Lsyl lbIntC (iand ,refl anr)) (Lsyl lbTwiceLow ,(tw i)))))
							(high (λ (i) `(bitrd (Lsyl lbIntC (iand ,refl ,(snd 'anr))) (Lsyl (!! lbTwiceHigh j) (iand ,(tw i) ,(fst 'anr)))))))
						(add-theorem u (n "Step") '((V X Y W S T class) (B C D wff))
							(str #"((lbTwice V W B /\ (lbTwice X S C /\ lbTwice Y T D)) /\ (B <-> " (f "C" "D") #")) /\ " is " V X Y -> " is " W S T")
							`(!! iald i (exp (Lmpd (Lsyl word_splitNat ,(natv 'anr)) (eord
								(exp (bitrd ,(low 0) (bitrd ,(snd (fst (up 2))) (bicomd ,(cong (low 1) (low 2))))))
								(!! opsElim j (exp (bitrd ,(high 0) (bitrd (Lmpd ,(fst 'anr) (Lsyl (!! eal j) ,(snd (up 2)))) (bicomd ,(cong (high 1) (high 2))))))))))))))
				(define (base u)
					(let ((all (λ (p) `(Lmpd anr (Lsyl (!! eal i) ,p)))))
						(add-theorem u (n "Base") '((V X Y class) (B C D wff))
							(str #"(lbAll V B /\ (lbAll X C /\ lbAll Y D)) /\ (B <-> " (f "C" "D") ") -> " is " V X Y")
							`(!! iald i (exp (bitrd ,(all (fst (fst 'anl))) (bitrd ,(snd 'anl)
								(bicomd ,(cong (all (fst (snd (fst 'anl)))) (all (snd (snd (fst 'anl)))))))))))))
				(define const (λ (b p) `(mpbird (Lsyl lbAllC ,p) (La1i ,(if b 'lbAll1 'lbAll0)))))
				(define (at-zero u)
					(let ((leaf
								(λ (c d)
									(let ((b (is? c d)))
										`(!! xPut v (xSetP ,(num-set (if b 9 8)) ,(num-set 0)) (iand (Lsyl lbIntI (iand ,zero (,(if b 'orrd 'orld) anr)))
											(Lsyl ,(n "Base") (iand (iand ,(const b 'anr) (iand ,(const c (at 3 1)) ,(const d (at 3 2)))) ,(value c d)))))))))
						(add-theorem u (n "Zero") '() (str (n "To") " mz")
							`(ax_mp tru (!! iald x (!! iald y (exp ,(cases* `(Lsyl lbSmall0 ,(fst 'anr))
								(cases* `(Lsyl lbSmall0 ,(snd (at 1 0))) (leaf #false #false) (leaf #false #true))
								(cases* `(Lsyl lbSmall0 ,(snd (at 1 0))) (leaf #true #false) (leaf #true #true))))))))))
				(define (next u)
					(let ((leaf
								(λ (c d)
									(within-ex 'w `(Lsyl ,(if (is? c d) 'lbDouble1 'lbDouble0) ,(fst (at 3 1)))
										`(iand ,(fst 'anr) (Lsyl ,(n "Step") (iand (iand (iand ,(snd 'anr) (iand ,(at 3 1) ,(at 3 2))) ,(value c d)) ,(snd (at 4 1)))))))))
						(add-theorem u (n "Next") '((m set)) (str #"pNat m /\ " (n "To") " m -> " (n "To") " (ms m)")
							`(!! iald x (!! iald y (exp
								,(open `(Lsyl lbHalf (iand ,(fst 'anl) ,(fst 'anr))) (list '(z)
									(open `(Lsyl lbHalf (iand ,(fst (up 2)) ,(snd (at 2 1)))) (list '(u)
										(open `(Lmpd (iand ,(fst (at 2 1)) ,(fst 'anr)) (Lsyl (!! eal u) (Lsyl (!! eal z) ,(snd (up 3))))) (list '(v)
											(cases* (snd (at 3 1))
												(cases* (snd (at 3 1)) (leaf #true #true) (leaf #true #false))
												(cases* (snd (at 3 1)) (leaf #false #true) (leaf #false #false)))))))))))))))
				(define (at-bound u)
					(let ((small
								(λ (side wide)
									`(Lsyl lbSmallI (iand (iand ,(natv (fst side)) (Lsyl ,wide (Lsyl lbWide (iand ,(natv (fst (at 2 1))) ,(natv (fst 'anr)))))) ,(snd side))))))
						(add-theorem u (n "Bound") '((bound x y v set)) (str #"lp_isInt x /\ lp_isInt y -> E. v (lp_isInt v /\ " is " v x y)")
							(open '(Lsyl lbIntE anl) (list '(n) (open `(Lsyl lbIntE ,(snd (up 1))) (list '(m)
								`(Lmpd (iand ,(small (at 2 1) 'anl) ,(small 'anr 'anr)) (Lsyl (!! eal y) (Lsyl (!! eal x)
									(Lsyl ,(n "Up") ,(add (natv (fst (at 2 1))) (natv (fst 'anr))))))))))))))
				(define (some u)
					(let ((int (λ (e p) `(mpbird (Lsyl lbIntIs ,e) ,p))))
						(add-theorem u (n "Some") '((x y set) (bound v set)) (str #"lp_isInt x /\ lp_isInt y -> E. v (lp_isInt v /\ " is " v x y)")
							`(!! opsUse a (La1i xSetS) (!! opsUse b (La1i xSetS)
								,(within-ex 'v `(Lsyl (!! ,(n "Bound") a b v) (iand ,(int (at 2 1) (fst (up 2))) ,(int 'anr (snd (up 2)))))
									`(iand ,(fst 'anr) (mpbid (Lsyl ,(n "C") (iand ,refl (iand ,(at 3 1) ,(at 3 2)))) ,(snd 'anr)))))))))
				(lets ((all (f "lp_bit X i" "lp_bit Y i"))
						(u (add-def u is '((V X Y class) (dummy i set)) (str "A. i (finiteNat i -> (lp_bit V i <-> " all "))")))
						(u (add-theorem u (n "C") '((V X Y W S T class)) (str #"V = W /\ (X = S /\ Y = T) -> (" is " V X Y <-> " is " W S T)") '(:steps (by congr))))
						(u (add-def u (n "To") '((W class) (dummy x y v set)) (str #"A. x A. y (lbSmall W x /\ lbSmall W y -> E. v (lp_isInt v /\ " is " v x y))")))
						(u (add-theorem u c '((W K class)) (str "W = K -> (" (n "To") " W <-> " (n "To") " K)") '(:steps (by congr))))
						(u (next (at-zero (base (step u)))))
						(u (add-theorem u (n "Up") '((W class)) (str "pNat W -> " (n "To") " W") `(!! interpInd k j ,c ,c ,c ,c ,(n "Zero") (exp ,(n "Next")))))
						(at-i (λ (side) `(Lmpd anr (Lsyl (!! eal i) (Lsyl ,side anl)))))
						(u (add-theorem u (n "Same") '((V W X Y class)) (str is #" V X Y /\ " is " W X Y -> lbSameBits V W")
							`(!! iald i (exp (bitrd ,(at-i 'anl) (bicomd ,(at-i 'anr))))))))
					(some (at-bound u)))))
		(define F (fold add-op F '(0 1 2)))

		# -- X scaled by 2^K, and R more
		(theorem F lbScaledC ((V X K R W Y L S class)) #"(V = W /\ X = Y) /\ (K = L /\ R = S) -> (lp_scaled V X K R <-> lp_scaled W Y L S)" (proof (by congr)))
		(theorem F lbScaledI ((V X K R A B class)) #"lp_diff X A B /\ lp_diff V (pAdd (pMul A (pow2 K)) R) (pMul B (pow2 K)) -> lp_scaled V X K R"
			(let ((a (snd (at 2 1))) (b (snd 'anr)))
				`(!! opsUseNat a (Lsyl anl (Lsyl luDiffNat anl)) (!! opsUseNat b (Lsyl anr (Lsyl luDiffNat (Lsyl anl anl)))
					,(ex '(a b) `(iand (mpbird (Lsyl lbDiffC (iand ,refl (iand ,a ,b))) ,(fst (up 2)))
						(mpbird (Lsyl lbDiffC (iand ,refl (iand (Lsyl Taddeq1 (Lsyl Tmuleq1 ,a)) (Lsyl Tmuleq1 ,b)))) ,(snd (up 2)))))))))
		(theorem F lbScaledInt ((V X K R class)) #"lp_scaled V X K R -> lp_isInt X /\ lp_isInt V"
			(open 'Lid (list '(a b) `(iand (Lsyl lbIntOf ,(fst 'anr)) (Lsyl lbIntOf ,(snd 'anr))))))
		(theorem F lbArrange ((E H G J R class)) #"(((pNat E /\ pNat H) /\ (pNat G /\ pNat J)) /\ pNat R) /\ pAdd E H = pAdd G J -> pAdd (pAdd E R) H = pAdd G (pAdd J R)"
			(proof (by lia :cert ((0 1)))))
		(theorem F lbGather ((E H G J R S class)) #"(((pNat E /\ pNat H) /\ (pNat G /\ pNat J)) /\ (pNat R /\ pNat S)) /\ pAdd (pAdd E R) H = pAdd G (pAdd J S) -> pAdd (pAdd E H) R = pAdd (pAdd G J) S"
			(proof (by lia :cert ((0 1)))))
		(define (nats side) `(Lsyl luDiffNat ,(fst side)))
		(define a (fst (nats (at 2 1))))
		(define b (snd (nats (at 2 1))))
		(define c (fst (nats 'anr)))
		(define d (snd (nats 'anr)))
		(define products `(iand (iand ,(mul a pow) ,(mul d pow)) (iand ,(mul b pow) ,(mul c pow))))
		(theorem F lbScaledOnce ((V W X K R class)) #"pNat R /\ (lp_scaled V X K R /\ lp_scaled W X K R) -> V = W"
			(open '(Lsyl anl anr) (list '(a b) (open (snd (snd (up 1))) (list '(c d)
				`(Lsyl luDiffFun (iand (iand ,(snd (at 2 1)) ,(snd 'anr))
					(Lsyl lbArrange (iand (iand ,products ,(fst (up 2)))
						,(tr (sym `(Daddmul ,a ,d ,pow)) (tr `(Lsyl Tmuleq1 (Lsyl lfCross (iand ,(fst (at 2 1)) ,(fst 'anr)))) `(Daddmul ,b ,c ,pow))))))))))))
		(def F local lbQuo ((Q K X class) (dummy r set)) wff #"E. r (finiteNat r /\ paLT r K /\ pAdd (pMul Q K) r = X)")
		(theorem F lbQuoI ((Q K R X class)) #"(pNat R /\ paLT R K) /\ pAdd (pMul Q K) R = X -> lbQuo Q K X"
			`(!! opsUseNat r ,(fst 'anl) (Lsyl (!! iex r) (iand (iand ,(fst 'anr) (mpbird (Lsyl word_ltCongL ,(snd 'anr)) ,(snd (fst 'anl))))
				,(tr `(Lsyl Taddeq2 ,(snd 'anr)) (snd 'anl))))))
		(theorem F lbQuoOnce ((Q T K R S class)) #"(((pNat Q /\ pNat T) /\ pNat K) /\ ((pNat R /\ paLT R K) /\ (pNat S /\ paLT S K))) /\ pAdd (pMul Q K) R = pAdd (pMul T K) S -> Q = T"
			`(!! word_quoUniqueD r s ,(snd (fst 'anl)) ,(fst (fst (fst 'anl))) ,(snd (fst (fst 'anl)))
				(Lsyl lbQuoI (iand ,(fst (snd 'anl)) anr)) (Lsyl lbQuoI (iand ,(snd (snd 'anl)) ,refl))))
		(theorem F lbScaledBack ((V W X K R S class)) #"((pNat R /\ paLT R (pow2 K)) /\ (pNat S /\ paLT S (pow2 K))) /\ (lp_scaled X V K R /\ lp_scaled X W K S) -> V = W"
			(open '(Lsyl anl anr) (list '(a b) (open (snd (snd (up 1))) (list '(c d)
				`(Lsyl luDiffFun (iand (iand ,(fst (at 2 1)) ,(fst 'anr))
					(Lsyl lbQuoOnce (iand (iand (iand (iand ,(add a d) ,(add b c)) ,pow) ,(fst (up 2)))
						,(tr `(Lsyl Taddeq1 (Daddmul ,a ,d ,pow)) (to
							`(Lsyl lbGather (iand (iand ,products (iand ,(fst (fst (fst (up 2)))) ,(fst (snd (fst (up 2))))))
								(Lsyl lfCross (iand ,(snd (at 2 1)) ,(snd 'anr)))))
							`(Lsyl Taddeq1 (Daddmul ,b ,c ,pow)))))))))))))
		(theorem F lbNegSum ((E P R S Z class)) #"(((pNat E /\ pNat P) /\ (pNat R /\ pNat S)) /\ pNat Z) /\ (pAdd (ms R) S = P /\ Z = mz) -> pAdd E P = pAdd (pAdd Z R) (ms (pAdd E S))"
			(proof (by lia :cert ((1 -1) (0 -1)))))
		(theorem F lbScaledNat((Q K R class)) #"pNat Q /\ pNat R -> lp_scaled (lp_nat (pAdd (pMul Q (pow2 K)) R)) (lp_nat Q) K R"
			(let ((n (add (mul 'anl pow) 'anr)))
				`(Lsyl lbScaledI (iand (Lsyl lbNatDiff anl) (Lsyl lbDiffI (iand (iand (iand ,n ,(mul zero pow)) ,n)
					(orld (iand ,refl ,(sym (tr `(Lsyl Taddeq1 (Dmul01 ,pow)) `(Dadd01 ,n)))))))))))
		(theorem F lbScaledNeg ((Q K R S class)) #"(pNat Q /\ (pNat R /\ pNat S)) /\ pAdd (ms R) S = pow2 K -> lp_scaled (lp_neg (pAdd (pMul Q (pow2 K)) S)) (lp_neg Q) K R"
			(lets ((q (fst 'anl)) (r (fst (snd 'anl))) (s (snd (snd 'anl))))
				`(Lsyl lbScaledI (iand (Lsyl lbNegDiff ,q) (Lsyl lbDiffI (iand (iand (iand ,(add (mul zero pow) r) ,(mul `(Lsyl pSuccNat ,q) pow)) ,(add (mul q pow) s))
					(orrd (iand ,refl ,(tr `(DmulS1 ,q ,pow)
						`(Lsyl lbNegSum (iand (iand (iand (iand ,(mul q pow) ,pow) (iand ,r ,s)) ,(mul zero pow)) (iand anr (Dmul01 ,pow)))))))))))))

		# -- The shifts
		(define ints #"((lp_isInt X /\ lp_isInt Y) /\ lp_isInt V)")
		(def F local lbLeft ((X Y V class) (dummy n set)) wff #"E. n ((finiteNat n /\ Y = lp_nat n) /\ lp_scaled V X n mz)")
		(def F local lbRight ((X Y V class) (dummy n r set)) wff #"E. n E. r ((finiteNat n /\ Y = lp_nat n) /\ (word_below (pow2 n) r /\ lp_scaled X V n r))")
		(theorem F lbLeftI ((X Y V K class)) #"(pNat K /\ Y = lp_nat K) /\ lp_scaled V X K mz -> lbLeft X Y V"
			`(!! opsUseNat n ,(fst 'anl) (Lsyl (!! iex n) (iand (iand ,(fst 'anr) ,(to (snd (fst 'anl)) (tag (snd 'anr))))
				(mpbird (Lsyl lbScaledC (iand (iand ,refl ,refl) (iand ,(snd 'anr) ,refl))) ,(snd 'anl))))))
		(theorem F lbRightI ((X Y V K R class)) #"(pNat K /\ Y = lp_nat K) /\ ((pNat R /\ paLT R (pow2 K)) /\ lp_scaled X V K R) -> lbRight X Y V"
			(let ((n (snd (at 2 1))) (r (snd 'anr)))
				`(!! opsUseNat n ,(fst 'anl) (!! opsUseNat r ,(fst (fst (snd 'anl)))
					,(ex '(n r) `(iand (iand ,(fst (at 2 1)) ,(to (snd (fst (up 2))) (tag n)))
						(iand (iand ,(fst 'anr) (mpbird (bitrd (Lsyl word_ltCongL ,r) (Lsyl ordLtCongR (Lsyl word_powIdx ,n))) ,(snd (fst (snd (up 2))))))
							(mpbird (Lsyl lbScaledC (iand (iand ,refl ,refl) (iand ,n ,r))) ,(snd (snd (up 2)))))))))))
		(define same-count (inj 'anr 8 8 (tr2 (snd (fst (at 2 1))) (snd (fst 'anr)))))
		(define (at-count p) `(mpbird (Lsyl lbScaledC (iand (iand ,refl ,refl) (iand ,same-count ,refl))) ,p))
		(theorem F lbLeftOnce ((X Y V W class)) #"lbLeft X Y V /\ lbLeft X Y W -> V = W"
			(open 'anl (list '(n) (open (snd (up 1)) (list '(m)
				`(Lsyl lbScaledOnce (iand ,zero (iand ,(snd (at 2 1)) ,(at-count (snd 'anr))))))))))
		(theorem F lbRightOnce ((X Y V W class)) #"lbRight X Y V /\ lbRight X Y W -> V = W"
			(let ((below (λ (p) (fst (snd p)))))
				(open 'anl (list '(n r) (open (snd (up 1)) (list '(m s)
					`(Lsyl lbScaledBack (iand (iand (iand ,(natv (fst (below (at 2 1)))) ,(snd (below (at 2 1))))
							(iand ,(natv (fst (below 'anr))) (mpbird (Lsyl ordLtCongR (Lsyl word_powIdx ,same-count)) ,(snd (below 'anr)))))
						(iand ,(snd (snd (at 2 1))) ,(at-count (snd (snd 'anr))))))))))))
		(define (count-int p) `(Lsyl lbIntI (iand ,(natv (fst p)) (orld ,(snd p)))))
		(theorem F lbLeftInts ((X Y V class)) (str "lbLeft X Y V -> " ints)
			(open 'Lid (list '(n) (let ((i `(Lsyl lbScaledInt ,(snd 'anr)))) `(iand (iand ,(fst i) ,(count-int (fst 'anr))) ,(snd i))))))
		(theorem F lbRightInts ((X Y V class)) (str "lbRight X Y V -> " ints)
			(open 'Lid (list '(n r) (let ((i `(Lsyl lbScaledInt ,(snd (snd 'anr))))) `(iand (iand ,(snd i) ,(count-int (fst 'anr))) ,(fst i))))))

		(theorem F lbTurn ((S D P class)) #"((pNat S /\ pNat D) /\ pNat P) /\ pAdd (ms S) D = P -> pAdd (ms D) S = P /\ paLT D P" (proof (by lia :cert (((0 1)) ((0 1))))))
		(define (int-by side p) `(Lsyl lbIntI (iand ,p (,side anr))))
		(define (scaled-as v x p) `(mpbird (Lsyl lbScaledC (iand (iand ,v ,x) (iand ,refl ,refl))) ,p))
		(define (num-at i j) (natv (fst (at i j))))
		(theorem F lbLeftSome ((x k set) (bound v set)) #"lp_isInt x /\ finiteNat k -> E. v (lp_isInt v /\ lbLeft x (lp_nat k) v)"
			(lets ((case
						(λ (t side n p)
							`(!! opsUseNat m ,n (!! xPut v (xSetP ,(num-set t) xSetS)
								(iand ,(int-by side (num-at 2 1)) (Lsyl lbLeftI (iand (iand ,(natv (snd (up 5))) ,refl)
									,(scaled-as (tr 'anr (tag (snd (at 2 1)))) (at 3 1) p)))))))))
				(open '(Lsyl lbIntE anl) (list '(n) `(!! opsUse d (Lsyl abw_powPos ,(natv (snd (up 1))))
					,(cases* (snd (at 2 1))
						(case 8 'orld (add (mul (num-at 3 1) pow) zero) `(Lsyl lbScaledNat (iand ,(num-at 5 1) ,zero)))
						(case 9 'orrd (add (mul (num-at 3 1) pow) (num-at 3 2))
							`(Lsyl lbScaledNeg (iand (iand ,(num-at 5 1) (iand ,zero ,(num-at 5 2))) ,(snd (at 5 2)))))))))))
		(theorem F lbRightSome ((x k set) (bound v set)) #"lp_isInt x /\ finiteNat k -> E. v (lp_isInt v /\ lbRight x (lp_nat k) v)"
			(lets ((right
						(λ (side d r p)
							`(iand ,(int-by side (num-at d 3)) (Lsyl lbRightI (iand (iand ,(natv (snd (up d))) ,refl)
								(iand ,r ,(scaled-as (tr (at d 4) (tag (sym (snd (at d 3))))) 'anr p)))))))
					(turn `(Lsyl lbTurn (iand (iand (iand ,(num-at 6 2) ,(num-at 6 5)) ,pow) ,(snd (at 6 5))))))
				(open '(Lsyl lbIntE anl) (list '(n) (open `(Lsyl (!! lbDiv s) (iand ,(natv (fst 'anr)) ,(natv (snd (up 1))))) (list '(s)
					(open (snd (snd 'anr)) (list '(q)
						(cases* (snd (at 3 1))
							`(!! xPut v (xSetP ,(num-set 8) xSetS)
								,(right 'orld 5 `(iand ,(num-at 5 2) ,(fst (snd (at 5 2)))) `(Lsyl lbScaledNat (iand ,(num-at 5 3) ,(num-at 5 2)))))
							`(!! opsUse d ,(fst (snd (at 4 2))) (!! xPut v (xSetP ,(num-set 9) xSetS)
								,(right 'orrd 6 `(iand ,(num-at 6 5) ,(snd turn))
									`(Lsyl lbScaledNeg (iand (iand ,(num-at 6 3) (iand ,(num-at 6 5) ,(num-at 6 2))) ,(fst turn)))))))))))))))

		(def F local lbRest ((K X V class) (dummy r set)) wff #"E. r ((pNat K /\ word_below (pow2 K) r) /\ lp_scaled X V K r)")
		(theorem F lbRightE ((k set) (X V class)) #"lbRight X (lp_nat k) V -> lbRest k X V"
			(let ((k= (inj 'anr 8 8 (snd (fst 'anr)))) (r (fst (snd 'anr))))
				(open 'Lid (list '(n r) (ex '(r) `(iand
					(iand (mpbird (Lsyl bNatCong ,k=) ,(natv (fst (fst 'anr)))) (iand ,(fst r) (mpbird (Lsyl ordLtCongR (Lsyl word_powIdx ,k=)) ,(snd r))))
					(mpbird (Lsyl lbScaledC (iand (iand ,refl ,refl) (iand ,k= ,refl))) ,(snd (snd 'anr)))))))))
		(theorem F lbRightBit ((k i set) (X V class)) #"lbRight X (lp_nat k) V /\ finiteNat i -> (lp_bit V i <-> lp_bit X (pAdd i k))"
			(lets ((g (at 4 1)) (k (fst (fst g))) (r (natv (fst (snd (fst g))))) (r< (snd (snd (fst g)))) (n (num-at 4 2)) (d (num-at 4 3)) (sum (snd (at 4 3)))
					(bits
						(λ (of rest below not made)
							`(bitrd (bitrd (Lsyl lbIntC (iand anr ,refl)) (Lsyl ,of ,n))
								(bicomd (bitrd
									(Lsyl lbIntC (iand (Lsyl lbScaledOnce (iand ,r (iand ,(snd g) ,(scaled-as refl 'anr made)))) ,refl))
									(bitrd (Lsyl ,of ,(add (mul n pow) rest))
										,(not `(Lsyl lbShift (iand (iand (iand ,n ,k) (iand ,(natv (snd (up 4))) ,rest)) (iand ,below ,refl)))))))))))
				(open '(Lsyl lbRightE anl) (list '(r) (open `(Lsyl lbIntE (Lsyl anl (Lsyl lbScaledInt ,(snd 'anr)))) (list '(n)
					`(!! opsUse d ,(snd (snd (fst (at 2 1)))) ,(cases* (snd (at 2 1))
						(bits 'lbNat r r< id `(Lsyl lbScaledNat (iand ,n ,r)))
						(bits 'lbNeg d (snd `(Lsyl lbTurn (iand (iand (iand ,r ,d) ,pow) ,sum))) inverted
							`(Lsyl lbScaledNeg (iand (iand ,n (iand ,r ,d)) ,sum)))))))))))
		(theorem F lbLeftRight ((X Y V class)) #"lbLeft X Y V -> lbRight V Y X"
			(open 'Lid (list '(n) (let ((n (natv (fst (fst 'anr)))))
				`(Lsyl lbRightI (iand (iand ,n ,(snd (fst 'anr))) (iand (iand ,zero (Lsyl abw_powPos ,n)) ,(snd 'anr))))))))

		# -- The rows of `lp_bits`, from 0 on: the number, what it says, and that V is the only one
		(define rows
			(list (list "lp_shl" "lbLeft X Y V") (list "lp_shr" "lbRight X Y V") (list "lp_band" "lbAnd V X Y") (list "lp_bior" "lbOr V X Y") (list "lp_bxor" "lbXor V X Y")))
		(define (row-text i) (let ((t (cadr (list-ref rows i)))) (if (< i 2) t (str ints #" /\ " t))))
		(define (is i) (str "N = " (car (list-ref rows i)) #" /\ " (cadr (list-ref rows i))))
		(def F local lbRows ((N X Y V class)) wff (str "(" (is 0) #" \/ " (is 1) #") \/ " ints #" /\ ((" (is 2) #" \/ " (is 3) #") \/ " (is 4) ")"))
		(theorem F lbRowsOf ((N X Y V class)) #"lp_bits N X Y V <-> lbRows N X Y V" 'Lbiid)
		# G -> Q from P : G -> `lbRows ..`: K of the row, of that the number is it, of what it says and of how many facts are behind G
		(define (by-rows p k)
			(split '((0 . 1) . bits) p
				(λ (t q d)
					(if (number? t) (k t (fst q) (snd q) d)
						(split '((2 . 3) . 4) (snd q) (λ (t p e) (k t (fst p) `(iand ,(downs e (fst q)) ,(snd p)) (+ d e))))))))
		(define (add-row u k)
			(lets ((number (str "N = " (car (list-ref rows k)))) (row (row-text k))
					(u (add-theorem u (name "lbRow" k "E") '((N X Y V class)) (str #"lbRows N X Y V /\ " number " -> " row)
						(by-rows 'anl (λ (t is q d) (if (= t k) q (not= (+ 26 t) (+ 26 k) is (snd (up d)))))))))
				(add-theorem u (name "lbRow" k "I") '((N X Y V class)) (str number #" /\ " (if (< k 2) row (str "(" row ")")) " -> lbRows N X Y V")
					(if (< k 2) `(orld ,(nth-or k 2 'Lid)) `(orrd (iand ,(fst 'anr) ,(nth-or (- k 2) 3 `(iand anl ,(snd 'anr)))))))))
		(define F (fold add-row F '(0 1 2 3 4)))
		(define (row-e k p is) `(Lsyl ,(name "lbRow" k "E") (iand (Lsyl (bi1i lbRowsOf) ,p) ,is)))
		(define (row-i k is p) `(Lsyl (bi2i lbRowsOf) (Lsyl ,(name "lbRow" k "I") (iand ,is ,p))))
		(define (of-row k s) (name (list-ref '("lbLeft" "lbRight" "lbAnd" "lbOr" "lbXor") k) s))

		(theorem F pub lp_bitsOnce ((n x y v w set)) #"lp_bits n x y v /\ lp_bits n x y w -> v = w"
			(by-rows '(Lsyl (bi1i lbRowsOf) anl)
				(λ (k is p d)
					(let ((q (row-e k (snd (up d)) is)))
						(if (< k 2) `(Lsyl ,(of-row k "Once") (iand ,p ,q))
							`(Lsyl lbIntSame (iand (iand ,(snd (fst p)) ,(snd (fst q))) (Lsyl ,(of-row k "Same") (iand ,(snd p) ,(snd q))))))))))
		(theorem F pub lp_bitsSome ((n x y set) (bound v set)) #"(lp_isInt x /\ lp_isInt y) /\ ((n = lp_band \/ n = lp_bior) \/ n = lp_bxor) -> E. v (lp_isInt v /\ lp_bits n x y v)"
			(split '((2 . 3) . 4) 'anr
				(λ (k is d)
					(within-ex 'v `(Lsyl (!! ,(of-row k "Some") v) ,(fst (up d)))
						`(iand ,(fst 'anr) ,(row-i k (down is) `(iand (iand ,(fst (up (+ d 1))) ,(fst 'anr)) ,(snd 'anr))))))))
		(theorem F pub lp_shiftSome ((n x k set) (bound v set)) #"(lp_isInt x /\ finiteNat k) /\ (n = lp_shl \/ n = lp_shr) -> E. v (lp_isInt v /\ lp_bits n x (lp_nat k) v)"
			(split '(0 . 1) 'anr
				(λ (k is d) (within-ex 'v `(Lsyl (!! ,(of-row k "Some") v) ,(fst (up d))) `(iand ,(fst 'anr) ,(row-i k (down is) (snd 'anr)))))))
		(theorem F pub lp_shiftNeg ((n x k v set)) #"n = lp_shl \/ n = lp_shr -> ~ lp_bits n x (lp_neg k) v"
			`(inotda ,(split '(0 . 1) 'anl
				(λ (k is d) (open (row-e k (snd (up d)) is) (list (if (= k 0) '(n1) '(n1 r1)) (none 9 8 (snd (fst 'anr)))))))))
		(theorem F pub lp_bitsInts ((n x y v set)) #"lp_bits n x y v -> (lp_isInt x /\ lp_isInt y) /\ lp_isInt v"
			(by-rows '(bi1i lbRowsOf) (λ (k is p d) (if (< k 2) `(Lsyl ,(of-row k "Ints") ,p) (fst p)))))
		(theorem F pub lp_shiftBack ((x y v set)) #"lp_bits lp_shl x y v -> lp_bits lp_shr v y x" (row-i 1 refl `(Lsyl lbLeftRight ,(row-e 0 'Lid refl))))
		(theorem F pub lp_shrBit ((x k v i set)) #"lp_bits lp_shr x (lp_nat k) v /\ finiteNat i -> (lp_bit v i <-> lp_bit x (pAdd i k))"
			`(Lsyl lbRightBit (iand ,(row-e 1 'anl refl) anr)))

		# -- `-1 - x`
		(def F local lbSubs ((X Y V class) (dummy a b c d set)) wff #"E. a E. b E. c E. d ((lp_diff X a b /\ lp_diff Y c d) /\ lp_diff V (pAdd a d) (pAdd b c))")
		(theorem F lbSubRow ((X Y V class)) #"lp_arith lp_sub X Y V -> lbSubs X Y V"
			(let ((other (λ (i p) `(sylc absurd (La1i ,(ne 7 i)) ,(fst p)))))
				(open 'Lid
					(list '(a b c d) (split '((((6 . 7) . 8) . 11) . 12) (snd 'anr)
						(λ (i q e) (if (= i 7) (ex '(a b c d) `(iand ,(downs e (fst 'anr)) ,(snd q))) (other i q)))))
					(list '(r) (cases* 'anr (other 9 'anr) (other 10 'anr))))))
		(theorem F lbSubsInt ((X Y V class)) #"lbSubs X Y V -> lp_isInt Y" (open 'Lid (list '(a b c d) `(Lsyl lbIntOf ,(snd (fst 'anr))))))
		(define flip-nats #"(((pNat A /\ pNat B) /\ (pNat C /\ pNat D)) /\ pNat N) /\ (pAdd A (ms mz) = pAdd B mz /\ ")
		(theorem F lbFlipSum0 ((A B C D N class)) (str flip-nats "pAdd C mz = pAdd D N) -> pAdd (pAdd A D) (ms N) = pAdd (pAdd B C) mz") (proof (by lia :cert ((1 -1) (0 1)))))
		(theorem F lbFlipSum1 ((A B C D N class)) (str flip-nats "pAdd C (ms N) = pAdd D mz) -> pAdd (pAdd A D) mz = pAdd (pAdd B C) N") (proof (by lia :cert ((1 -1) (0 1)))))
		(define (flip from to sum)
			(lets ((x (fst (fst 'anr))) (y (snd (fst 'anr))) (n (fst (snd (up 1)))))
				(open 'anl (list '(a b c d)
					`(Lsyl luDiffFun (iand (iand ,(snd 'anr) (Lsyl ,to ,n))
						(Lsyl ,sum (iand (iand (iand (Lsyl luDiffNat ,x) (Lsyl luDiffNat ,y)) ,n)
							(iand (Lsyl lfCross (iand ,x (La1i (ax_mp pZeroNat lbNegDiff))))
								(Lsyl lfCross (iand (mpbid (Lsyl lbDiffC (iand ,(snd (snd (up 1))) (iand ,refl ,refl))) ,y) (Lsyl ,from ,n))))))))))))
		(theorem F lbFlip0 ((X V N class)) #"lbSubs (lp_neg mz) X V /\ (pNat N /\ X = lp_nat N) -> V = lp_neg N" (flip 'lbNatDiff 'lbNegDiff 'lbFlipSum0))
		(theorem F lbFlip1 ((X V N class)) #"lbSubs (lp_neg mz) X V /\ (pNat N /\ X = lp_neg N) -> V = lp_nat N" (flip 'lbNegDiff 'lbNatDiff 'lbFlipSum1))
		(theorem F lbTwoNot ((P wff)) #"P <-> ~ ~ P" '(ibii notnot1 dne))
		(theorem F pub lp_notBit ((x v i set)) #"lp_arith lp_sub (lp_neg mz) x v /\ finiteNat i -> (lp_bit v i <-> ~ lp_bit x i)"
			(lets ((n (natv (fst (at 2 1)))) (subs `(Lsyl lbSubRow (Lsyl anl ,(up 2))))
					(bit (λ (e of) `(bitrd (Lsyl lbIntC (iand ,e ,refl)) (Lsyl ,of ,n)))) (v (λ (flip) `(Lsyl ,flip (iand ,subs (iand ,n anr))))))
				(open '(Lsyl lbIntE (Lsyl lbSubsInt (Lsyl lbSubRow anl))) (list '(n1) (cases* (snd 'anr)
					`(bitrd ,(bit (v 'lbFlip0) 'lbNeg) (noteqd (bicomd ,(bit 'anr 'lbNat))))
					`(bitrd ,(bit (v 'lbFlip1) 'lbNat) (bitrd (La1i lbTwoNot) (noteqd (bicomd ,(bit 'anr 'lbNeg))))))))))

		# -- Examples
		(define (pair e) `(ax_mp ,e (ax_mp mEqId xPairEq)))
		(define (closed-row k p) `(bi2i lbRowsOf (,(name "lbRow" k "I") (iani mEqId ,p))))
		(theorem F lbOneIs () #"u1 = ms mz" (proof (by lia)))
		(theorem F lbTwoIs () #"u2 = ms (ms mz)" (proof (by lia)))
		(theorem F lbTwoTwo () #"pMul u2 u2 = u4" (proof (by lia)))
		(theorem F lbPow1 () #"pow2 u1 = u2" '(Teqtr (ax_mp lbOneIs word_powIdx) lbPowOne))
		(theorem F lbPow2 () #"pow2 u2 = u4"
			`(ax_mp tru ,(tr '(La1i (ax_mp lbTwoIs word_powIdx)) (tr (mps 'word_powSucc two '(La1i (pSuccNat pZeroNat))) (tr '(Lsyl Tmuleq1 (La1i lbPowOne)) '(La1i lbTwoTwo))))))
		(theorem F lbShlIs ((P class)) #"pNat P /\ P = u4 -> Tb1 (Tb1 u2) = pAdd (pMul u2 P) u3 /\ pAdd (ms mz) u3 = P" (proof (by lia :cert (((0 -2)) ((0 -1))))))
		(theorem F lbShrIs ((P class)) #"pNat P /\ P = u2 -> Tb0 (Tb1 u1) = pAdd (pMul (Tb1 u1) P) mz /\ pAdd (ms u1) mz = P" (proof (by lia :cert (((0 -3)) ((0 -1))))))
		(define (scaled is pow q r s)
			(let ((is `(ax_mp (iani word_powNat ,pow) ,is)))
				`(mpbir (lbScaledC (iani (iani ,(pair `(anl ,is)) mEqId) (iani mEqId mEqId))) (lbScaledNeg (iani (iani ,(nat q) (iani ,(nat r) ,(nat s))) (anr ,is))))))
		(theorem F pub lp_shlMinus () #"lp_bits lp_shl (lp_neg u2) (lp_nat u2) (lp_neg (Tb1 (Tb1 u2)))"
			(closed-row 0 `(lbLeftI (iani (iani ,(nat 2) mEqId) ,(scaled 'lbShlIs 'lbPow2 2 0 3)))))
		(theorem F pub lp_shrMinus () #"lp_bits lp_shr (lp_neg (Tb0 (Tb1 u1))) (lp_nat u1) (lp_neg (Tb1 u1))"
			(closed-row 1 `(lbRightI (iani (iani ,(nat 1) mEqId) (iani (iani ,(nat 1) (mpbir (ax_mp lbPow1 ordLtCongR) ,(lt 1 2))) ,(scaled 'lbShrIs 'lbPow1 3 1 0))))))

		# the number of an integer, and its bits up to 3, with more 0 above
		(define (code z) (if (< z 0) (- -1 z) z))
		(define (low-bits n w) (if (= w 0) '() (cons (band n 1) (low-bits (>> n 1) (- w 1)))))
		(define (rest z j) (low-bits (>> (code z) j) (- 3 j)))
		(define (bits-text l) (foldr (λ (b s) (str "(Tb" b " " s ")")) "mz" l))
		(define (bits-nat l) (foldr (λ (b p) (if (= b 1) `(pSuccNat (Tb0Nat ,p)) `(Tb0Nat ,p))) 'pZeroNat l))
		(define (numeral n) (if (= n 0) "mz" (str "(Tb" (band n 1) " " (numeral (>> n 1)) ")")))
		(define (add-padded u z) (add-theorem u (name "lbPadded" (code z)) '() (str (numeral (code z)) " = " (bits-text (rest z 0))) '(:steps (by lia))))
		(define F (fold add-padded F '(-3 6 4 -1)))
		(define (example k x y v)
			(lets ((true? (λ (z j) (if (< z 0) (= (car (rest z j)) 0) (= (car (rest z j)) 1))))
					(digit (λ (z j) `(,(name (if (< z 0) "lbNeg" "lbNat") (car (rest z j))) ,(bits-nat (cdr (rest z j))))))
					(all (λ (z) (if (< z 0) 'lbAll1 'lbAll0)))
					(three (λ (f) `(iani ,(f v) (iani ,(f x) ,(f y)))))
					(padded (λ (z) (pair (name "lbPadded" (code z)))))
					(int (λ (z) `(lbIntI (iani ,(nat (code z)) ,(if (< z 0) '(ax_mp mEqId orr) '(ax_mp mEqId orl))))))
					(bits
						(let loop ((j 0))
							(if (= j 3) `(,(of-row k "Base") (iani ,(three all) ,(value-proof (- k 2) (< x 0) (< y 0))))
								`(,(of-row k "Step") (iani (iani ,(three (λ (z) (digit z j))) ,(value-proof (- k 2) (true? x j) (true? y j))) ,(loop (+ j 1))))))))
				(closed-row k `(iani (iani (iani ,(int x) ,(int y)) ,(int v)) (mpbir (,(of-row k "C") ,(three padded)) ,bits)))))
		(theorem F pub lp_bandMinus () #"lp_bits lp_band (lp_neg u2) (lp_nat (Tb0 (Tb1 u1))) (lp_nat u4)" (example 2 -3 6 4))
		(theorem F pub lp_biorMinus () #"lp_bits lp_bior (lp_neg u2) (lp_nat (Tb0 (Tb1 u1))) (lp_neg mz)" (example 3 -3 6 -1))
		(theorem F pub lp_bxorMinus () #"lp_bits lp_bxor (lp_neg u2) (lp_nat (Tb0 (Tb1 u1))) (lp_neg u4)" (example 4 -3 6 -5))))
