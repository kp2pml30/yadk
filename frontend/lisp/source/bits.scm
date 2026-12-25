# Shifts and the ops of each bit: every 2 integers have 1 result
(define-library (frontend lisp source bits)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) assert-text def-text)
		(frontend sx text terms)
		(only (logic word lia) lia-add lia-mul)
		(prefix (only (backend amd64-bootstrap proof sim signs) F) backend/amd64-bootstrap/proof/sim/signs:)
		(prefix (only (frontend lisp source facts) F) frontend/lisp/source/facts:)
		(prefix (only (frontend lisp source primitives) F) frontend/lisp/source/primitives:))
	(export F bits-literal)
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
		(theorem F lbiBitC ((X Y I J class)) #"X = Y /\ I = J -> (yb_bit X I <-> yb_bit Y J)" (proof (by congr)))
		(theorem F lbiRoomSum ((A P R D T class)) #"(((pNat A /\ pNat P) /\ (pNat R /\ pNat D)) /\ paLT R P) /\ T = pAdd (pAdd A P) D -> paLT (pAdd A R) T"
			(proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F lbiRoom ((S P K R class)) #"((pNat S /\ pNat P) /\ (pNat K /\ pNat R)) /\ (paLT S K /\ paLT R P) -> paLT (pAdd (pMul S P) R) (pMul K P)"
			(lets ((g (up 1)) (s (fst (fst (fst g)))) (p (snd (fst (fst g)))) (r (snd (snd (fst g)))) (d (natv (fst 'anr))))
				`(!! opsUse d ,(fst 'anr) (Lsyl lbiRoomSum (iand
					(iand (iand (iand ,(mul s p) ,p) (iand ,r ,(mul d p))) ,(snd (snd g)))
					,(tr `(Lsyl Tmuleq1 ,(sym (snd 'anr))) (tr `(Daddmul (Lsyl pSuccNat ,s) ,d ,p) `(Lsyl Taddeq1 (DmulS1 ,s ,p)))))))))
		(theorem F lbiDiv ((X I class) (bound s set)) #"pNat X /\ pNat I -> E. s (finiteNat s /\ paRem X (pow2 I) s)"
			(mps '(!! word_remTotal s) pow '(Lsyl abw_powPos anr) 'anl))
		(theorem F lbiShiftSum ((Q K P S R X A class))
			#"((((pNat Q /\ pNat K) /\ (pNat P /\ pNat S)) /\ pNat R) /\ (pAdd (pMul Q K) S = A /\ X = pAdd (pMul A P) R)) -> pAdd (pMul Q (pMul K P)) (pAdd (pMul S P) R) = X"
			(lets ((q (fst (fst (fst 'anl)))) (k (snd (fst (fst 'anl)))) (p (fst (snd (fst 'anl)))) (s (snd (snd (fst 'anl)))) (r (snd 'anl)))
				(to (tr (sym `(Daddass ,(mul q (mul k p)) ,(mul s p) ,r)) `(Lsyl Taddeq1 (Lsyl Taddeq1 ,(sym `(Dmulass ,q ,k ,p)))))
					(tr (snd 'anr) `(Lsyl Taddeq1 ,(tr `(Lsyl Tmuleq1 ,(sym (fst 'anr))) `(Daddmul ,(mul q k) ,s ,p)))))))
		(theorem F lbiShift ((A N I R X class))
			#"((pNat A /\ pNat N) /\ (pNat I /\ pNat R)) /\ (paLT R (pow2 N) /\ X = pAdd (pMul A (pow2 N)) R) -> (yb_bit X (pAdd I N) <-> yb_bit A I)"
			(lets ((g (up 2)) (n (snd (fst (fst g)))) (i (fst (snd (fst g)))) (r (snd (snd (fst g)))) (s (natv (fst (at 2 1)))) (q (natv (fst 'anr)))
					(sum (mps 'word_powAdd two i n)))
				(open `(Lsyl (!! lbiDiv s) (iand ,(fst (fst 'anl)) ,(fst (snd 'anl)))) (list '(s)
					(open (snd (snd 'anr)) (list '(q)
						`(bitrd
							(Lsyl abw_bitAt (iand (iand ,q ,(add (mul s pow) r))
								(iand (mpbird (Lsyl ordLtCongR ,sum) (Lsyl lbiRoom (iand (iand (iand ,s ,pow) (iand ,pow ,r)) (iand ,(fst (snd (at 2 1))) ,(fst (snd g))))))
									,(tr `(Lsyl Taddeq1 (Lsyl Tmuleq2 ,sum)) `(Lsyl lbiShiftSum (iand (iand (iand (iand ,q ,pow) (iand ,pow ,s)) ,r) (iand ,(snd 'anr) ,(snd (snd g)))))))))
							(bicomd (Lsyl abw_bitAt (iand (iand ,q ,s) (iand ,(fst (snd (at 2 1))) ,(snd 'anr))))))))))))
		(theorem F lbiHigh ((X I class)) #"(pNat X /\ pNat I) /\ paLT X (pow2 I) -> ~ yb_bit X I"
			`(mpbird (noteqd (Lsyl abw_bitAt (iand (iand ,zero ,(fst 'anl)) (iand anr ,(tr `(Lsyl Taddeq1 (Dmul01 ,pow)) `(Dadd01 ,(fst 'anl)))))))
				(La1i (ax_mp (iani pZeroNat (Teqcom (ax_mp tru (Dmul02 ,two)))) abw_evenNot))))
		(theorem F lbiLow ((X class)) #"pNat X -> (yb_bit X mz <-> paRem X u2 u1)"
			`(Lsyl abw_bitAt (iand (iand Lid ,zero) (iand (La1i (ax_mp pZeroNat abw_powPos))
				,(tr `(Dadd02 ,(mul 'Lid pow)) (tr `(Lsyl Tmuleq2 (La1i (ax_mp ,(nat 2) word_powZero))) '(Dmul12 Lid)))))))
		(theorem F lbiTwice0 ((A class)) #"pNat A -> Tb0 A = pMul u2 A" (proof (by lia)))
		(theorem F lbiTwice1 ((A class)) #"pNat A -> Tb1 A = ms (pMul u2 A)" (proof (by lia)))
		(theorem F lbiLow0 ((A class)) #"pNat A -> ~ yb_bit (Tb0 A) mz" '(mpbird (noteqd (Lsyl lbiLow Tb0Nat)) (Lsyl abw_evenNot (iand Lid lbiTwice0))))
		(theorem F lbiLow1 ((A class)) #"pNat A -> yb_bit (Tb1 A) mz"
			'(mpbird (Lsyl lbiLow (Lsyl pSuccNat Tb0Nat)) (mpbird (Lsyl abw_remBy lbiTwice1) abw_oddRem)))
		(theorem F lbiPowOne () #"pow2 (ms mz) = u2"
			`(ax_mp tru ,(tr (mps 'word_powSucc two zero) (tr `(Lsyl Tmuleq1 (Lsyl word_powZero ,two)) `(Dmul11 ,two)))))
		(theorem F lbiSum0 ((A class)) #"pNat A -> Tb0 A = pAdd (pMul A u2) mz" (proof (by lia)))
		(theorem F lbiSum1 ((A class)) #"pNat A -> Tb1 A = pAdd (pMul A u2) u1" (proof (by lia)))
		(theorem F lbiNextIs ((I class)) #"pNat I -> ms I = pAdd I (ms mz)" (proof (by lia)))
		(define (next sum r)
			`(bitrd (Lsyl lbiBitC (iand ,refl (Lsyl lbiNextIs anr)))
				(Lsyl lbiShift (iand (iand (iand anl (La1i (pSuccNat pZeroNat))) (iand anr (La1i ,(nat r))))
					(iand (mpbird (La1i (ax_mp lbiPowOne ordLtCongR)) (La1i ,(lt r 2)))
						,(tr `(Lsyl ,sum anl) '(Lsyl Taddeq1 (Lsyl Tmuleq2 (La1i (Teqcom lbiPowOne))))))))))
		(theorem F lbiNext0 ((A I class)) #"pNat A /\ pNat I -> (yb_bit (Tb0 A) (ms I) <-> yb_bit A I)" (next 'lbiSum0 0))
		(theorem F lbiNext1 ((A I class)) #"pNat A /\ pNat I -> (yb_bit (Tb1 A) (ms I) <-> yb_bit A I)" (next 'lbiSum1 1))

		# -- The bits of an integer
		(theorem F lbiIntC ((X Y I J class)) #"X = Y /\ I = J -> (lp_bit X I <-> lp_bit Y J)" (proof (by congr)))
		(define (inj side a b p) `(Lsyl ,side (xInjD ,(num-set a) xSetS ,(num-set b) xSetS ,p)))
		(define (none a b p) `(sylc absurd (La1i ,(ne a b)) ,(inj 'anl a b p)))
		(define (tag p) `(sylc xPairEq ,refl ,p))
		(define (same-bit p) `(Lsyl lbiBitC (iand ,p ,refl)))
		(define (id p) p)
		(define (inverted p) (list 'noteqd p))
		(theorem F lbiNatE ((x set) (I class)) #"lp_bit (lp_nat x) I -> yb_bit x I"
			(open 'Lid (list '(n) (cases* (snd 'anr) `(mpbird ,(same-bit (inj 'anr 8 8 (fst 'anr))) ,(snd 'anr)) (none 8 9 (fst 'anr))))))
		(theorem F lbiNegE ((x set) (I class)) #"lp_bit (lp_neg x) I -> ~ yb_bit x I"
			(open 'Lid (list '(n) (cases* (snd 'anr) (none 9 8 (fst 'anr)) `(mpbird (noteqd ,(same-bit (inj 'anr 9 9 (fst 'anr)))) ,(snd 'anr))))))
		(define (made side not)
			`(!! xPut n xSetS (iand (Lsyl lit_fin (mpbird (Lsyl bNatCong anr) ,(natv (fst 'anl))))
				(,side (iand ,(tag (sym 'anr)) (mpbird ,(not (same-bit 'anr)) ,(snd 'anl)))))))
		(theorem F lbiNatI ((x set) (I class)) #"finiteNat x /\ yb_bit x I -> lp_bit (lp_nat x) I" (made 'orld id))
		(theorem F lbiNegI ((x set) (I class)) #"finiteNat x /\ ~ yb_bit x I -> lp_bit (lp_neg x) I" (made 'orrd inverted))
		(define (by-number e i not)
			`(!! opsUseNat x Lid (bitrd (Lsyl lbiIntC (iand ,(tag (sym (snd 'anr))) ,refl))
				(bitrd (ibid (exp (Lsyl ,e anr)) (exp (Lsyl ,i (iand ,(fst (snd 'anl)) anr)))) ,(not (same-bit (snd 'anr)))))))
		(theorem F lbiNat ((A I class)) #"pNat A -> (lp_bit (lp_nat A) I <-> yb_bit A I)" (by-number 'lbiNatE 'lbiNatI id))
		(theorem F lbiNeg ((A I class)) #"pNat A -> (lp_bit (lp_neg A) I <-> ~ yb_bit A I)" (by-number 'lbiNegE 'lbiNegI inverted))

		# -- W is 2 Z, or 1 more if B
		(def F local lbiTwice ((Z W class) (B wff) (dummy i set)) wff #"(lp_bit W mz <-> B) /\ A. i (finiteNat i -> (lp_bit W (ms i) <-> lp_bit Z i))")
		(theorem F lbiTwiceC ((Z W X Y class) (B wff)) #"Z = X /\ W = Y -> (lbiTwice Z W B <-> lbiTwice X Y B)" (proof (by congr)))
		(theorem F lbiTwiceLow ((Z W class) (B wff)) #"lbiTwice Z W B -> (lp_bit W mz <-> B)" (with-dummies (d1) 'anl))
		(theorem F lbiTwiceHigh ((Z W class) (B wff) (bound j set)) #"lbiTwice Z W B /\ finiteNat j -> (lp_bit W (ms j) <-> lp_bit Z j)"
			`(Lmpd anr (Lsyl (!! eal j) ,(snd 'anl))))
		(theorem F lbiTrue ((G P wff) (h #"G -> P")) #"G -> (P <-> T.)" '(ibid (La1i (La1i tru)) (a1d h)))
		(theorem F lbiFalse ((G P wff) (h #"G -> ~ P")) #"G -> (P <-> mz = u1)" `(ibid (Lsyl absurd h) (La1i (ax_mp ,(ne 0 1) absurd))))
		(define (twice of low next not)
			`(iand ,low (!! iald i (exp (bitrd (Lsyl ,of ,(if (eq? next 'lbiNext0) '(Lsyl Tb0Nat anl) '(Lsyl pSuccNat (Lsyl Tb0Nat anl))))
				(bitrd ,(not `(Lsyl ,next (iand anl ,(natv 'anr)))) (bicomd (Lsyl ,of anl))))))))
		(theorem F lbiNat0 ((A class)) #"pNat A -> lbiTwice (lp_nat A) (lp_nat (Tb0 A)) (mz = u1)"
			(twice 'lbiNat '(lbiFalse (mpbird (noteqd (Lsyl lbiNat Tb0Nat)) lbiLow0)) 'lbiNext0 id))
		(theorem F lbiNat1 ((A class)) #"pNat A -> lbiTwice (lp_nat A) (lp_nat (Tb1 A)) T."
			(twice 'lbiNat '(lbiTrue (mpbird (Lsyl lbiNat (Lsyl pSuccNat Tb0Nat)) lbiLow1)) 'lbiNext1 id))
		(theorem F lbiNeg0 ((A class)) #"pNat A -> lbiTwice (lp_neg A) (lp_neg (Tb0 A)) T."
			(twice 'lbiNeg '(lbiTrue (mpbird (Lsyl lbiNeg Tb0Nat) lbiLow0)) 'lbiNext0 inverted))
		(theorem F lbiNeg1 ((A class)) #"pNat A -> lbiTwice (lp_neg A) (lp_neg (Tb1 A)) (mz = u1)"
			(twice 'lbiNeg '(lbiFalse (mpbird (noteqd (Lsyl lbiNeg (Lsyl pSuccNat Tb0Nat))) (Lsyl notnot1 lbiLow1))) 'lbiNext1 inverted))
		# all bits of 0 and of -1
		(def F local lbiAll ((X class) (B wff) (dummy i set)) wff #"A. i (finiteNat i -> (lp_bit X i <-> B))")
		(theorem F lbiAllC ((X Y class) (B wff)) #"X = Y -> (lbiAll X B <-> lbiAll Y B)" (proof (by congr)))
		(theorem F lbiNoBit ((I class)) #"pNat I -> ~ yb_bit mz I" `(Lsyl lbiHigh (iand (iand ,zero Lid) abw_powPos)))
		(theorem F lbiAll0 () #"lbiAll (lp_nat mz) (mz = u1)"
			`(ax_mp tru (!! iald i (exp (lbiFalse (mpbird (noteqd (La1i (ax_mp pZeroNat lbiNat))) (Lsyl lbiNoBit ,(natv 'anr))))))))
		(theorem F lbiAll1 () #"lbiAll (lp_neg mz) T."
			`(ax_mp tru (!! iald i (exp (lbiTrue (mpbird (La1i (ax_mp pZeroNat lbiNeg)) (Lsyl lbiNoBit ,(natv 'anr))))))))

		# -- The integers, by their numbers
		(theorem F lbiSignC ((Z A B N M class)) #"N = M -> (Z = lp_nat N /\ A = pAdd B N \/ Z = lp_neg N /\ B = pAdd A (ms N) <-> Z = lp_nat M /\ A = pAdd B M \/ Z = lp_neg M /\ B = pAdd A (ms M))"
			(proof (by congr)))
		(theorem F lbiDiffI ((Z A B N class))
			#"((pNat A /\ pNat B) /\ pNat N) /\ (Z = lp_nat N /\ A = pAdd B N \/ Z = lp_neg N /\ B = pAdd A (ms N)) -> lp_diff Z A B"
			`(!! opsUseNat n ,(snd 'anl) (iand ,(fst (fst 'anl)) (Lsyl (!! iex n) (iand ,(fst 'anr) (mpbird (Lsyl lbiSignC ,(snd 'anr)) ,(snd 'anl)))))))
		(theorem F lbiDiffC ((Z W A B C D class)) #"Z = W /\ (A = C /\ B = D) -> (lp_diff Z A B <-> lp_diff W C D)" (proof (by congr)))
		(theorem F lbiIntOf ((Z A B class)) #"lp_diff Z A B -> lp_isInt Z"
			`(!! opsUseNat a (Lsyl anl luDiffNat) (!! opsUseNat b (Lsyl anr (Lsyl luDiffNat anl))
				,(ex '(a b) `(mpbird (Lsyl lbiDiffC (iand ,refl (iand ,(snd (at 2 1)) ,(snd 'anr)))) ,(up 2))))))
		(theorem F lbiNatDiff ((A class)) #"pNat A -> lp_diff (lp_nat A) A mz"
			`(Lsyl lbiDiffI (iand (iand (iand Lid ,zero) Lid) (orld (iand ,refl ,(sym '(Dadd01 Lid)))))))
		(theorem F lbiNegDiff ((A class)) #"pNat A -> lp_diff (lp_neg A) mz (ms A)"
			`(Lsyl lbiDiffI (iand (iand (iand ,zero pSuccNat) Lid) (orrd (iand ,refl ,(sym '(Dadd01 pSuccNat)))))))
		(theorem F lbiNumC ((X N M class)) #"N = M -> (X = lp_nat N \/ X = lp_neg N <-> X = lp_nat M \/ X = lp_neg M)" (proof (by congr)))
		(theorem F lbiIntIs ((X Y class)) #"X = Y -> (lp_isInt X <-> lp_isInt Y)" (proof (by congr)))
		(theorem F lbiIntI ((A X class)) #"pNat A /\ (X = lp_nat A \/ X = lp_neg A) -> lp_isInt X"
			(let ((case (λ (l) `(mpbird (Lsyl lbiIntIs anr) (Lsyl lbiIntOf (Lsyl ,l ,(fst 'anl))))))) (cases* 'anr (case 'lbiNatDiff) (case 'lbiNegDiff))))
		(def F local lbiNumber ((X class) (dummy n set)) wff #"E. n (finiteNat n /\ (X = lp_nat n \/ X = lp_neg n))")
		(theorem F lbiIntE ((X class)) #"lp_isInt X -> lbiNumber X"
			(open 'Lid (list '(a b) (open (snd 'anr) (list '(n) `(Lsyl (!! iex n) (iand ,(fst 'anr) ,(cases* (snd 'anr) `(orld ,(fst 'anr)) `(orrd ,(fst 'anr))))))))))

		# X is from -2^W to 2^W - 1
		(def F local lbiSmall ((W X class) (dummy n set)) wff #"E. n (finiteNat n /\ (paLT n (pow2 W) /\ (X = lp_nat n \/ X = lp_neg n)))")
		(theorem F lbiSmallI ((A W X class)) #"(pNat A /\ paLT A (pow2 W)) /\ (X = lp_nat A \/ X = lp_neg A) -> lbiSmall W X"
			`(!! opsUseNat n ,(fst 'anl) (Lsyl (!! iex n) (iand ,(fst 'anr)
				(iand (mpbird (Lsyl word_ltCongL ,(snd 'anr)) ,(snd (fst 'anl))) (mpbird (Lsyl lbiNumC ,(snd 'anr)) ,(snd 'anl)))))))
		(theorem F lbiSmall0 ((X class)) #"lbiSmall mz X -> X = lp_nat mz \/ X = lp_neg mz"
			(open 'Lid (list '(n) `(mpbid (Lsyl lbiNumC (sylc ordLtOne ,(natv (fst 'anr)) (mpbid (La1i (ax_mp (ax_mp ,(nat 2) word_powZero) ordLtCongR)) ,(fst (snd 'anr)))))
				,(snd (snd 'anr))))))
		(theorem F lbiHalfNot ((A P class)) #"(pNat A /\ pNat P) /\ ~ paLT A P -> ~ paLT (pMul u2 A) (pMul P u2) /\ ~ paLT (ms (pMul u2 A)) (pMul P u2)"
			(proof (by lia :cert (((0 2)) ((0 2))))))
		(theorem F lbiHalfLt ((A P N class)) #"(pNat A /\ pNat P) /\ (paLT N (pMul P u2) /\ (N = pMul u2 A \/ N = ms (pMul u2 A))) -> paLT A P"
			(let ((case (λ (side) `(sylc absurd (Lsyl ,side (Lsyl lbiHalfNot (iand ,(fst (up 2)) ,(at 2 1)))) (mpbid (Lsyl word_ltCongL anr) ,(fst (snd (up 2))))))))
				(cases* '(La1i (! em (paLT A P))) 'anr (cases* (snd (snd 'anl)) (case 'anl) (case 'anr)))))
		(def F local lbiHalved ((W X class) (dummy z set)) wff #"E. z (lbiSmall W z /\ (lbiTwice z X T. \/ lbiTwice z X (mz = u1)))")
		(theorem F lbiSmallC ((W X Y class)) #"X = Y -> (lbiSmall W X <-> lbiSmall W Y)" (proof (by congr)))
		(theorem F lbiHalf ((W X class)) #"pNat W /\ lbiSmall (ms W) X -> lbiHalved W X"
			(let ((case
						(λ (t of side odd)
							(lets ((na (fst (snd (up 2)))) (n= (tr 'anr (sym `(Lsyl ,(if odd 'lbiTwice1 'lbiTwice0) ,na)))))
								`(!! xPut z (xSetP ,(num-set t) xSetS) (iand
									(mpbird (Lsyl lbiSmallC anr) (Lsyl lbiSmallI (iand (iand ,(down na)
										(Lsyl lbiHalfLt (iand (iand ,(down na) ,pow)
											(iand (mpbid (Lsyl ordLtCongR ,(mps 'word_powSucc two `(Lsyl anl ,(up 5)))) ,(fst (snd (at 5 1)))) ,(snd (at 5 2))))))
										(,(if (= t 8) 'orld 'orrd) ,refl))))
									(,side (mpbird (Lsyl lbiTwiceC (iand anr ,(down (tr (at 2 1) (tag n=))))) (Lsyl ,of ,(down na))))))))))
				(open 'anr (list '(n) (open `(Lsyl (!! abw_half a) ,(natv (fst 'anr))) (list '(a)
					(cases* (snd (snd (at 2 1)))
						(cases* (snd (at 2 1)) (case 8 'lbiNat0 'orrd #false) (case 8 'lbiNat1 'orld #true))
						(cases* (snd (at 2 1)) (case 9 'lbiNeg0 'orld #false) (case 9 'lbiNeg1 'orrd #true)))))))))
		(def F local lbiDoubled ((Z class) (B wff) (dummy w set)) wff #"E. w (lp_isInt w /\ lbiTwice Z w B)")
		(define (doubled nat-of nat-odd neg-of neg-odd)
			(let ((case
						(λ (t of side odd)
							(let ((n (λ (d) (natv (fst (snd (up d)))))))
								`(!! opsUseNat m ,(if odd `(Lsyl pSuccNat (Lsyl Tb0Nat ,(n 1))) `(Lsyl Tb0Nat ,(n 1)))
									(!! xPut w (xSetP ,(num-set t) xSetS) (iand
										(Lsyl lbiIntI (iand ,(natv (fst (at 2 1))) (,side anr)))
										(mpbird (Lsyl lbiTwiceC (iand ,(at 3 1) ,(tr 'anr (tag (snd (at 2 1)))))) (Lsyl ,of ,(n 3))))))))))
				(open 'lbiIntE (list '(n) (cases* (snd 'anr) (case 8 nat-of 'orld nat-odd) (case 9 neg-of 'orrd neg-odd))))))
		(theorem F lbiDouble1 ((z set)) #"lp_isInt z -> lbiDoubled z T." (doubled 'lbiNat1 #true 'lbiNeg0 #false))
		(theorem F lbiDouble0 ((z set)) #"lp_isInt z -> lbiDoubled z (mz = u1)" (doubled 'lbiNat0 #false 'lbiNeg1 #true))

		# -- Integers with the same bits are equal
		(theorem F lbiBelowNext ((N P class)) #"(pNat N /\ pNat P) /\ paLT N P -> paLT (ms N) (pMul P u2)" (proof (by lia :cert ((0 2)))))
		(theorem F lbiBelowC ((N M class)) #"N = M -> (paLT N (pow2 N) <-> paLT M (pow2 M))" (proof (by congr)))
		(theorem F lbiBelow ((N class)) #"pNat N -> paLT N (pow2 N)"
			`(!! interpInd k m lbiBelowC lbiBelowC lbiBelowC lbiBelowC (ax_mp pZeroNat abw_powPos)
				(exp (mpbird (Lsyl ordLtCongR ,(mps 'word_powSucc two 'anl)) (Lsyl lbiBelowNext (iand (iand anl ,pow) anr))))))
		(theorem F lbiWideSum ((N M P class)) #"((pNat N /\ pNat M) /\ pNat P) /\ paLT (pAdd N M) P -> paLT N P /\ paLT M P" (proof (by lia :cert (((0 1)) ((0 1))))))
		(theorem F lbiWide ((N M class)) #"pNat N /\ pNat M -> paLT N (pow2 (pAdd N M)) /\ paLT M (pow2 (pAdd N M))"
			`(Lsyl lbiWideSum (iand (iand Lid ,pow) (Lsyl lbiBelow (sylc pAddNat anl anr)))))
		(def F local lbiSameBits ((X Y class) (dummy i set)) wff #"A. i (finiteNat i -> (lp_bit X i <-> lp_bit Y i))")
		(theorem F lbiSameBitsC ((X Y Z W class)) #"X = Z /\ Y = W -> (lbiSameBits X Y <-> lbiSameBits Z W)" (proof (by congr)))
		(theorem F lbiSameSym ((X Y class)) #"lbiSameBits X Y -> lbiSameBits Y X" '(!! iald i (exp (bicomd (Lmpd anr (Lsyl (!! eal i) anl))))))
		(theorem F lbiNotIff ((P Q wff)) #"(~ P <-> ~ Q) -> (P <-> Q)" '(ibid (Lsyl ax_3 Lbi2) (Lsyl ax_3 Lbi1)))
		(theorem F lbiApart ((n m set) (Q wff)) #"(finiteNat n /\ finiteNat m) /\ lbiSameBits (lp_nat n) (lp_neg m) -> Q"
			(lets ((of (λ (side) (natv `(Lsyl ,side (Lsyl anl anl))))) (n (of 'anl)) (m (of 'anr))
					(high (λ (x side) `(Lsyl lbiHigh (iand (iand ,x ,(natv (fst 'anr)))
						(mpbird (Lsyl ordLtCongR (Lsyl word_powIdx ,(snd 'anr))) (Lsyl ,side (Lsyl lbiWide (iand ,n ,m)))))))))
				`(!! opsUseNat j ,(add (natv '(Lsyl anl anl)) (natv '(Lsyl anr anl)))
					(sylc absurd (mpbird (noteqd (Lsyl lbiNat ,n)) ,(high n 'anl))
						(mpbird (Lmpd ,(fst 'anr) (Lsyl (!! eal j) ,(snd 'anl))) (mpbird (Lsyl lbiNeg ,m) ,(high m 'anr)))))))
		(define (numbers-equal of not)
			(let ((n (natv '(Lsyl anl anl))) (m (natv '(Lsyl anr anl))))
				`(Lmpd (!! iald i (exp ,(not `(bitrd (bicomd (Lsyl ,of ,(down n))) (bitrd (Lmpd ,(fst 'anr) (Lsyl (!! eal i) ,(snd 'anl))) (Lsyl ,of ,(down m)))))))
					(Lsyl abp_bitsEq (iand (iand ,(add n m) (iand ,n ,m)) (Lsyl lbiWide (iand ,n ,m)))))))
		(define (sames f) (str #"(finiteNat n /\ finiteNat m) /\ lbiSameBits (" f " n) (" f " m) -> n = m"))
		(theorem F lbiNatSame ((n m set)) (sames "lp_nat") (numbers-equal 'lbiNat id))
		(theorem F lbiNegSame ((n m set)) (sames "lp_neg") (numbers-equal 'lbiNeg (λ (p) `(Lsyl lbiNotIff ,p))))
		(theorem F lbiIntSame ((V W class)) #"(lp_isInt V /\ lp_isInt W) /\ lbiSameBits V W -> V = W"
			(lets ((v (at 2 1)) (w 'anr) (n (fst (at 4 1))) (m (fst (at 4 2))) (same `(mpbid (Lsyl lbiSameBitsC (iand ,v ,w)) ,(snd (up 4))))
					(equal (λ (l) (to (tr v (tag `(Lsyl ,l (iand (iand ,n ,m) ,same)))) w))))
				(open `(Lsyl lbiIntE ,(fst 'anl)) (list '(n) (open `(Lsyl lbiIntE ,(snd (fst (up 1)))) (list '(m)
					(cases* (snd (at 2 1))
						(cases* (snd (at 2 1)) (equal 'lbiNatSame) `(Lsyl lbiApart (iand (iand ,n ,m) ,same)))
						(cases* (snd (at 2 1)) `(Lsyl lbiApart (iand (iand ,m ,n) (Lsyl lbiSameSym ,same))) (equal 'lbiNegSame)))))))))

		# -- The 3 ops: name, a bit from those of X and Y as a text, its congruence, and as a value
		(define ops
			(list
				(list "And" (λ (x y) (str "(" x #" /\ " y ")")) (λ (p q) `(aneqd ,p ,q)) (λ (x y) (and x y)))
				(list "Or" (λ (x y) (str "(" x #" \/ " y ")")) (λ (p q) `(oreqd ,p ,q)) (λ (x y) (or x y)))
				(list "Xor" (λ (x y) (str "(~ (" x " <-> " y "))")) (λ (p q) `(noteqd (bieqd ,p ,q))) (λ (x y) (not (eq? x y))))))
		(theorem F lbiNeither ((P Q wff) (hp #"~ P") (hq #"~ Q")) #"P <-> Q" '(ibii (absurd hp) (absurd hq)))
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
									(else `(ax_mp (lbiNeither ,p ,q) notnot1)))))))
				(if ((cadddr (list-ref ops k)) c d) `(ibii (La1i ,row) (La1i tru)) `(lbiNeither ,(ne 0 1) ,row))))

		# G -> E. X Q from P : G -> E. X R, and G /\ R -> Q
		(define (within-ex x p body) `(Lmpd ,p (!! eximd ,x (exp ,body))))
		# for the op K: `lbiOP V X Y`, that it holds of 2 V + B, .. if of V, .., that it holds of 0 and -1, and that there is 1 V
		(define (add-op u k)
			(lets ((op (list-ref ops k)) (is (name "lbi" (car op))) (f (cadr op)) (cong (caddr op)) (is? (cadddr op)) (n (λ (s) (name is s)))
					(value (λ (c d) `(La1i ,(value-proof k c d)))) (c (n "ToC")))
				(define (step u)
					(lets ((g (fst (fst (up 2)))) (tw (λ (i) (list-ref (list (fst g) (fst (snd g)) (snd (snd g))) i)))
							(low (λ (i) `(bitrd (Lsyl lbiIntC (iand ,refl anr)) (Lsyl lbiTwiceLow ,(tw i)))))
							(high (λ (i) `(bitrd (Lsyl lbiIntC (iand ,refl ,(snd 'anr))) (Lsyl (!! lbiTwiceHigh j) (iand ,(tw i) ,(fst 'anr)))))))
						(add-theorem u (n "Step") '((V X Y W S T class) (B C D wff))
							(str #"((lbiTwice V W B /\ (lbiTwice X S C /\ lbiTwice Y T D)) /\ (B <-> " (f "C" "D") #")) /\ " is " V X Y -> " is " W S T")
							`(!! iald i (exp (Lmpd (Lsyl word_splitNat ,(natv 'anr)) (eord
								(exp (bitrd ,(low 0) (bitrd ,(snd (fst (up 2))) (bicomd ,(cong (low 1) (low 2))))))
								(!! opsElim j (exp (bitrd ,(high 0) (bitrd (Lmpd ,(fst 'anr) (Lsyl (!! eal j) ,(snd (up 2)))) (bicomd ,(cong (high 1) (high 2))))))))))))))
				(define (base u)
					(let ((all (λ (p) `(Lmpd anr (Lsyl (!! eal i) ,p)))))
						(add-theorem u (n "Base") '((V X Y class) (B C D wff))
							(str #"(lbiAll V B /\ (lbiAll X C /\ lbiAll Y D)) /\ (B <-> " (f "C" "D") ") -> " is " V X Y")
							`(!! iald i (exp (bitrd ,(all (fst (fst 'anl))) (bitrd ,(snd 'anl)
								(bicomd ,(cong (all (fst (snd (fst 'anl)))) (all (snd (snd (fst 'anl)))))))))))))
				(define const (λ (b p) `(mpbird (Lsyl lbiAllC ,p) (La1i ,(if b 'lbiAll1 'lbiAll0)))))
				(define (at-zero u)
					(let ((leaf
								(λ (c d)
									(let ((b (is? c d)))
										`(!! xPut v (xSetP ,(num-set (if b 9 8)) ,(num-set 0)) (iand (Lsyl lbiIntI (iand ,zero (,(if b 'orrd 'orld) anr)))
											(Lsyl ,(n "Base") (iand (iand ,(const b 'anr) (iand ,(const c (at 3 1)) ,(const d (at 3 2)))) ,(value c d)))))))))
						(add-theorem u (n "Zero") '() (str (n "To") " mz")
							`(ax_mp tru (!! iald x (!! iald y (exp ,(cases* `(Lsyl lbiSmall0 ,(fst 'anr))
								(cases* `(Lsyl lbiSmall0 ,(snd (at 1 0))) (leaf #false #false) (leaf #false #true))
								(cases* `(Lsyl lbiSmall0 ,(snd (at 1 0))) (leaf #true #false) (leaf #true #true))))))))))
				(define (next u)
					(let ((leaf
								(λ (c d)
									(within-ex 'w `(Lsyl ,(if (is? c d) 'lbiDouble1 'lbiDouble0) ,(fst (at 3 1)))
										`(iand ,(fst 'anr) (Lsyl ,(n "Step") (iand (iand (iand ,(snd 'anr) (iand ,(at 3 1) ,(at 3 2))) ,(value c d)) ,(snd (at 4 1)))))))))
						(add-theorem u (n "Next") '((m set)) (str #"pNat m /\ " (n "To") " m -> " (n "To") " (ms m)")
							`(!! iald x (!! iald y (exp
								,(open `(Lsyl lbiHalf (iand ,(fst 'anl) ,(fst 'anr))) (list '(z)
									(open `(Lsyl lbiHalf (iand ,(fst (up 2)) ,(snd (at 2 1)))) (list '(u)
										(open `(Lmpd (iand ,(fst (at 2 1)) ,(fst 'anr)) (Lsyl (!! eal u) (Lsyl (!! eal z) ,(snd (up 3))))) (list '(v)
											(cases* (snd (at 3 1))
												(cases* (snd (at 3 1)) (leaf #true #true) (leaf #true #false))
												(cases* (snd (at 3 1)) (leaf #false #true) (leaf #false #false)))))))))))))))
				(define (at-bound u)
					(let ((small
								(λ (side wide)
									`(Lsyl lbiSmallI (iand (iand ,(natv (fst side)) (Lsyl ,wide (Lsyl lbiWide (iand ,(natv (fst (at 2 1))) ,(natv (fst 'anr)))))) ,(snd side))))))
						(add-theorem u (n "Bound") '((bound x y v set)) (str #"lp_isInt x /\ lp_isInt y -> E. v (lp_isInt v /\ " is " v x y)")
							(open '(Lsyl lbiIntE anl) (list '(n) (open `(Lsyl lbiIntE ,(snd (up 1))) (list '(m)
								`(Lmpd (iand ,(small (at 2 1) 'anl) ,(small 'anr 'anr)) (Lsyl (!! eal y) (Lsyl (!! eal x)
									(Lsyl ,(n "Up") ,(add (natv (fst (at 2 1))) (natv (fst 'anr))))))))))))))
				(define (some u)
					(let ((int (λ (e p) `(mpbird (Lsyl lbiIntIs ,e) ,p))))
						(add-theorem u (n "Some") '((x y set) (bound v set)) (str #"lp_isInt x /\ lp_isInt y -> E. v (lp_isInt v /\ " is " v x y)")
							`(!! opsUse a (La1i xSetS) (!! opsUse b (La1i xSetS)
								,(within-ex 'v `(Lsyl (!! ,(n "Bound") a b v) (iand ,(int (at 2 1) (fst (up 2))) ,(int 'anr (snd (up 2)))))
									`(iand ,(fst 'anr) (mpbid (Lsyl ,(n "C") (iand ,refl (iand ,(at 3 1) ,(at 3 2)))) ,(snd 'anr)))))))))
				(lets ((all (f "lp_bit X i" "lp_bit Y i"))
						(u (add-def u is '((V X Y class) (dummy i set)) (str "A. i (finiteNat i -> (lp_bit V i <-> " all "))")))
						(u (add-theorem u (n "C") '((V X Y W S T class)) (str #"V = W /\ (X = S /\ Y = T) -> (" is " V X Y <-> " is " W S T)") '(:steps (by congr))))
						(u (add-def u (n "To") '((W class) (dummy x y v set)) (str #"A. x A. y (lbiSmall W x /\ lbiSmall W y -> E. v (lp_isInt v /\ " is " v x y))")))
						(u (add-theorem u c '((W K class)) (str "W = K -> (" (n "To") " W <-> " (n "To") " K)") '(:steps (by congr))))
						(u (next (at-zero (base (step u)))))
						(u (add-theorem u (n "Up") '((W class)) (str "pNat W -> " (n "To") " W") `(!! interpInd k j ,c ,c ,c ,c ,(n "Zero") (exp ,(n "Next")))))
						(at-i (λ (side) `(Lmpd anr (Lsyl (!! eal i) (Lsyl ,side anl)))))
						(u (add-theorem u (n "Same") '((V W X Y class)) (str is #" V X Y /\ " is " W X Y -> lbiSameBits V W")
							`(!! iald i (exp (bitrd ,(at-i 'anl) (bicomd ,(at-i 'anr))))))))
					(some (at-bound u)))))
		(define F (fold add-op F '(0 1 2)))

		# -- X scaled by 2^K, and R more
		(theorem F lbiScaledC ((V X K R W Y L S class)) #"(V = W /\ X = Y) /\ (K = L /\ R = S) -> (lp_scaled V X K R <-> lp_scaled W Y L S)" (proof (by congr)))
		(theorem F lbiScaledI ((V X K R A B class)) #"lp_diff X A B /\ lp_diff V (pAdd (pMul A (pow2 K)) R) (pMul B (pow2 K)) -> lp_scaled V X K R"
			(let ((a (snd (at 2 1))) (b (snd 'anr)))
				`(!! opsUseNat a (Lsyl anl (Lsyl luDiffNat anl)) (!! opsUseNat b (Lsyl anr (Lsyl luDiffNat (Lsyl anl anl)))
					,(ex '(a b) `(iand (mpbird (Lsyl lbiDiffC (iand ,refl (iand ,a ,b))) ,(fst (up 2)))
						(mpbird (Lsyl lbiDiffC (iand ,refl (iand (Lsyl Taddeq1 (Lsyl Tmuleq1 ,a)) (Lsyl Tmuleq1 ,b)))) ,(snd (up 2)))))))))
		(theorem F lbiScaledInt ((V X K R class)) #"lp_scaled V X K R -> lp_isInt X /\ lp_isInt V"
			(open 'Lid (list '(a b) `(iand (Lsyl lbiIntOf ,(fst 'anr)) (Lsyl lbiIntOf ,(snd 'anr))))))
		(theorem F lbiArrange ((E H G J R class)) #"(((pNat E /\ pNat H) /\ (pNat G /\ pNat J)) /\ pNat R) /\ pAdd E H = pAdd G J -> pAdd (pAdd E R) H = pAdd G (pAdd J R)"
			(proof (by lia :cert ((0 1)))))
		(theorem F lbiGather ((E H G J R S class)) #"(((pNat E /\ pNat H) /\ (pNat G /\ pNat J)) /\ (pNat R /\ pNat S)) /\ pAdd (pAdd E R) H = pAdd G (pAdd J S) -> pAdd (pAdd E H) R = pAdd (pAdd G J) S"
			(proof (by lia :cert ((0 1)))))
		(define (nats side) `(Lsyl luDiffNat ,(fst side)))
		(define a (fst (nats (at 2 1))))
		(define b (snd (nats (at 2 1))))
		(define c (fst (nats 'anr)))
		(define d (snd (nats 'anr)))
		(define products `(iand (iand ,(mul a pow) ,(mul d pow)) (iand ,(mul b pow) ,(mul c pow))))
		(theorem F lbiScaledOnce ((V W X K R class)) #"pNat R /\ (lp_scaled V X K R /\ lp_scaled W X K R) -> V = W"
			(open '(Lsyl anl anr) (list '(a b) (open (snd (snd (up 1))) (list '(c d)
				`(Lsyl luDiffFun (iand (iand ,(snd (at 2 1)) ,(snd 'anr))
					(Lsyl lbiArrange (iand (iand ,products ,(fst (up 2)))
						,(tr (sym `(Daddmul ,a ,d ,pow)) (tr `(Lsyl Tmuleq1 (Lsyl lfCross (iand ,(fst (at 2 1)) ,(fst 'anr)))) `(Daddmul ,b ,c ,pow))))))))))))
		(def F local lbiQuo ((Q K X class) (dummy r set)) wff #"E. r (finiteNat r /\ paLT r K /\ pAdd (pMul Q K) r = X)")
		(theorem F lbiQuoI ((Q K R X class)) #"(pNat R /\ paLT R K) /\ pAdd (pMul Q K) R = X -> lbiQuo Q K X"
			`(!! opsUseNat r ,(fst 'anl) (Lsyl (!! iex r) (iand (iand ,(fst 'anr) (mpbird (Lsyl word_ltCongL ,(snd 'anr)) ,(snd (fst 'anl))))
				,(tr `(Lsyl Taddeq2 ,(snd 'anr)) (snd 'anl))))))
		(theorem F lbiQuoOnce ((Q T K R S class)) #"(((pNat Q /\ pNat T) /\ pNat K) /\ ((pNat R /\ paLT R K) /\ (pNat S /\ paLT S K))) /\ pAdd (pMul Q K) R = pAdd (pMul T K) S -> Q = T"
			`(!! word_quoUniqueD r s ,(snd (fst 'anl)) ,(fst (fst (fst 'anl))) ,(snd (fst (fst 'anl)))
				(Lsyl lbiQuoI (iand ,(fst (snd 'anl)) anr)) (Lsyl lbiQuoI (iand ,(snd (snd 'anl)) ,refl))))
		(theorem F lbiScaledBack ((V W X K R S class)) #"((pNat R /\ paLT R (pow2 K)) /\ (pNat S /\ paLT S (pow2 K))) /\ (lp_scaled X V K R /\ lp_scaled X W K S) -> V = W"
			(open '(Lsyl anl anr) (list '(a b) (open (snd (snd (up 1))) (list '(c d)
				`(Lsyl luDiffFun (iand (iand ,(fst (at 2 1)) ,(fst 'anr))
					(Lsyl lbiQuoOnce (iand (iand (iand (iand ,(add a d) ,(add b c)) ,pow) ,(fst (up 2)))
						,(tr `(Lsyl Taddeq1 (Daddmul ,a ,d ,pow)) (to
							`(Lsyl lbiGather (iand (iand ,products (iand ,(fst (fst (fst (up 2)))) ,(fst (snd (fst (up 2))))))
								(Lsyl lfCross (iand ,(snd (at 2 1)) ,(snd 'anr)))))
							`(Lsyl Taddeq1 (Daddmul ,b ,c ,pow)))))))))))))
		(theorem F lbiNegSum ((E P R S Z class)) #"(((pNat E /\ pNat P) /\ (pNat R /\ pNat S)) /\ pNat Z) /\ (pAdd (ms R) S = P /\ Z = mz) -> pAdd E P = pAdd (pAdd Z R) (ms (pAdd E S))"
			(proof (by lia :cert ((1 -1) (0 -1)))))
		(theorem F lbiScaledNat ((Q K R class)) #"pNat Q /\ pNat R -> lp_scaled (lp_nat (pAdd (pMul Q (pow2 K)) R)) (lp_nat Q) K R"
			(let ((n (add (mul 'anl pow) 'anr)))
				`(Lsyl lbiScaledI (iand (Lsyl lbiNatDiff anl) (Lsyl lbiDiffI (iand (iand (iand ,n ,(mul zero pow)) ,n)
					(orld (iand ,refl ,(sym (tr `(Lsyl Taddeq1 (Dmul01 ,pow)) `(Dadd01 ,n)))))))))))
		(theorem F lbiScaledNeg ((Q K R S class)) #"(pNat Q /\ (pNat R /\ pNat S)) /\ pAdd (ms R) S = pow2 K -> lp_scaled (lp_neg (pAdd (pMul Q (pow2 K)) S)) (lp_neg Q) K R"
			(lets ((q (fst 'anl)) (r (fst (snd 'anl))) (s (snd (snd 'anl))))
				`(Lsyl lbiScaledI (iand (Lsyl lbiNegDiff ,q) (Lsyl lbiDiffI (iand (iand (iand ,(add (mul zero pow) r) ,(mul `(Lsyl pSuccNat ,q) pow)) ,(add (mul q pow) s))
					(orrd (iand ,refl ,(tr `(DmulS1 ,q ,pow)
						`(Lsyl lbiNegSum (iand (iand (iand (iand ,(mul q pow) ,pow) (iand ,r ,s)) ,(mul zero pow)) (iand anr (Dmul01 ,pow)))))))))))))

		# -- The shifts
		(define ints #"((lp_isInt X /\ lp_isInt Y) /\ lp_isInt V)")
		(def F local lbiLeft ((X Y V class) (dummy n set)) wff #"E. n ((finiteNat n /\ Y = lp_nat n) /\ lp_scaled V X n mz)")
		(def F local lbiRight ((X Y V class) (dummy n r set)) wff #"E. n E. r ((finiteNat n /\ Y = lp_nat n) /\ (word_below (pow2 n) r /\ lp_scaled X V n r))")
		(theorem F lbiLeftI ((X Y V K class)) #"(pNat K /\ Y = lp_nat K) /\ lp_scaled V X K mz -> lbiLeft X Y V"
			`(!! opsUseNat n ,(fst 'anl) (Lsyl (!! iex n) (iand (iand ,(fst 'anr) ,(to (snd (fst 'anl)) (tag (snd 'anr))))
				(mpbird (Lsyl lbiScaledC (iand (iand ,refl ,refl) (iand ,(snd 'anr) ,refl))) ,(snd 'anl))))))
		(theorem F lbiRightI ((X Y V K R class)) #"(pNat K /\ Y = lp_nat K) /\ ((pNat R /\ paLT R (pow2 K)) /\ lp_scaled X V K R) -> lbiRight X Y V"
			(let ((n (snd (at 2 1))) (r (snd 'anr)))
				`(!! opsUseNat n ,(fst 'anl) (!! opsUseNat r ,(fst (fst (snd 'anl)))
					,(ex '(n r) `(iand (iand ,(fst (at 2 1)) ,(to (snd (fst (up 2))) (tag n)))
						(iand (iand ,(fst 'anr) (mpbird (bitrd (Lsyl word_ltCongL ,r) (Lsyl ordLtCongR (Lsyl word_powIdx ,n))) ,(snd (fst (snd (up 2))))))
							(mpbird (Lsyl lbiScaledC (iand (iand ,refl ,refl) (iand ,n ,r))) ,(snd (snd (up 2)))))))))))
		(define same-count (inj 'anr 8 8 (tr2 (snd (fst (at 2 1))) (snd (fst 'anr)))))
		(define (at-count p) `(mpbird (Lsyl lbiScaledC (iand (iand ,refl ,refl) (iand ,same-count ,refl))) ,p))
		(theorem F lbiLeftOnce ((X Y V W class)) #"lbiLeft X Y V /\ lbiLeft X Y W -> V = W"
			(open 'anl (list '(n) (open (snd (up 1)) (list '(m)
				`(Lsyl lbiScaledOnce (iand ,zero (iand ,(snd (at 2 1)) ,(at-count (snd 'anr))))))))))
		(theorem F lbiRightOnce ((X Y V W class)) #"lbiRight X Y V /\ lbiRight X Y W -> V = W"
			(let ((below (λ (p) (fst (snd p)))))
				(open 'anl (list '(n r) (open (snd (up 1)) (list '(m s)
					`(Lsyl lbiScaledBack (iand (iand (iand ,(natv (fst (below (at 2 1)))) ,(snd (below (at 2 1))))
							(iand ,(natv (fst (below 'anr))) (mpbird (Lsyl ordLtCongR (Lsyl word_powIdx ,same-count)) ,(snd (below 'anr)))))
						(iand ,(snd (snd (at 2 1))) ,(at-count (snd (snd 'anr))))))))))))
		(define (count-int p) `(Lsyl lbiIntI (iand ,(natv (fst p)) (orld ,(snd p)))))
		(theorem F lbiLeftInts ((X Y V class)) (str "lbiLeft X Y V -> " ints)
			(open 'Lid (list '(n) (let ((i `(Lsyl lbiScaledInt ,(snd 'anr)))) `(iand (iand ,(fst i) ,(count-int (fst 'anr))) ,(snd i))))))
		(theorem F lbiRightInts ((X Y V class)) (str "lbiRight X Y V -> " ints)
			(open 'Lid (list '(n r) (let ((i `(Lsyl lbiScaledInt ,(snd (snd 'anr))))) `(iand (iand ,(snd i) ,(count-int (fst 'anr))) ,(fst i))))))

		(theorem F lbiTurn ((S D P class)) #"((pNat S /\ pNat D) /\ pNat P) /\ pAdd (ms S) D = P -> pAdd (ms D) S = P /\ paLT D P" (proof (by lia :cert (((0 1)) ((0 1))))))
		(define (int-by side p) `(Lsyl lbiIntI (iand ,p (,side anr))))
		(define (scaled-as v x p) `(mpbird (Lsyl lbiScaledC (iand (iand ,v ,x) (iand ,refl ,refl))) ,p))
		(define (num-at i j) (natv (fst (at i j))))
		(theorem F lbiLeftSome ((x k set) (bound v set)) #"lp_isInt x /\ finiteNat k -> E. v (lp_isInt v /\ lbiLeft x (lp_nat k) v)"
			(lets ((case
						(λ (t side n p)
							`(!! opsUseNat m ,n (!! xPut v (xSetP ,(num-set t) xSetS)
								(iand ,(int-by side (num-at 2 1)) (Lsyl lbiLeftI (iand (iand ,(natv (snd (up 5))) ,refl)
									,(scaled-as (tr 'anr (tag (snd (at 2 1)))) (at 3 1) p)))))))))
				(open '(Lsyl lbiIntE anl) (list '(n) `(!! opsUse d (Lsyl abw_powPos ,(natv (snd (up 1))))
					,(cases* (snd (at 2 1))
						(case 8 'orld (add (mul (num-at 3 1) pow) zero) `(Lsyl lbiScaledNat (iand ,(num-at 5 1) ,zero)))
						(case 9 'orrd (add (mul (num-at 3 1) pow) (num-at 3 2))
							`(Lsyl lbiScaledNeg (iand (iand ,(num-at 5 1) (iand ,zero ,(num-at 5 2))) ,(snd (at 5 2)))))))))))
		(theorem F lbiRightSome ((x k set) (bound v set)) #"lp_isInt x /\ finiteNat k -> E. v (lp_isInt v /\ lbiRight x (lp_nat k) v)"
			(lets ((right
						(λ (side d r p)
							`(iand ,(int-by side (num-at d 3)) (Lsyl lbiRightI (iand (iand ,(natv (snd (up d))) ,refl)
								(iand ,r ,(scaled-as (tr (at d 4) (tag (sym (snd (at d 3))))) 'anr p)))))))
					(turn `(Lsyl lbiTurn (iand (iand (iand ,(num-at 6 2) ,(num-at 6 5)) ,pow) ,(snd (at 6 5))))))
				(open '(Lsyl lbiIntE anl) (list '(n) (open `(Lsyl (!! lbiDiv s) (iand ,(natv (fst 'anr)) ,(natv (snd (up 1))))) (list '(s)
					(open (snd (snd 'anr)) (list '(q)
						(cases* (snd (at 3 1))
							`(!! xPut v (xSetP ,(num-set 8) xSetS)
								,(right 'orld 5 `(iand ,(num-at 5 2) ,(fst (snd (at 5 2)))) `(Lsyl lbiScaledNat (iand ,(num-at 5 3) ,(num-at 5 2)))))
							`(!! opsUse d ,(fst (snd (at 4 2))) (!! xPut v (xSetP ,(num-set 9) xSetS)
								,(right 'orrd 6 `(iand ,(num-at 6 5) ,(snd turn))
									`(Lsyl lbiScaledNeg (iand (iand ,(num-at 6 3) (iand ,(num-at 6 5) ,(num-at 6 2))) ,(fst turn)))))))))))))))

		(def F local lbiRest ((K X V class) (dummy r set)) wff #"E. r ((pNat K /\ word_below (pow2 K) r) /\ lp_scaled X V K r)")
		(theorem F lbiRightE ((k set) (X V class)) #"lbiRight X (lp_nat k) V -> lbiRest k X V"
			(let ((k= (inj 'anr 8 8 (snd (fst 'anr)))) (r (fst (snd 'anr))))
				(open 'Lid (list '(n r) (ex '(r) `(iand
					(iand (mpbird (Lsyl bNatCong ,k=) ,(natv (fst (fst 'anr)))) (iand ,(fst r) (mpbird (Lsyl ordLtCongR (Lsyl word_powIdx ,k=)) ,(snd r))))
					(mpbird (Lsyl lbiScaledC (iand (iand ,refl ,refl) (iand ,k= ,refl))) ,(snd (snd 'anr)))))))))
		(theorem F lbiRightBit ((k i set) (X V class)) #"lbiRight X (lp_nat k) V /\ finiteNat i -> (lp_bit V i <-> lp_bit X (pAdd i k))"
			(lets ((g (at 4 1)) (k (fst (fst g))) (r (natv (fst (snd (fst g))))) (r< (snd (snd (fst g)))) (n (num-at 4 2)) (d (num-at 4 3)) (sum (snd (at 4 3)))
					(bits
						(λ (of rest below not made)
							`(bitrd (bitrd (Lsyl lbiIntC (iand anr ,refl)) (Lsyl ,of ,n))
								(bicomd (bitrd
									(Lsyl lbiIntC (iand (Lsyl lbiScaledOnce (iand ,r (iand ,(snd g) ,(scaled-as refl 'anr made)))) ,refl))
									(bitrd (Lsyl ,of ,(add (mul n pow) rest))
										,(not `(Lsyl lbiShift (iand (iand (iand ,n ,k) (iand ,(natv (snd (up 4))) ,rest)) (iand ,below ,refl)))))))))))
				(open '(Lsyl lbiRightE anl) (list '(r) (open `(Lsyl lbiIntE (Lsyl anl (Lsyl lbiScaledInt ,(snd 'anr)))) (list '(n)
					`(!! opsUse d ,(snd (snd (fst (at 2 1)))) ,(cases* (snd (at 2 1))
						(bits 'lbiNat r r< id `(Lsyl lbiScaledNat (iand ,n ,r)))
						(bits 'lbiNeg d (snd `(Lsyl lbiTurn (iand (iand (iand ,r ,d) ,pow) ,sum))) inverted
							`(Lsyl lbiScaledNeg (iand (iand ,n (iand ,r ,d)) ,sum)))))))))))
		(theorem F lbiLeftRight ((X Y V class)) #"lbiLeft X Y V -> lbiRight V Y X"
			(open 'Lid (list '(n) (let ((n (natv (fst (fst 'anr)))))
				`(Lsyl lbiRightI (iand (iand ,n ,(snd (fst 'anr))) (iand (iand ,zero (Lsyl abw_powPos ,n)) ,(snd 'anr))))))))

		# -- The rows of `lp_bits`, from 0 on: the number, what it says, and that V is the only one
		(define rows
			(list (list "lp_shl" "lbiLeft X Y V") (list "lp_shr" "lbiRight X Y V") (list "lp_band" "lbiAnd V X Y") (list "lp_bior" "lbiOr V X Y") (list "lp_bxor" "lbiXor V X Y")))
		(define (row-text i) (let ((t (cadr (list-ref rows i)))) (if (< i 2) t (str ints #" /\ " t))))
		(define (is i) (str "N = " (car (list-ref rows i)) #" /\ " (cadr (list-ref rows i))))
		(def F local lbiRows ((N X Y V class)) wff (str "(" (is 0) #" \/ " (is 1) #") \/ " ints #" /\ ((" (is 2) #" \/ " (is 3) #") \/ " (is 4) ")"))
		(theorem F lbiRowsOf ((N X Y V class)) #"lp_bits N X Y V <-> lbiRows N X Y V" 'Lbiid)
		# G -> Q from P : G -> `lbiRows ..`: K of the row, of that the number is it, of what it says and of how many facts are behind G
		(define (by-rows p k)
			(split '((0 . 1) . bits) p
				(λ (t q d)
					(if (number? t) (k t (fst q) (snd q) d)
						(split '((2 . 3) . 4) (snd q) (λ (t p e) (k t (fst p) `(iand ,(downs e (fst q)) ,(snd p)) (+ d e))))))))
		(define (add-row u k)
			(lets ((number (str "N = " (car (list-ref rows k)))) (row (row-text k))
					(u (add-theorem u (name "lbiRow" k "E") '((N X Y V class)) (str #"lbiRows N X Y V /\ " number " -> " row)
						(by-rows 'anl (λ (t is q d) (if (= t k) q (not= (+ 26 t) (+ 26 k) is (snd (up d)))))))))
				(add-theorem u (name "lbiRow" k "I") '((N X Y V class)) (str number #" /\ " (if (< k 2) row (str "(" row ")")) " -> lbiRows N X Y V")
					(if (< k 2) `(orld ,(nth-or k 2 'Lid)) `(orrd (iand ,(fst 'anr) ,(nth-or (- k 2) 3 `(iand anl ,(snd 'anr)))))))))
		(define F (fold add-row F '(0 1 2 3 4)))
		(define (row-e k p is) `(Lsyl ,(name "lbiRow" k "E") (iand (Lsyl (bi1i lbiRowsOf) ,p) ,is)))
		(define (row-i k is p) `(Lsyl (bi2i lbiRowsOf) (Lsyl ,(name "lbiRow" k "I") (iand ,is ,p))))
		(define (of-row k s) (name (list-ref '("lbiLeft" "lbiRight" "lbiAnd" "lbiOr" "lbiXor") k) s))

		(theorem F pub lp_bitsOnce ((n x y v w set)) #"lp_bits n x y v /\ lp_bits n x y w -> v = w"
			(by-rows '(Lsyl (bi1i lbiRowsOf) anl)
				(λ (k is p d)
					(let ((q (row-e k (snd (up d)) is)))
						(if (< k 2) `(Lsyl ,(of-row k "Once") (iand ,p ,q))
							`(Lsyl lbiIntSame (iand (iand ,(snd (fst p)) ,(snd (fst q))) (Lsyl ,(of-row k "Same") (iand ,(snd p) ,(snd q))))))))))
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
			(by-rows '(bi1i lbiRowsOf) (λ (k is p d) (if (< k 2) `(Lsyl ,(of-row k "Ints") ,p) (fst p)))))
		(def F local lbiIsBits ((N class)) wff #"(((N = lp_shl \/ N = lp_shr) \/ N = lp_band) \/ N = lp_bior) \/ N = lp_bxor")
		(theorem F lbiBitsIs ((N X Y V class)) #"lp_bits N X Y V -> lbiIsBits N" (by-rows '(bi1i lbiRowsOf) (λ (k is p d) (nth-or k 5 is))))
		(theorem F pub lp_shiftBack ((x y v set)) #"lp_bits lp_shl x y v -> lp_bits lp_shr v y x" (row-i 1 refl `(Lsyl lbiLeftRight ,(row-e 0 'Lid refl))))
		(theorem F pub lp_shrBit ((x k v i set)) #"lp_bits lp_shr x (lp_nat k) v /\ finiteNat i -> (lp_bit v i <-> lp_bit x (pAdd i k))"
			`(Lsyl lbiRightBit (iand ,(row-e 1 'anl refl) anr)))

		# -- `-1 - x`
		(def F local lbiSubs ((X Y V class) (dummy a b c d set)) wff #"E. a E. b E. c E. d ((lp_diff X a b /\ lp_diff Y c d) /\ lp_diff V (pAdd a d) (pAdd b c))")
		(theorem F lbiSubRow ((X Y V class)) #"lp_arith lp_sub X Y V -> lbiSubs X Y V"
			(let ((other (λ (i p) `(sylc absurd (La1i ,(ne 7 i)) ,(fst p)))))
				(open 'Lid
					(list '(a b c d) (split '((((6 . 7) . 8) . 11) . 12) (snd 'anr)
						(λ (i q e) (if (= i 7) (ex '(a b c d) `(iand ,(downs e (fst 'anr)) ,(snd q))) (other i q)))))
					(list '(r) (cases* 'anr (other 9 'anr) (other 10 'anr))))))
		(theorem F lbiSubsInt ((X Y V class)) #"lbiSubs X Y V -> lp_isInt Y" (open 'Lid (list '(a b c d) `(Lsyl lbiIntOf ,(snd (fst 'anr))))))
		(define flip-nats #"(((pNat A /\ pNat B) /\ (pNat C /\ pNat D)) /\ pNat N) /\ (pAdd A (ms mz) = pAdd B mz /\ ")
		(theorem F lbiFlipSum0 ((A B C D N class)) (str flip-nats "pAdd C mz = pAdd D N) -> pAdd (pAdd A D) (ms N) = pAdd (pAdd B C) mz") (proof (by lia :cert ((1 -1) (0 1)))))
		(theorem F lbiFlipSum1 ((A B C D N class)) (str flip-nats "pAdd C (ms N) = pAdd D mz) -> pAdd (pAdd A D) mz = pAdd (pAdd B C) N") (proof (by lia :cert ((1 -1) (0 1)))))
		(define (flip from to sum)
			(lets ((x (fst (fst 'anr))) (y (snd (fst 'anr))) (n (fst (snd (up 1)))))
				(open 'anl (list '(a b c d)
					`(Lsyl luDiffFun (iand (iand ,(snd 'anr) (Lsyl ,to ,n))
						(Lsyl ,sum (iand (iand (iand (Lsyl luDiffNat ,x) (Lsyl luDiffNat ,y)) ,n)
							(iand (Lsyl lfCross (iand ,x (La1i (ax_mp pZeroNat lbiNegDiff))))
								(Lsyl lfCross (iand (mpbid (Lsyl lbiDiffC (iand ,(snd (snd (up 1))) (iand ,refl ,refl))) ,y) (Lsyl ,from ,n))))))))))))
		(theorem F lbiFlip0 ((X V N class)) #"lbiSubs (lp_neg mz) X V /\ (pNat N /\ X = lp_nat N) -> V = lp_neg N" (flip 'lbiNatDiff 'lbiNegDiff 'lbiFlipSum0))
		(theorem F lbiFlip1 ((X V N class)) #"lbiSubs (lp_neg mz) X V /\ (pNat N /\ X = lp_neg N) -> V = lp_nat N" (flip 'lbiNegDiff 'lbiNatDiff 'lbiFlipSum1))
		(theorem F lbiTwoNot ((P wff)) #"P <-> ~ ~ P" '(ibii notnot1 dne))
		(theorem F pub lp_notBit ((x v i set)) #"lp_arith lp_sub (lp_neg mz) x v /\ finiteNat i -> (lp_bit v i <-> ~ lp_bit x i)"
			(lets ((n (natv (fst (at 2 1)))) (subs `(Lsyl lbiSubRow (Lsyl anl ,(up 2))))
					(bit (λ (e of) `(bitrd (Lsyl lbiIntC (iand ,e ,refl)) (Lsyl ,of ,n)))) (v (λ (flip) `(Lsyl ,flip (iand ,subs (iand ,n anr))))))
				(open '(Lsyl lbiIntE (Lsyl lbiSubsInt (Lsyl lbiSubRow anl))) (list '(n1) (cases* (snd 'anr)
					`(bitrd ,(bit (v 'lbiFlip0) 'lbiNeg) (noteqd (bicomd ,(bit 'anr 'lbiNat))))
					`(bitrd ,(bit (v 'lbiFlip1) 'lbiNat) (bitrd (La1i lbiTwoNot) (noteqd (bicomd ,(bit 'anr 'lbiNeg))))))))))

		# -- Rows of literals
		(define (pair e) `(ax_mp ,e (ax_mp mEqId xPairEq)))
		(theorem F lbiOneIs () #"u1 = ms mz" (proof (by lia)))
		(theorem F lbiPow0 () #"pow2 mz = u1" `(Teqtr (ax_mp ,(nat 2) word_powZero) (Teqcom lbiOneIs)))
		(theorem F lbiPowNext ((K L P Q class) (hk #"pNat K") (l #"ms K = L") (p #"pow2 K = P") (q #"pMul P u2 = Q")) #"pow2 L = Q"
			`(Teqtr (ax_mp (Teqcom l) word_powIdx) (Teqtr (ax_mp hk (ax_mp ,(nat 2) word_powSucc)) (Teqtr (Tmuleq1 p) q))))
		(define (pow-is k)
			(if (= k 0) 'lbiPow0 (let ((j (- k 1))) `(lbiPowNext ,(nat j) ,(suc j) ,(pow-is j) ,(lia-mul (expt 2 j) 2)))))
		(define (scaled-to p) `(mpbir (lbiScaledC (iani (iani ,(pair '(Teqcom (Teqtr (Taddeq1 (Teqtr (Tmuleq2 p) m)) n))) mEqId) (iani mEqId mEqId))) ,p))
		(theorem F lbiNatAt ((Q K R P M N class) (hq #"pNat Q") (hr #"pNat R") (p #"pow2 K = P") (m #"pMul Q P = M") (n #"pAdd M R = N"))
			#"lp_scaled (lp_nat N) (lp_nat Q) K R" (scaled-to '(lbiScaledNat (iani hq hr))))
		(theorem F lbiNegAt ((Q K R S P M N class) (hq #"pNat Q") (hr #"pNat R") (hs #"pNat S") (p #"pow2 K = P") (m #"pMul Q P = M") (n #"pAdd M S = N")
				(t #"pAdd (ms R) S = P"))
			#"lp_scaled (lp_neg N) (lp_neg Q) K R" (scaled-to '(lbiScaledNeg (iani (iani hq (iani hr hs)) (Teqtr t (Teqcom p))))))
		# the number of an integer
		(define (code z) (if (< z 0) (- -1 z) z))
		# that X 2^K + R is X scaled
		(define (scaled x k r)
			(lets ((p (expt 2 k)) (q (code x)) (s (- (- p r) 1)))
				(if (< x 0)
					`(lbiNegAt ,(nat q) ,(nat r) ,(nat s) ,(pow-is k) ,(lia-mul q p) ,(lia-add (* q p) s) (Teqtr (Taddeq1 ,(suc r)) ,(lia-add (+ r 1) s)))
					`(lbiNatAt ,(nat q) ,(nat r) ,(pow-is k) ,(lia-mul q p) ,(lia-add (* q p) r)))))
		(theorem F lbiZeroIs () #"mz = Tb0 mz" (proof (by lia)))
		# that N is its low W bits, with 0 above
		(define (padded n w)
			(cond
				((= w 0) 'mEqId)
				((= n 0) `(Teqtr lbiZeroIs (Tb0eq ,(padded 0 (- w 1)))))
				(else (list (if (even? n) 'Tb0eq 'Tb1eq) (padded (>> n 1) (- w 1))))))
		(define (bits-nat n w)
			(if (= w 0) 'pZeroNat (let ((p `(Tb0Nat ,(bits-nat (>> n 1) (- w 1))))) (if (even? n) p `(pSuccNat ,p)))))
		(define (width n) (if (= n 0) 0 (+ 1 (width (>> n 1)))))
		(define (each-bit k x y v)
			(lets ((w (max (width (code x)) (max (width (code y)) (width (code v)))))
					(three (λ (f) `(iani ,(f v) (iani ,(f x) ,(f y)))))
					(low (λ (z j) (band (>> (code z) j) 1)))
					(true? (λ (z j) (= (low z j) (if (< z 0) 0 1))))
					(digit (λ (z j) `(,(name (if (< z 0) "lbiNeg" "lbiNat") (low z j)) ,(bits-nat (>> (code z) (+ j 1)) (- (- w j) 1)))))
					(int (λ (z) `(lbiIntI (iani ,(nat (code z)) (ax_mp mEqId ,(if (< z 0) 'orr 'orl)))))))
				`(iani (iani (iani ,(int x) ,(int y)) ,(int v))
					(mpbir (,(of-row k "C") ,(three (λ (z) (pair (padded (code z) w)))))
						,(let loop ((j 0))
							(if (= j w) `(,(of-row k "Base") (iani ,(three (λ (z) (if (< z 0) 'lbiAll1 'lbiAll0))) ,(value-proof (- k 2) (< x 0) (< y 0))))
								`(,(of-row k "Step") (iani (iani ,(three (λ (z) (digit z j))) ,(value-proof (- k 2) (true? x j) (true? y j))) ,(loop (+ j 1))))))))))
		# `lp_bits N X Y V` for the integers X, Y and V, where N is of row K
		(define (bits-literal k x y v)
			`(bi2i lbiRowsOf (,(name "lbiRow" k "I") (iani mEqId
				,(case k
					((0) `(lbiLeftI (iani (iani ,(nat y) mEqId) ,(scaled x y 0))))
					((1)
						(let ((r (- x (* v (expt 2 y)))))
							`(lbiRightI (iani (iani ,(nat y) mEqId) (iani (iani ,(nat r) (mpbir (ax_mp ,(pow-is y) ordLtCongR) ,(lt r (expt 2 y)))) ,(scaled v y r))))))
					(else (each-bit k x y v)))))))
		(theorem F pub lp_shlMinus () #"lp_bits lp_shl (lp_neg u2) (lp_nat u2) (lp_neg (Tb1 (Tb1 u2)))" (bits-literal 0 -3 2 -12))
		(theorem F pub lp_shrMinus () #"lp_bits lp_shr (lp_neg (Tb0 (Tb1 u1))) (lp_nat u1) (lp_neg (Tb1 u1))" (bits-literal 1 -7 1 -4))
		(theorem F pub lp_bandMinus () #"lp_bits lp_band (lp_neg u2) (lp_nat (Tb0 (Tb1 u1))) (lp_nat u4)" (bits-literal 2 -3 6 4))
		(theorem F pub lp_biorMinus () #"lp_bits lp_bior (lp_neg u2) (lp_nat (Tb0 (Tb1 u1))) (lp_neg mz)" (bits-literal 3 -3 6 -1))
		(theorem F pub lp_bxorMinus () #"lp_bits lp_bxor (lp_neg u2) (lp_nat (Tb0 (Tb1 u1))) (lp_neg u4)" (bits-literal 4 -3 6 -5))))
