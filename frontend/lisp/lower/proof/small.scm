# The word of a small value: 2n of an integer, 8n + 2h + 1 of the others, h = 0 of the symbol n, 1 of the primitive n, 2 of (), #f, #t
(define-library (frontend lisp lower proof small)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend lisp source machine) flat)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (logic bytes length) F) logic/bytes/length:)
		(prefix (only (frontend lisp lower proof rep) F) frontend/lisp/lower/proof/rep:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/small"))
		(import-unit F frontend/lisp/lower/proof/rep:F)
		(import-unit F logic/word/lia:F)
		(import-unit F logic/bytes/length:F)

		(def F lz_oneName ((Y class) (dummy m n k set)) wff #"A. m A. n A. k (pr m k e. Y /\ pr n k e. Y -> m = n)")
		(theorem F lzOneAt ((Y class) (bound m n k set)) #"lz_oneName Y -> pr m k e. Y /\ pr n k e. Y -> m = n"
			'(Lsyl (!! eal k) (Lsyl (!! eal n) (!! eal m))))

		# -- Numbers

		(theorem F lzEqual ((A B class)) #"(pNat A /\ pNat B) /\ (~ paLT A B /\ ~ paLT B A) -> A = B"
			(split `(sylc word_compare ,(fst 'anl) ,(snd 'anl))
				(split `(bytes_leCases ,(snd (fst 'anl)) anr) '(opsSym anr) `(sylc absurd ,(snd (snd (up 2))) anr))
				`(sylc absurd ,(fst (snd 'anl)) anr)))
		(define odd-n "pAdd (pMul u8 N) (pAdd (pMul u2 H) u1)")
		(define odd-k "pAdd (pMul u8 K) (pAdd (pMul u2 J) u1)")
		(define given "((pNat N /\\ (pNat H /\\ paLT H u4)) /\\ (pNat K /\\ (pNat J /\\ paLT J u4))) /\\ ")
		(theorem F lzEighth ((N H K J class)) (str given "paLT N K -> ~ " odd-n " = " odd-k) (proof (by lia :cert (lt ((2 8) (0 2))))))
		(theorem F lzHalf ((N H K J class)) (str given "(N = K /\\ paLT H J) -> ~ " odd-n " = " odd-k) (proof (by lia :cert (lt ((0 8) (3 2))))))
		# not P, as THM says that then the fact E is false
		(define (refuted thm g e) `(Lsyl inot (exp (sylc absurd (Lsyl ,thm ,g) ,e))))
		(theorem F lzOddSame ((N H K J class)) (str given odd-n " = " odd-k " -> N = K /\\ H = J")
			(let ((nat (λ (side) (fst (side 'anl)))) (nat2 (λ (side) (fst (snd (side (fst 'anl)))))))
				(note
					`(Lsyl lzEqual (iand (iand ,(nat fst) ,(nat snd))
						(iand ,(refuted 'lzEighth `(iand ,(fst 'anl) anr) (snd 'anl))
							,(refuted 'lzEighth `(iand (iand ,(snd (fst 'anl)) ,(fst (fst 'anl))) anr) `(opsSym ,(snd 'anl))))))
					`(iand anr
						(Lsyl lzEqual (iand (iand ,(nat2 fst) ,(nat2 snd))
							(iand ,(refuted 'lzHalf `(iand ,(fst (up 2)) (iand ,(snd 'anl) anr)) (snd (up 2)))
								,(refuted 'lzHalf `(iand (iand ,(snd (fst (up 2))) ,(fst (fst (up 2)))) (iand (opsSym ,(snd 'anl)) anr)) `(opsSym ,(snd (up 2)))))))))))
		(theorem F lzEvenBelow ((A B class)) #"(pNat A /\ pNat B) /\ ~ paLT B A -> ~ pMul u2 A = pAdd (pMul u2 B) u1" (proof (by lia :cert (lt ((0 2))))))
		(theorem F lzEvenAbove ((A B class)) #"(pNat A /\ pNat B) /\ paLT B A -> ~ pMul u2 A = pAdd (pMul u2 B) u1" (proof (by lia :cert (gt ((0 2))))))
		(theorem F lzEven ((A B class)) #"pNat A /\ pNat B -> ~ pMul u2 A = pAdd (pMul u2 B) u1" '(casesd (exp lzEvenAbove) (exp lzEvenBelow)))
		(define half "pAdd (pMul u4 N) H")
		(define nats "((pNat N /\\ pNat H) /\\ pNat K)")
		(theorem F lzSumNat ((N H K class)) (str nats " -> pNat (" half ") /\\ pNat (pAdd (" half ") (ms K))") (proof (by lia)))
		(theorem F lzNatEven ((N H K W class)) (str nats " /\\ (W = " odd-n " /\\ W = pMul u2 K) -> pMul u2 K = pAdd (pMul u2 (" half ")) u1")
			(proof (by lia :cert ((0 1) (1 -1)))))
		(theorem F lzNegEven ((N H K W class))
			(str nats " /\\ (W = " odd-n " /\\ pAdd W (pMul u2 (ms K)) = u80000000) -> pMul u2 (pMul u2 u20000000) = pAdd (pMul u2 (pAdd (" half ") (ms K))) u1")
			(proof (by lia :cert ((0 1) (1 -1)))))
		(theorem F lzTopNat () #"pNat (pMul u2 u20000000)" (proof (by lia)))
		(define ints "((pNat N /\\ paLT N u20000000) /\\ (pNat K /\\ paLT K u20000000)) /\\ ")
		(theorem F lzNatNat ((N K W class)) (str ints "(paLT N K /\\ W = pMul u2 N) -> ~ W = pMul u2 K") (proof (by lia :cert (lt ((0 1) (3 2))))))
		(theorem F lzNegNeg ((N K W class)) (str ints "(paLT N K /\\ (pNat W /\\ pAdd W (pMul u2 (ms N)) = u80000000)) -> ~ pAdd W (pMul u2 (ms K)) = u80000000")
			(proof (by lia :cert (gt ((0 -1) (3 2))))))
		(theorem F lzNatNeg ((N K W class)) (str ints "W = pMul u2 N -> ~ pAdd W (pMul u2 (ms K)) = u80000000") (proof (by lia :cert (lt ((0 1) (2 2) (1 2))))))

		# -- The shape of the word

		(def F local lzSym ((Y X N class) (dummy m set)) wff #"E. m (X = lp_sym m /\ pr m N e. Y)")
		(def F local lzOdd ((Y X N H class)) wff
			(flat #"H = u2 /\ (N = mz /\ X = lm_nil \/ (N = u1 /\ X = lm_false \/ N = u2 /\ X = lp_true)) \/
				(H = u1 /\ X = lm_prim N \/ H = mz /\ lzSym Y X N)"))
		(def F local lzOddAt ((Y X W N H class)) wff (str "((pNat N /\\ (pNat H /\\ paLT H u4)) /\\ W = " odd-n ") /\\ lzOdd Y X N H"))
		(def F local lzSomeOdd ((Y X W N class) (dummy h set)) wff #"E. h lzOddAt Y X W N h")
		(def F local lzInt ((X W N class)) wff #"X = lp_nat N /\ W = pMul u2 N \/ X = lp_neg N /\ pAdd W (pMul u2 (ms N)) = u80000000")
		(def F local lzShape ((Y X W class) (dummy n set)) wff #"E. n (lzSomeOdd Y X W n \/ (pNat n /\ paLT n u20000000) /\ lzInt X W n)")
		(theorem F lzOddAtC ((Y X W N K H J class)) #"N = K /\ H = J -> (lzOddAt Y X W N H <-> lzOddAt Y X W K J)" (proof (by congr)))
		(theorem F lzOddIn ((Q wff) (Y X W N H class) (hN #"xSet N") (hH #"xSet H") (p #"Q -> lzOddAt Y X W N H")) #"Q -> lzShape Y X W"
			(put-as 'n 'hN `(orld ,(put-as 'h 'hH `(mpbird (Lsyl lzOddAtC (iand ,(snd 'anl) anr)) (Lsyl p ,(up 2)))))))
		(theorem F lzIntIn ((Y X W class) (bound n set)) #"(pNat n /\ paLT n u20000000) /\ lzInt X W n -> lzShape Y X W" '(Lsyl (!! iex n) (orrd Lid)))

		(define (at-text w n h) (str "W = " w " -> (pNat " n " /\\ (pNat " h " /\\ paLT " h " u4)) /\\ W = pAdd (pMul u8 " n ") (pAdd (pMul u2 " h ") u1)"))
		(theorem F lzAtNil ((W class)) (at-text "Tb1 u2" "mz" "u2") (proof (by lia :cert (#false ((0 1))))))
		(theorem F lzAtFalse ((W class)) (at-text "Tb1 (Tb0 (Tb1 u1))" "u1" "u2") (proof (by lia :cert (#false ((0 1))))))
		(theorem F lzAtTrue ((W class)) (at-text "Tb1 (Tb0 (Tb1 u2))" "u2" "u2") (proof (by lia :cert (#false ((0 1))))))
		(theorem F lzAtPrim ((N W class)) (str "pNat N /\\ " (at-text "pAdd (pMul u8 N) (Tb1 u1)" "N" "u1")) (proof (by lia :cert (#false ((0 1))))))
		(theorem F lzAtSym ((N W class)) (str "pNat N /\\ " (at-text "pAdd (pMul u8 N) u1" "N" "mz")) (proof (by lia :cert (#false ((0 1))))))

		(define named #"E. m ((X = lp_sym m /\ pr m n e. Y) /\ W = pAdd (pMul u8 n) u1)")
		(theorem F lzNamedOdd ((Y X W class) (n set) (bound m set)) (str "pNat n /\\ " named " -> lzShape Y X W")
			`(impcom (!! eex m (expcom
				(lzOddIn xSetS ,(num 0) (iand (Lsyl lzAtSym (iand anl ,(snd 'anr))) (orrd (orrd (iand ,refl (Lsyl (!! iex m) ,(fst 'anr)))))))))))
		(theorem F lzShapeSome ((Y X W class) (bound n m set))
			(str "pNat n /\\ ((X = lm_prim n /\\ W = pAdd (pMul u8 n) (Tb1 u1) \\/ " named ") \\/ "
				"paLT n u20000000 /\\ (X = lp_nat n /\\ W = pMul u2 n \\/ X = lp_neg n /\\ pAdd W (pMul u2 (ms n)) = u80000000)) -> lzShape Y X W")
			(split 'anr
				(split 'anr
					`(lzOddIn xSetS ,(num 1) (iand (Lsyl lzAtPrim (iand ,(fst (up 2)) ,(snd 'anr))) (orrd (orld (iand ,refl ,(fst 'anr))))))
					`(Lsyl (!! lzNamedOdd m) (iand ,(fst (up 2)) anr)))
				`(Lsyl (!! lzIntIn n) (iand (iand ,(fst 'anl) ,(fst 'anr)) ,(snd 'anr)))))
		(theorem F lzShapeOf ((Y X W class)) #"lz_small Y X W -> lzShape Y X W"
			(let ((const (λ (n at which) `(lzOddIn ,(num n) ,(num 2) (iand (Lsyl ,at anr) (orld (iand ,refl ,(which `(iand ,refl anl)))))))))
				`(Lsyl
					(eori
						(eori ,(const 0 'lzAtNil (λ (p) `(orld ,p)))
							(eori ,(const 1 'lzAtFalse (λ (p) `(orrd (orld ,p)))) ,(const 2 'lzAtTrue (λ (p) `(orrd (orrd ,p))))))
						(!! eex n (!! lzShapeSome n m)))
					anr)))

		# -- 2 values with 1 word

		(theorem F lzSymE ((Y X N class) (bound m set)) #"lzSym Y X N -> E. m (X = lp_sym m /\ pr m N e. Y)" 'Lid)
		(theorem F lzSymC ((X U class)) #"X = U -> lp_sym X = lp_sym U" (proof (by congr)))
		(theorem F lzNatC ((X U class)) #"X = U -> lp_nat X = lp_nat U" (proof (by congr)))
		(theorem F lzNegC ((X U class)) #"X = U -> lp_neg X = lp_neg U" (proof (by congr)))
		# X = U from X = A, A = B and U = B
		(define (through a c b) `(mEqTrd ,a (mEqTrd ,c (opsSym ,b))))
		(theorem F lzSymOnce ((Y X U class) (bound m n k set)) #"lz_oneName Y /\ (lzSym Y X k /\ lzSym Y U k) -> X = U"
			(uses '(m) `(Lsyl (!! lzSymE m) ,(fst 'anr))
				(uses '(n) `(Lsyl (!! lzSymE n) ,(snd (snd 'anl)))
					(through (fst (snd 'anl))
						`(Lsyl lzSymC (Lmpd (iand ,(snd (snd 'anl)) ,(snd 'anr)) (Lsyl (!! lzOneAt m n k) ,(fst (up 2)))))
						(fst 'anr)))))
		# the cases of a disjunction of 3 in the context of depth D; LEAF gets the number of the case and its depth
		(define (three p d leaf) (split p (leaf 0 (+ d 1)) (split 'anr (leaf 1 (+ d 2)) (leaf 2 (+ d 2)))))
		(define (from d l p) (if (= d l) p `(Lsyl ,p ,(up (- d l)))))
		# both are the same one of 3: VALUES are the numbers that say which, SAME proves the goal
		(define (both p q d values same)
			(three (from d 0 p) d
				(λ (i a)
					(three (from a 0 q) a
						(λ (j b)
							(let ((x (from b a 'anr)))
								(if (= i j) (same i x 'anr b)
									`(sylc absurd (La1i ,(ne (list-ref values i) (list-ref values j))) ,(tr2 (fst x) (fst 'anr))))))))))
		(define (same-value i x y d) `(mEqTrd ,(snd x) (opsSym ,(snd y))))
		(theorem F lzConstOnce ((X U N class))
			(let ((const (λ (x) (str "(N = mz /\\ " x " = lm_nil \\/ (N = u1 /\\ " x " = lm_false \\/ N = u2 /\\ " x " = lp_true))"))))
				(str (const "X") " /\\ " (const "U") " -> X = U"))
			(both 'anl 'anr 0 '(0 1 2) same-value))
		(theorem F lzOddOnce ((Y X U H class) (bound m n k set)) #"lz_oneName Y /\ (lzOdd Y X k H /\ lzOdd Y U k H) -> X = U"
			(both (fst 'anr) (snd 'anr) 0 '(2 1 0)
				(λ (i x y d)
					(case i
						((0) `(Lsyl lzConstOnce (iand ,(snd x) ,(snd y))))
						((1) (same-value i x y d))
						(else `(Lsyl (!! lzSymOnce m n k) (iand ,(from d 0 'anl) (iand ,(snd x) ,(snd y)))))))))
		(theorem F lzSomeOddE ((Y X W N class) (bound h set)) #"lzSomeOdd Y X W N -> E. h lzOddAt Y X W N h" 'Lid)
		(theorem F lzOddC ((Y X N K H J class)) #"N = K /\ H = J -> (lzOdd Y X N H <-> lzOdd Y X K J)" (proof (by congr)))
		(theorem F lzOddOdd ((Y X U W class) (n set) (bound m o h j k set)) #"lz_oneName Y /\ (lzSomeOdd Y X W n /\ lzSomeOdd Y U W k) -> X = U"
			(uses '(h) `(Lsyl (!! lzSomeOddE h) ,(fst 'anr))
				(uses '(j) `(Lsyl (!! lzSomeOddE j) ,(snd (snd 'anl)))
					(let ((x (snd 'anl)) (y 'anr))
						`(Lsyl (!! lzOddOnce m o k)
							(iand ,(fst (up 2))
								(iand
									(mpbid (Lsyl lzOddC (Lsyl lzOddSame (iand (iand ,(fst (fst x)) ,(fst (fst y))) ,(tr2 (snd (fst x)) (snd (fst y)))))) ,(snd x))
									,(snd y))))))))
		(theorem F lzOddNot ((Q wff) (Y X U W class) (n k set) (bound h set)) #"lzSomeOdd Y X W n /\ (pNat k /\ lzInt U W k) -> Q"
			(uses '(h) '(Lsyl (!! lzSomeOddE h) anl)
				(let* ((nats (λ (d) (let ((x (fst (fst (snd (up d)))))) `(iand (iand ,(fst x) ,(fst (snd x))) ,(fst (snd (fst (up d))))))))
						(is (λ (d) (snd (fst (snd (up d)))))))
					(split (snd (snd 'anl))
						`(sylc absurd (Lsyl lzEven (iand ,(snd (nats 1)) ,(fst `(Lsyl lzSumNat ,(nats 1))))) (Lsyl lzNatEven (iand ,(nats 1) (iand ,(is 1) ,(snd 'anr)))))
						`(sylc absurd (Lsyl lzEven (iand (La1i lzTopNat) ,(snd `(Lsyl lzSumNat ,(nats 1)))))
							(Lsyl lzNegEven (iand ,(nats 1) (iand ,(is 1) ,(snd 'anr)))))))))
		(theorem F lzIntOnce ((X U W N K class)) (str "pNat W /\\ (" ints "(lzInt X W N /\\ lzInt U W K)) -> X = U")
			(let* ((two (λ (d) (fst (snd (up d))))) (turned (λ (d) `(iand ,(snd (two d)) ,(fst (two d)))))
					(equal (λ (thm x y) `(Lsyl lzEqual (iand (iand ,(fst (fst (two 2))) ,(fst (snd (two 2)))) (iand ,x ,y)))))
					(x (snd (snd 'anl))) (y (snd 'anr)) (deep (λ (p) `(Lsyl ,p anl))))
				(split (fst (snd 'anr))
					(split (snd (snd (snd 'anl)))
						(through (fst (snd 'anl))
							`(Lsyl lzNatC ,(equal 'lzNatNat
								(refuted 'lzNatNat `(iand ,(two 3) (iand anr ,(deep x))) (deep y))
								(refuted 'lzNatNat `(iand ,(turned 3) (iand anr ,(deep y))) (deep x))))
							(fst 'anr))
						`(sylc absurd (Lsyl lzNatNeg (iand ,(two 2) ,x)) ,y))
					(split (snd (snd (snd 'anl)))
						`(sylc absurd (Lsyl lzNatNeg (iand ,(turned 2) ,y)) ,x)
						(through (fst (snd 'anl))
							`(Lsyl lzNegC ,(equal 'lzNegNeg
								(refuted 'lzNegNeg `(iand ,(two 3) (iand anr (iand ,(fst (up 3)) ,(deep x)))) (deep y))
								(refuted 'lzNegNeg `(iand ,(turned 3) (iand anr (iand ,(fst (up 3)) ,(deep y)))) (deep x))))
							(fst 'anr))))))
		(theorem F lzShapeE ((Y X W class) (bound n set)) #"lzShape Y X W -> E. n (lzSomeOdd Y X W n \/ (pNat n /\ paLT n u20000000) /\ lzInt X W n)" 'Lid)
		(theorem F lzShapeOnce ((Y X U W class) (bound n k m o h j set)) #"(lz_oneName Y /\ pNat W) /\ (lzShape Y X W /\ lzShape Y U W) -> X = U"
			(uses '(n) `(Lsyl (!! lzShapeE n) ,(fst 'anr))
				(uses '(k) `(Lsyl (!! lzShapeE k) ,(snd (snd 'anl)))
					(let ((one (fst (fst (up 4)))) (word (snd (fst (up 4)))) (x (snd 'anl)) (y 'anr))
						(split (snd 'anl)
							(split (snd 'anl)
								`(Lsyl (!! lzOddOdd m o h j k) (iand ,one (iand ,x ,y)))
								`(Lsyl (!! lzOddNot h) (iand ,x (iand ,(fst (fst y)) ,(snd y)))))
							(split (snd 'anl)
								`(opsSym (Lsyl (!! lzOddNot h) (iand ,y (iand ,(fst (fst x)) ,(snd x)))))
								`(Lsyl lzIntOnce (iand ,word (iand (iand ,(fst x) ,(fst y)) (iand ,(snd x) ,(snd y)))))))))))
		(theorem F pub lz_smallOnce ((Y V U W class)) #"lz_oneName Y /\ pNat W -> lz_small Y V W /\ lz_small Y U W -> V = U"
			`(exp (Lsyl (!! lzShapeOnce n k m o h j) (iand anl (iand (Lsyl lzShapeOf ,(fst 'anr)) (Lsyl lzShapeOf ,(snd 'anr)))))))))
