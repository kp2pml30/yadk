# The numbers of the loop `off`: a product by 1 digit is taken off a number of digits
(define-library (frontend lisp lower proof takenoff)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(prefix (only (frontend lisp lower proof digitprod) F) frontend/lisp/lower/proof/digitprod:)
		(prefix (only (frontend lisp lower proof ints) F) frontend/lisp/lower/proof/ints:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/takenoff"))
		(import-unit F frontend/lisp/lower/proof/digitprod:F)
		(import-unit F frontend/lisp/lower/proof/ints:F)
		(define V 'xSetS)
		(define weight '(La1i lzWeightNat))
		(define base '(La1i lzBaseNat))
		(define (mul a b) `(sylc pMulNat ,a ,b))
		(define (add a b) `(sylc pAddNat ,a ,b))
		(define (tr . l) (let loop ((l l)) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(loop (cdr l))))))
		(define (sym p) `(opsSym ,p))
		(define (on-left p) `(Lsyl Taddeq1 ,p))
		(define (on-right p) `(Lsyl Taddeq2 ,p))
		(define (times-left p) `(Lsyl Tmuleq1 ,p))
		(define (times-right p) `(Lsyl Tmuleq2 ,p))
		(define (count p) `(Lsyl anl (Lsyl lz_digitsNat ,p)))
		(define (value p) `(Lsyl anl (Lsyl anr (Lsyl lz_digitsNat ,p))))
		(define (digit-nat p) (pth p 'anl 'anr 'anl))

		(define (row s r) (str "((lz_digits B I " s #" /\ lz_digits D M " r #") /\ pAdd " r " (pMul (pMul " s " Y) (lz_weight J)) = pAdd V (pMul C (lz_weight (pAdd I J))))"))
		(define some-row (str "E. s E. r " (row "s" "r")))
		(def F lz_takenOff ((B D M J Y V C I class) (dummy s r set)) wff some-row)
		(theorem F ltoE ((B D M J Y V C I class) (bound s r set)) (str "lz_takenOff B D M J Y V C I -> " some-row) 'Lid)
		(theorem F ltoI ((B D M J Y V C I class) (bound s r set)) (str some-row " -> lz_takenOff B D M J Y V C I") 'Lid)
		(theorem F ltoC ((B D M J Y V C I S R class) (s r set)) (str #"s = S /\ r = R -> (" (row "s" "r") " <-> " (row "S" "R") ")") (proof (by congr)))
		(theorem F ltoIn ((B D M J Y V C I S R class) (bound s r set)) (str (row "S" "R") " -> lz_takenOff B D M J Y V C I")
			`(!! opsUseNat s ,(value (pth 'anl 'anl)) (!! opsUseNat r (Lsyl ,(value (pth 'anl 'anr)) anl)
				(Lsyl (!! ltoI s r) ,(ex '(s r) `(mpbird (Lsyl ltoC (iand ,(snd (at 2 1)) ,(snd (at 2 2)))) ,(up 2)))))))
		(theorem F ltoNone ((B D M J Y V class) (bound s r set)) #"(pNat J /\ pNat Y) /\ lz_digits D M V -> lz_takenOff B D M J Y V mz mz"
			`(Lsyl (!! ltoIn s r) (iand (iand (La1i lz_digitsNone) anr)
				,(on-right (tr (times-left `(Dmul01 ,(pth 'anl 'anr))) `(Dmul01 ,weight) (sym `(Dmul01 ,weight)))))))
		(theorem F pub lz_takenOffNone ((B D M J Y V class)) #"(pNat J /\ pNat Y) /\ lz_digits D M V -> lz_takenOff B D M J Y V mz mz" (named '(!! ltoNone q1 q2)))

		(theorem F ltoGather ((U R V S L XW ZW TW QW AW CW class))
			#"((((pNat U /\ pNat R) /\ (pNat V /\ pNat S)) /\ ((pNat XW /\ pNat ZW) /\ (pNat QW /\ (pNat AW /\ pNat CW)))) /\ (pAdd U XW = pAdd R ZW /\ pAdd R S = pAdd V CW)) /\ ((TW = pAdd QW XW /\ TW = pAdd (pAdd AW CW) ZW) /\ L = pAdd S AW) -> pAdd U L = pAdd V QW"
			(proof (by lia :cert ((1 1) (2 1) (0 1) (4 1) (3 -1)))))
		(define next-given (str #"(((pNat I /\ pNat J) /\ ((pNat Y /\ pNat V) /\ (pNat C /\ pNat Q))) /\ lz_takenOff B D M J Y V C I) /\ "
			#"(((lz_digitAt B I A /\ lz_digitAt D (pAdd I J) X) /\ (lz_digitAt G (pAdd I J) Z /\ lz_digitsBut D G (pAdd I J))) /\ "
			#"(paLT (pAdd I J) M /\ pAdd (pAdd (pMul A Y) C) Z = pAdd (pMul lz_base Q) X))"))
		(theorem F ltoNext ((B D G M J Y V C I A X Z Q class) (bound s r w j k v u1 x c w1 s1 r1 set)) (str next-given " -> lz_takenOff B G M J Y V Q (ms I)")
			(let*
				((get (λ (d . path) (apply pth (cons (up d) path)))) (nat-ij (λ (d) (get d 'anl 'anl 'anl))) (digit (λ (d . path) (apply get (append (list d 'anr 'anl) path)))))
				(uses '(s r) `(Lsyl (!! ltoE s r) ,(get 0 'anl 'anr)) (uses '(w)
					`(Lsyl (!! lmpSwappedE w) (Lsyl (!! lmpSwap j k v u1 x c w w1) (iand (iand (iand ,(digit 1 'anl 'anr) ,(digit 1 'anr 'anl)) ,(digit 1 'anr 'anr)) (iand ,(pth 'anr 'anl 'anr) ,(get 1 'anr 'anr 'anl)))))
					(let*
						((nats (λ path (apply get (append '(2 anl anl anr) path)))) (y (nats 'anl 'anl)) (v (nats 'anl 'anr)) (c (nats 'anr 'anl)) (q (nats 'anr 'anr)) (i (fst (nat-ij 2)))
							(a (digit-nat (digit 2 'anl 'anl))) (x (digit-nat (digit 2 'anl 'anr))) (z (digit-nat (digit 2 'anr 'anl)))
							(low (pth (at 2 1) 'anl 'anl)) (s (value low)) (r (value (pth (at 2 1) 'anl 'anr))) (u (value (fst 'anr)))
							(w-next (tr `(Lsyl lzWeightC (Lsyl lmpSuc ,(nat-ij 2))) `(Lsyl lzWeightNext ,(add i (snd (nat-ij 2)))))))
						`(Lsyl (!! ltoIn s1 r1) (iand (iand (Lsyl lz_digitsMore (iand ,low ,(digit 2 'anl 'anl))) ,(fst 'anr))
							,(tr
								`(Lsyl ltoGather (iand
									(iand
										(iand (iand (iand ,u ,r) (iand ,v ,(mul (mul s y) weight)))
											(iand (iand ,(mul x weight) ,(mul z weight)) (iand ,(mul q (mul weight base)) (iand ,(mul (mul a y) weight) ,(mul c weight)))))
										(iand ,(snd 'anr) ,(snd (at 2 1))))
									(iand
										(iand ,(tr (times-left (get 2 'anr 'anr 'anr)) `(Lsyl lmpCarry (iand (iand (iand ,q ,x) ,weight) ,base)))
											(Lsyl lmpSum (iand (iand (iand ,(mul a y) ,c) ,z) ,weight)))
										,(tr `(Lsyl lmpMore (iand (iand (iand ,s ,a) (iand ,weight ,y)) ,weight)) (on-right (times-right (sym `(Lsyl lzWeightAdd ,(nat-ij 2)))))))))
								(on-right (times-right (sym w-next)))))))))))
		(theorem F pub lz_takenOffNext ((B D G M J Y V C I A X Z Q class)) (str next-given " -> lz_takenOff B G M J Y V Q (ms I)")
			(named '(!! ltoNext q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12)))

		# -- The digit above the product

		(theorem F ltoLeft ((R S V T class)) #"(((pNat R /\ pNat S) /\ (pNat V /\ pNat T)) /\ pAdd R S = pAdd V T) /\ ~ paLT V S -> ~ paLT R T" (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F ltoLastC ((R X W C class)) #"R = X -> (paLT R (pMul C W) <-> paLT X (pMul C W))" (proof (by congr)))
		(theorem F ltoTurnC ((X C W class)) #"pMul W C = pMul C W -> (paLT X (pMul W C) <-> paLT X (pMul C W))" (proof (by congr)))
		(theorem F ltoAmountC ((S A Y J class)) "S = A -> pMul (pMul S Y) (lz_weight J) = pMul (pMul A Y) (lz_weight J)" (proof (by congr)))
		(define fits-given (str #"((lz_takenOff B D (ms (pAdd I J)) J Y V C I /\ lz_digits B I A) /\ lz_digitAt D (pAdd I J) X) /\ "
			#"(((pNat J /\ pNat Y) /\ (pNat V /\ pNat C)) /\ ~ paLT V (pMul (pMul A Y) (lz_weight J)))"))
		(theorem F ltoFits ((B D J Y V C I A X class) (bound s r x c set)) (str fits-given " -> ~ paLT X C")
			(let*
				((get (λ (d . path) (apply pth (cons (up d) path)))) (digit-b (λ (d) (get d 'anl 'anl 'anr))) (nats (λ (d . path) (apply get (append (list d 'anr 'anl) path))))
					(n (λ (d) (add (count (digit-b d)) (nats d 'anl 'anl)))) (a-is (λ (d) `(Lsyl lz_digitsOnce (iand ,(pth (at d 1) 'anl 'anl) ,(digit-b d))))))
				(uses '(s r) `(Lsyl (!! ltoE s r) ,(get 0 'anl 'anl 'anl)) (uses '(x c) `(Lsyl (!! lz_digitsLast x c) (iand ,(n 1) ,(pth 'anr 'anl 'anr)))
					(let*
						((low (pth 'anr 'anl 'anl)) (c-is `(Lsyl lz_digitOnce (iand ,(pth 'anr 'anl 'anr) ,(get 2 'anl 'anr)))) (c (nats 2 'anr 'anr)) (y (nats 2 'anl 'anr)) (r (value (pth (at 2 1) 'anl 'anr))) (s (value (pth (at 2 1) 'anl 'anl)))
							(over `(Lsyl ltoLeft (iand (iand (iand (iand ,r ,(mul (mul s y) weight)) (iand ,(nats 2 'anr 'anl) ,(mul c weight))) ,(snd (at 2 1)))
								(mpbird (noteqd (Lsyl ordLtCongR (Lsyl ltoAmountC ,(a-is 2)))) ,(get 2 'anr 'anr))))))
						`(mtd ,over (exp (mpbird (Lsyl ltoLastC ,(tr (snd (at 3 2)) (on-right (times-left `(Lsyl ,c-is anl)))))
							(mpbid (Lsyl ltoTurnC (Dmulcom ,weight (Lsyl ,c anl)))
								(Lsyl lzDigitOver (iand (iand (iand (Lsyl ,(value low) anl) ,weight) (Lsyl (Lsyl anr (Lsyl anr (Lsyl lz_digitsNat ,low))) anl))
									(iand (Lsyl ,(digit-nat (get 2 'anl 'anr)) anl) anr))))))))))))
		(theorem F pub lz_takenOffFits ((B D J Y V C I A X class)) (str fits-given " -> ~ paLT X C") (named '(!! ltoFits q1 q2 q3 q4)))

		(theorem F ltoRest ((U R V S XW ZW CW class))
			#"(((pNat U /\ pNat R) /\ (pNat V /\ pNat S)) /\ ((pNat XW /\ pNat ZW) /\ pNat CW)) /\ ((pAdd U XW = pAdd R ZW /\ pAdd R S = pAdd V CW) /\ XW = pAdd ZW CW) -> pAdd U S = V" (proof (by lia :cert ((1 1) (0 1) (2 -1)))))
		(define end-given (str #"(lz_takenOff B D M J Y V C I /\ (lz_digits B I A /\ ((pNat J /\ pNat Y) /\ (pNat V /\ pNat C)))) /\ "
			#"(((lz_digitAt D (pAdd I J) X /\ lz_digitAt G (pAdd I J) Z) /\ lz_digitsBut D G (pAdd I J)) /\ (paLT (pAdd I J) M /\ X = pAdd Z C))"))
		(define end-goal #"E. u (lz_digits G M u /\ pAdd u (pMul (pMul A Y) (lz_weight J)) = V)")
		(theorem F ltoEnd ((B D G M J Y V C I A X Z class) (bound u s r j k v u1 x c w w1 set)) (str end-given " -> " end-goal)
			(let ((get (λ (d . path) (apply pth (cons (up d) path)))))
				(uses '(s r) `(Lsyl (!! ltoE s r) ,(get 0 'anl 'anl)) (map-ex '(u)
					`(Lsyl (!! lmpSwappedE u) (Lsyl (!! lmpSwap j k v u1 x c w w1) (iand ,(get 1 'anr 'anl) (iand ,(pth 'anr 'anl 'anr) ,(get 1 'anr 'anr 'anl)))))
					(let*
						((nats (λ path (apply get (append '(2 anl anr anr) path)))) (low (pth (at 2 1) 'anl 'anl)) (x (digit-nat (get 2 'anr 'anl 'anl 'anl))) (z (digit-nat (get 2 'anr 'anl 'anl 'anr))) (c (nats 'anr 'anr)))
						`(iand ,(fst 'anr) ,(tr
							(on-right `(Lsyl ltoAmountC (Lsyl lz_digitsOnce (iand ,(get 2 'anl 'anr 'anl) ,low))))
							`(Lsyl ltoRest (iand
								(iand (iand (iand ,(value (fst 'anr)) ,(value (pth (at 2 1) 'anl 'anr))) (iand ,(nats 'anr 'anl) ,(mul (mul (value low) (nats 'anl 'anr)) weight)))
									(iand (iand ,(mul x weight) ,(mul z weight)) ,(mul c weight)))
								(iand (iand ,(snd 'anr) ,(snd (at 2 1))) ,(tr (times-left (get 2 'anr 'anr 'anr)) `(Daddmul ,z ,c ,weight))))))))))))
		(theorem F pub lz_takenOffEnd ((B D G M J Y V C I A X Z class) (bound u set)) (str end-given " -> " end-goal) (named '(!! ltoEnd u q1 q2 q3 q4 q5 q6 q7 q8 q9 q10)))
))
