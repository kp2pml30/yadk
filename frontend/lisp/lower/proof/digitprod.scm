# The numbers behind the loops of the product of digits
(define-library (frontend lisp lower proof digitprod)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(frontend sx baseline proof tac)
		(only (frontend lisp dialect every) every induct)
		(prefix (only (frontend lisp lower proof digitat) F) frontend/lisp/lower/proof/digitat:)
		(prefix (only (frontend lisp lower proof digitsof) F) frontend/lisp/lower/proof/digitsof:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/digitprod"))
		(import-unit F frontend/lisp/lower/proof/digitat:F)
		(import-unit F frontend/lisp/lower/proof/digitsof:F)
		(define V 'xSetS)
		(define nat0 `(La1i ,(bkM-nat 0)))
		(define base '(La1i lzBaseNat))
		(define weight '(La1i lzWeightNat))
		(define (mul a b) `(sylc pMulNat ,a ,b))
		(define (add a b) `(sylc pAddNat ,a ,b))
		(define (sym p) `(opsSym ,p))
		(define (tr . l) (let loop ((l l)) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(loop (cdr l))))))
		(define (on-left p) `(Lsyl Taddeq1 ,p))
		(define (on-right p) `(Lsyl Taddeq2 ,p))
		(define (times-left p) `(Lsyl Tmuleq1 ,p))
		(define (times-right p) `(Lsyl Tmuleq2 ,p))
		(define (value digits) `(Lsyl ,(pth 'anr 'anl) (Lsyl lz_digitsNat ,digits)))
		(define (count digits) `(Lsyl anl (Lsyl lz_digitsNat ,digits)))
		(define (digit-nat digit) `(Lsyl ,(pth 'anl 'anr 'anl) ,digit))

		(theorem F lmpDigitsC ((D N M X Z class)) #"N = M /\ X = Z -> (lz_digits D N X <-> lz_digits D M Z)" (proof (by congr)))
		(theorem F lmpDigitC ((D I J X Z class)) #"I = J /\ X = Z -> (lz_digitAt D I X <-> lz_digitAt D J Z)" (proof (by congr)))
		(define (recount n x digits) `(mpbid (Lsyl lmpDigitsC (iand ,n ,x)) ,digits))

		# -- Another digit at the place I makes another number

		(def F local lmpSwapped ((E K U X Z W class) (dummy w set)) wff #"E. w (lz_digits E K w /\ pAdd w (pMul X W) = pAdd U (pMul Z W))")
		(theorem F lmpSwappedE ((E K U X Z W class) (bound w set)) #"lmpSwapped E K U X Z W -> E. w (lz_digits E K w /\ pAdd w (pMul X W) = pAdd U (pMul Z W))" 'Lid)
		(theorem F lmpSwappedI ((E K U X Z W class) (bound w set)) #"E. w (lz_digits E K w /\ pAdd w (pMul X W) = pAdd U (pMul Z W)) -> lmpSwapped E K U X Z W" 'Lid)
		(theorem F lmpSwappedC ((E K U X Z W A class) (w set)) #"w = A -> (lz_digits E K w /\ pAdd w (pMul X W) = pAdd U (pMul Z W) <-> lz_digits E K A /\ pAdd A (pMul X W) = pAdd U (pMul Z W))" (proof (by congr)))
		(theorem F lmpSwappedIn ((E K U X Z W A class) (bound w set)) #"lz_digits E K A /\ pAdd A (pMul X W) = pAdd U (pMul Z W) -> lmpSwapped E K U X Z W"
			`(!! opsUseNat w ,(value 'anl) (Lsyl (!! lmpSwappedI w) ,(ex '(w) '(mpbird (Lsyl lmpSwappedC (Lsyl anr anr)) anl)))))
		(theorem F lmpNone ((I class) (Q wff)) #"pNat I /\ paLT I mz -> Q" `(sylc absurd (Lsyl ordZeroLeast anl) anr))
		(theorem F lmpSucOnce ((I K class)) #"(pNat I /\ pNat K) /\ ms I = ms K -> I = K" (proof (by lia :cert ((0 1)))))
		(theorem F lmpBefore ((I K class)) #"((pNat I /\ pNat K) /\ paLT I (ms K)) /\ ~ I = K -> paLT I K"
			(let ((i (pth 'anl 'anl 'anl)))
				(split `(sylc ordSuccBound ,i ,(pth 'anl 'anr))
					`(sylc absurd ,(pth (up 1) 'anr) (Lsyl lmpSucOnce (iand ,(pth (up 1) 'anl 'anl) anr)))
					`(mpbid (sylc ordSucc ,(pth (up 1) 'anl 'anl 'anl) ,(pth (up 1) 'anl 'anl 'anr)) anr))))
		(theorem F lmpTurn ((S U W class)) #"(pNat S /\ pNat U) /\ pNat W -> pAdd (pAdd S U) W = pAdd (pAdd S W) U" (proof (by lia)))
		(theorem F lmpSwapSum ((S R T X Z class)) #"((pNat S /\ pNat R) /\ (pNat T /\ (pNat X /\ pNat Z))) /\ pAdd S X = pAdd R Z -> pAdd (pAdd S T) X = pAdd (pAdd R T) Z" (proof (by lia :cert ((0 1)))))
		(define swap-given #"(lz_digitAt D I X /\ lz_digitAt E I Z) /\ lz_digitsBut D E I")
		(define F (every F 'lmpSwap '(D E I X Z) '(u) (λ (k u) (str "lz_digits D " k " " u " /\\ paLT I " k " -> lmpSwapped E " k " " u " X Z (lz_weight I)"))))
		(theorem F lmpSwap0 ((D E I X Z class) (u set)) (str swap-given #" -> (lz_digits D mz u /\ paLT I mz -> lmpSwapped E mz u X Z (lz_weight I))")
			`(exp (Lsyl lmpNone (iand ,(pth 'anl 'anl 'anl 'anl 'anl) (Lsyl anr anr)))))
		(theorem F lmpSwapS ((D E I X Z class) (u k set) (bound u1 x c w w1 set)) (str "((" swap-given #") /\ pNat k) /\ lmpSwapAll D E I X Z k -> (lz_digits D (ms k) u /\ paLT I (ms k) -> lmpSwapped E (ms k) u X Z (lz_weight I))")
			`(exp ,(uses '(x c) `(Lsyl (!! lz_digitsLast x c) (iand ,(pth 'anl 'anl 'anr) ,(pth 'anr 'anl)))
				(let*
					((g (λ (d) (pth (up d) 'anl 'anl 'anl))) (nat-k (λ (d) (pth (up d) 'anl 'anl 'anr))) (loop (λ (d) (pth (up d) 'anl 'anr))) (less (λ (d) (pth (up d) 'anr 'anr)))
						(at-d (λ (d) (pth (g d) 'anl 'anl))) (at-e (λ (d) (pth (g d) 'anl 'anr))) (but (λ (d) (pth (g d) 'anr))) (nat-i (λ (d) (pth (at-d d) 'anl 'anl)))
						(low (λ (d) (pth (at d 1) 'anl 'anl))) (last (λ (d) (pth (at d 1) 'anl 'anr))) (is (λ (d) (snd (at d 1)))) (part (λ (digit) (mul (digit-nat digit) weight))))
					(split '(La1i em)
						(let*
							((d 2) (same 'anr) (w-same `(Lsyl lzWeightC ,(sym same))) (c-is `(Lsyl lz_digitOnce (iand (mpbird (Lsyl lmpDigitC (iand ,same ,refl)) ,(last d)) ,(at-d d))))
								(kept `(Lsyl lz_digitsKeep (iand (Lsyl lz_digitsButSame (iand ,(but d) (iand ,(nat-i d) (mpbird (noteqd (Lsyl word_ltCongL ,same)) (Lsyl ordIrrefl ,(nat-k d)))))) ,(low d)))))
							`(Lsyl (!! lmpSwappedIn w) (iand
								(Lsyl lz_digitsMore (iand ,kept (mpbid (Lsyl lmpDigitC (iand ,same ,refl)) ,(at-e d))))
								,(tr (on-left (on-right (times-right w-same))) `(Lsyl lmpTurn (iand (iand ,(value (low d)) ,(part (at-e d))) ,(part (at-d d))))
									(on-left (sym (tr (is d) (on-right (tr (times-left c-is) (times-right w-same))))))))))
						(let*
							((before `(Lsyl lmpBefore (iand (iand (iand ,(nat-i 2) ,(nat-k 2)) ,(less 2)) anr))))
							(uses '(w) `(Lsyl (!! lmpSwappedE w) (Lmpd (iand ,(low 2) ,before) (Lsyl (!! lmpSwapAt u1 ,V) ,(loop 2))))
								`(Lsyl (!! lmpSwappedIn w1) (iand
									(Lsyl lz_digitsMore (iand ,(fst 'anr) (Lsyl lz_digitButAt (iand ,(but 3) (iand (mtd ,(at 3 2) (exp (opsSym anr))) ,(last 3))))))
									,(tr `(Lsyl lmpSwapSum (iand (iand (iand ,(value (fst 'anr)) ,(value (low 3))) (iand ,(part (last 3)) (iand ,(part (at-d 3)) ,(part (at-e 3))))) ,(snd 'anr)))
										(on-left (sym (is 3)))))))))))))
		(define F (induct F 'lmpSwap '((D E I X Z class)) '(D E I X Z) '(u) '(u1 x c w w1) (str "(" swap-given ")") 'lmpSwap0 '(!! lmpSwapS u1 x c w w1)))
		(theorem F lmpSwap ((D E I X Z N class) (u set) (bound j k v u1 x c w w1 set)) (str "(" swap-given #") /\ (lz_digits D N u /\ paLT I N) -> lmpSwapped E N u X Z (lz_weight I)")
			`(Lmpd anr (Lsyl (!! lmpSwapAt v ,V) (Lmpd ,(count (pth 'anr 'anl)) (Lsyl (!! lmpSwapOf j k v u1 x c w w1) anl)))))

		# -- The products of a round

		(theorem F lmpCarry ((Q Z W B class)) #"((pNat Q /\ pNat Z) /\ pNat W) /\ pNat B -> pMul (pAdd (pMul B Q) Z) W = pAdd (pMul Q (pMul W B)) (pMul Z W)"
			(let ((q (pth 'anl 'anl 'anl)) (z (pth 'anl 'anl 'anr)) (w (pth 'anl 'anr)) (b 'anr))
				(tr `(Daddmul ,(mul b q) ,z ,w) (on-left (tr (times-left `(Dmulcom ,b ,q)) `(Dmulass ,q ,b ,w) (times-right `(Dmulcom ,b ,w)))))))
		(theorem F lmpSum ((A X C W class)) #"((pNat A /\ pNat X) /\ pNat C) /\ pNat W -> pMul (pAdd (pAdd A X) C) W = pAdd (pAdd (pMul A W) (pMul X W)) (pMul C W)"
			(let ((a (pth 'anl 'anl 'anl)) (x (pth 'anl 'anl 'anr)) (c (pth 'anl 'anr)))
				(tr `(Daddmul ,(add a x) ,c anr) (on-left `(Daddmul ,a ,x anr)))))
		(theorem F lmpMore ((S A P Y W class)) #"((pNat S /\ pNat A) /\ (pNat P /\ pNat Y)) /\ pNat W -> pMul (pMul (pAdd S (pMul A P)) Y) W = pAdd (pMul (pMul S Y) W) (pMul (pMul A Y) (pMul P W))"
			(let ((s (pth 'anl 'anl 'anl)) (a (pth 'anl 'anl 'anr)) (p (pth 'anl 'anr 'anl)) (y (pth 'anl 'anr 'anr)))
				(tr (times-left (tr `(Daddmul ,s ,(mul a p) ,y) (on-right (tr `(Dmulass ,a ,p ,y) (times-right `(Dmulcom ,p ,y)) (sym `(Dmulass ,a ,y ,p))))))
					`(Daddmul ,(mul s y) ,(mul (mul a y) p) anr) (on-right `(Dmulass ,(mul a y) ,p anr)))))
		(theorem F lmpGather ((U R V S L XW ZW TW QW AW CW class))
			#"((((pNat U /\ pNat R) /\ (pNat V /\ pNat S)) /\ ((pNat XW /\ pNat ZW) /\ (pNat QW /\ (pNat AW /\ pNat CW)))) /\ (pAdd U XW = pAdd R ZW /\ pAdd R CW = pAdd V S)) /\ ((TW = pAdd QW ZW /\ TW = pAdd (pAdd AW XW) CW) /\ L = pAdd S AW) -> pAdd U QW = pAdd V L"
			(proof (by lia :cert ((1 1) (4 -1) (0 1) (2 -1) (3 1)))))

		# -- A column

		(define (column s r) (str "((lz_digits E I " s #" /\ lz_digits D M " r #") /\ pAdd " r " (pMul C (lz_weight (pAdd I J))) = pAdd V (pMul (pMul " s " Y) (lz_weight J)))"))
		(define some-column (str "E. s E. r " (column "s" "r")))
		(def F lz_multiplied ((E D M J Y V C I class) (dummy s r set)) wff some-column)
		(theorem F lmpMultE ((E D M J Y V C I class) (bound s r set)) (str "lz_multiplied E D M J Y V C I -> " some-column) 'Lid)
		(theorem F lmpMultI ((E D M J Y V C I class) (bound s r set)) (str some-column " -> lz_multiplied E D M J Y V C I") 'Lid)
		(theorem F lmpMultC ((E D M J Y V C I S R class) (s r set)) (str #"s = S /\ r = R -> (" (column "s" "r") " <-> " (column "S" "R") ")") (proof (by congr)))
		(theorem F lmpMultIn ((E D M J Y V C I S R class) (bound s r set)) (str (column "S" "R") " -> lz_multiplied E D M J Y V C I")
			`(!! opsUseNat s ,(value (pth 'anl 'anl)) (!! opsUseNat r (Lsyl ,(value (pth 'anl 'anr)) anl)
				(Lsyl (!! lmpMultI s r) ,(ex '(s r) `(mpbird (Lsyl lmpMultC (iand ,(snd (at 2 1)) ,(snd (at 2 2)))) ,(up 2)))))))
		(theorem F lmpMultNone ((E D M J Y V class) (bound s r set)) #"(pNat J /\ pNat Y) /\ lz_digits D M V -> lz_multiplied E D M J Y V mz mz"
			`(Lsyl (!! lmpMultIn s r) (iand (iand (La1i lz_digitsNone) anr)
				,(on-right (tr `(Dmul01 ,weight) (sym (tr (times-left `(Dmul01 ,(pth 'anl 'anr))) `(Dmul01 ,weight))))))))
		(theorem F pub lz_multipliedNone ((E D M J Y V class)) #"(pNat J /\ pNat Y) /\ lz_digits D M V -> lz_multiplied E D M J Y V mz mz" (named '(!! lmpMultNone q1 q2)))
		(theorem F lmpSuc ((I J class)) #"pNat I /\ pNat J -> pAdd (ms I) J = ms (pAdd I J)" (proof (by lia)))
		(define next-given (str #"(((pNat I /\ pNat J) /\ ((pNat Y /\ pNat V) /\ (pNat C /\ pNat Q))) /\ lz_multiplied E D M J Y V C I) /\ "
			#"(((lz_digitAt E I A /\ lz_digitAt D (pAdd I J) X) /\ (lz_digitAt G (pAdd I J) Z /\ lz_digitsBut D G (pAdd I J))) /\ "
			#"(paLT (pAdd I J) M /\ pAdd (pAdd (pMul A Y) X) C = pAdd (pMul lz_base Q) Z))"))
		(theorem F lmpMultNext ((E D G M J Y V C I A X Z Q class) (bound s r w j k v u1 x c w1 s1 r1 set)) (str next-given " -> lz_multiplied E G M J Y V Q (ms I)")
			(let*
				((get (λ (d . path) (apply pth (cons (up d) path)))) (nat-ij (λ (d) (get d 'anl 'anl 'anl))) (digit (λ (d . path) (apply get (append (list d 'anr 'anl) path)))))
				(uses '(s r) `(Lsyl (!! lmpMultE s r) ,(get 0 'anl 'anr)) (uses '(w)
					`(Lsyl (!! lmpSwappedE w) (Lsyl (!! lmpSwap j k v u1 x c w w1) (iand (iand (iand ,(digit 1 'anl 'anr) ,(digit 1 'anr 'anl)) ,(digit 1 'anr 'anr)) (iand ,(pth 'anr 'anl 'anr) ,(get 1 'anr 'anr 'anl)))))
					(let*
						((nats (λ path (apply get (append '(2 anl anl anr) path)))) (y (nats 'anl 'anl)) (v (nats 'anl 'anr)) (c (nats 'anr 'anl)) (q (nats 'anr 'anr)) (i (fst (nat-ij 2)))
							(a (digit-nat (digit 2 'anl 'anl))) (x (digit-nat (digit 2 'anl 'anr))) (z (digit-nat (digit 2 'anr 'anl)))
							(low (pth (at 2 1) 'anl 'anl)) (s (value low)) (r (value (pth (at 2 1) 'anl 'anr))) (u (value (fst 'anr)))
							(w-next (tr `(Lsyl lzWeightC (Lsyl lmpSuc ,(nat-ij 2))) `(Lsyl lzWeightNext ,(add i (snd (nat-ij 2)))))))
						`(Lsyl (!! lmpMultIn s1 r1) (iand (iand (Lsyl lz_digitsMore (iand ,low ,(digit 2 'anl 'anl))) ,(fst 'anr))
							,(tr (on-right (times-right w-next))
								`(Lsyl lmpGather (iand
									(iand
										(iand (iand (iand ,u ,r) (iand ,v ,(mul (mul s y) weight)))
											(iand (iand ,(mul x weight) ,(mul z weight)) (iand ,(mul q (mul weight base)) (iand ,(mul (mul a y) weight) ,(mul c weight)))))
										(iand ,(snd 'anr) ,(snd (at 2 1))))
									(iand
										(iand ,(tr (times-left (get 2 'anr 'anr 'anr)) `(Lsyl lmpCarry (iand (iand (iand ,q ,z) ,weight) ,base)))
											(Lsyl lmpSum (iand (iand (iand ,(mul a y) ,x) ,c) ,weight)))
										,(tr `(Lsyl lmpMore (iand (iand (iand ,s ,a) (iand ,weight ,y)) ,weight)) (on-right (times-right (sym `(Lsyl lzWeightAdd ,(nat-ij 2)))))))))))))))))
		(theorem F pub lz_multipliedNext ((E D G M J Y V C I A X Z Q class)) (str next-given " -> lz_multiplied E G M J Y V Q (ms I)")
			(named '(!! lmpMultNext q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12)))

		# -- A row

		(define some-row #"E. t (lz_digits F J t /\ lz_digits D (pAdd N J) (pMul A t))")
		(def F lz_product ((F D N A J class) (dummy t set)) wff some-row)
		(theorem F lmpProdE ((F D N A J class) (bound t set)) (str "lz_product F D N A J -> " some-row) 'Lid)
		(theorem F lmpProdI ((F D N A J class) (bound t set)) (str some-row " -> lz_product F D N A J") 'Lid)
		(theorem F lmpProdC ((F D N A J T class) (t set)) #"t = T -> (lz_digits F J t /\ lz_digits D (pAdd N J) (pMul A t) <-> lz_digits F J T /\ lz_digits D (pAdd N J) (pMul A T))" (proof (by congr)))
		(theorem F lmpProdIn ((F D N A J T class) (bound t set)) #"lz_digits F J T /\ lz_digits D (pAdd N J) (pMul A T) -> lz_product F D N A J"
			`(!! opsUseNat t ,(value 'anl) (Lsyl (!! lmpProdI t) ,(ex '(t) '(mpbird (Lsyl lmpProdC (Lsyl anr anr)) anl)))))
		(theorem F lmpProdNone ((F D N A class) (bound t set)) #"pNat A /\ lz_digits D N mz -> lz_product F D N A mz"
			`(Lsyl (!! lmpProdIn t) (iand (La1i lz_digitsNone) ,(recount (sym `(Dadd02 ,(count 'anr))) (sym '(Dmul02 anl)) 'anr))))
		(theorem F pub lz_productNone ((F D N A class)) #"pNat A /\ lz_digits D N mz -> lz_product F D N A mz" (named '(!! lmpProdNone q1)))
		(define row-given (str #"((lz_digits E N A /\ lz_digits F J t) /\ lz_digitAt F J Y) /\ "
			#"(lz_multiplied E D (pAdd N J) J Y (pMul A t) C N /\ (lz_digitAt G (pAdd N J) C /\ lz_digitsBut D G (pAdd N J)))"))
		(theorem F lmpSucLast ((N J class)) #"pNat N /\ pNat J -> ms (pAdd N J) = pAdd N (ms J)" (proof (by lia)))
		(theorem F lmpProdNext ((E F D G N A J Y C class) (t set) (bound s r t1 set)) (str row-given " -> lz_product F G N A (ms J)")
			(uses '(s r) `(Lsyl (!! lmpMultE s r) ,(pth 'anr 'anl))
				(let*
					((get (λ path (apply pth (cons (up 1) path)))) (digits-a (get 'anl 'anl 'anl)) (digits-t (get 'anl 'anl 'anr)) (digit (get 'anl 'anr)) (g (get 'anr 'anr))
						(n (count digits-a)) (j (count digits-t)) (a (value digits-a)) (t (value digits-t)) (y (digit-nat digit)) (same `(Lsyl lz_digitsOnce (iand ,(pth 'anr 'anl 'anl) ,digits-a)))
						(kept `(Lsyl lz_digitsKeep (iand (Lsyl lz_digitsButSame (iand ,(snd g) (iand ,(add n j) (Lsyl ordIrrefl ,(add n j))))) ,(pth 'anr 'anl 'anr)))))
					`(Lsyl (!! lmpProdIn t1) (iand (Lsyl lz_digitsMore (iand ,digits-t ,digit))
						,(recount `(Lsyl lmpSucLast (iand ,n ,j))
							(tr (snd 'anr) (on-right (tr (times-left (times-left same)) `(Dmulass ,a ,y ,weight))) (sym `(Dmuladd ,a ,t ,(mul y weight))))
							`(Lsyl lz_digitsMore (iand ,kept ,(fst g)))))))))
		(theorem F pub lz_productNext ((E F D G N A J Y C class) (t set)) (str row-given " -> lz_product F G N A (ms J)") (named '(!! lmpProdNext q1 q2 q3)))
		(theorem F lmpProdEnd ((F D N A J B class) (bound t set)) #"lz_product F D N A J /\ lz_digits F J B -> lz_digits D (pAdd N J) (pMul A B)"
			(uses '(t) '(Lsyl (!! lmpProdE t) anl)
				(recount refl (times-right `(Lsyl lz_digitsOnce (iand ,(fst 'anr) ,(snd (up 1))))) (snd 'anr))))
		(theorem F pub lz_productEnd ((F D N A J B class)) #"lz_product F D N A J /\ lz_digits F J B -> lz_digits D (pAdd N J) (pMul A B)" (named '(!! lmpProdEnd q1)))
))
