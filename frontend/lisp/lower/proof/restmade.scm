# The division from the shift on: a new object for the rest, which begins as the dividend, and 1 for the quotient
(define-library (frontend lisp lower proof restmade)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) run-do)
		(only (frontend sx baseline proof blocks) number-text)
		(only (frontend lisp dialect every) every induct)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp lower proof makes) body-of)
		(only (frontend lisp lower proof lets) const equal64 sum difference branch after then else-of lit)
		(only (frontend lisp lower proof digitops) read-digit)
		(only (frontend lisp lower proof digitloop) object number part goes env-of any word far-place plain made-env shifted)
		(only (frontend lisp lower proof digitnew) to-size new-digits)
		(only (frontend lisp lower proof headed) write-headed)
		(only (frontend lisp lower proof rounds) nat mul add tr sym part-of count value word-at word-low env-by jump to-next)
		(only (frontend lisp lower proof offloop) head-of closed)
		(only (frontend lisp lower proof roundloop) steps)
		(prefix (only (frontend lisp lower proof signless) F) frontend/lisp/lower/proof/signless:)
		(prefix (only (frontend lisp lower proof dividing) F) frontend/lisp/lower/proof/dividing:))
	(export F runs-text answers-text goes-to given-hyps given-names)
	(begin
		(define F (unit "frontend/lisp/lower/proof/restmade"))
		(import-unit F frontend/lisp/lower/proof/signless:F)
		(import-unit F frontend/lisp/lower/proof/dividing:F)
		(define V 'xSetS)
		(define OBJ `(xSetP ,(num 1) ,V))
		(define base '(La1i lzBaseNat))
		(define weight '(La1i lzWeightNat))
		(define state-s "(lm_rt (lm_one XV) XE)")
		(define (goes-to h env n) (str "lz_goes U I T P Y C L " h " M " env " lzb_" (number->string n) " " state-s))

		# -- The end: a quotient and a rest below the divisor are the ones there are

		(theorem F lcyCutC ((X M Q R V class)) "R = V -> (lz_cut X M Q R <-> lz_cut X M Q V)" (proof (by congr)))
		(theorem F lcyCutI ((X M Q R class)) #"X = pAdd (pMul M Q) R /\ paLT R M -> lz_cut X M Q R" 'Lid)
		(theorem F lcySame ((X A B R W class)) #"((pNat A /\ pNat R) /\ pNat W) /\ ((X = pAdd A R /\ X = pAdd B W) /\ B = A) -> W = R" (proof (by lia :cert ((0 1) (1 -1) (2 -1)))))
		(theorem F lcyOnce ((X M Q R C W class) (bound r w set))
			#"((pNat M /\ (pNat Q /\ pNat R)) /\ (pNat C /\ pNat W)) /\ (lz_cut X M Q R /\ lz_cut X M C W) -> C = Q /\ W = R"
			(let*
				((g (λ (d . path) (apply pth (cons (up d) path)))) (m (λ (d) (g d 'anl 'anl 'anl))) (q (λ (d) (g d 'anl 'anl 'anr 'anl))) (r (λ (d) (g d 'anl 'anl 'anr 'anr))) (c (λ (d) (g d 'anl 'anr 'anl))) (w (λ (d) (g d 'anl 'anr 'anr)))
					(div (λ (nat-q k side) `(Lsyl lz_cutDiv (iand (iand ,(m 2) (iand ,nat-q ,(fst (at 2 k)))) (mpbird (Lsyl lcyCutC ,(snd (at 2 k))) ,(g 2 'anr side)))))) (is (λ (side) (fst `(Lsyl lesCutE ,(g 1 'anr side))))))
				(note `(!! opsUseNat r ,(r 0) (!! opsUseNat w ,(w 1) (Lsyl abw_divOne (iand (iand ,(m 2) (iand ,(c 2) ,(q 2))) (iand ,(div (c 2) 2 'anr) ,(div (q 2) 1 'anl))))))
					`(iand anr (Lsyl lcySame (iand (iand (iand ,(mul (m 1) (q 1)) ,(r 1)) ,(w 1)) (iand (iand ,(is 'anl) ,(is 'anr)) (Lsyl Tmuleq2 anr))))))))
		(define runs-text (str #"((lz_hasRuntime P /\ lz_stops U I T P Y C L " state-s #") /\ (lz_world U Y C L H M Z /\ lz_cont Y C H F XE))"))
		(define nine (number-text 9))
		(define answers-text (str #"(((pNat QQ /\ pNat RR) /\ lz_cut v NB QQ RR) /\ ((A = " nine #" -> lz_signed VG XV QQ) /\ (~ A = " nine " -> lz_signed VG XV RR)))"))
		(define size-text (λ (n) (str "(~ " n #" = mz /\ paLT " n " u100000000)")))
		(define ends (str "lplEndAll U I T P Y C L H M " state-s " O A X VG VP F Z N NB v mz"))
		(define (kept state later d) `(iand (Lsyl lz_worldKeep (iand (iand ,(fst (state d)) ,(snd (later d))) ,(fst (later d)))) (Lmpd ,(snd (state d)) (Lsyl lz_contKeep ,(snd (later d))))))
		(theorem F lcyEnds ((U I T P Y C L H M XV XE O A X VG VP F Z N NB QQ RR class) (v set) (bound t d f u c j o i w r z h1 d1 set)
				(hV #"xSet XV") (hE #"xSet XE") (hF #"xSet F") (hZ #"xSet Z") (hO #"xSet O") (hX #"xSet X"))
			(str "(" runs-text #" /\ ((pNat NB /\ " answers-text #") /\ (" (size-text "VP") #" /\ " (size-text "N") "))) -> " ends)
			(let*
				((runs (part 'anl 'anl)) (state (part 'anl 'anr)) (nat-b (part 'anr 'anl 'anl)) (nats (part 'anr 'anl 'anr 'anl 'anl)) (cut (part 'anr 'anl 'anr 'anl 'anr)) (signed (part 'anr 'anl 'anr 'anr)) (size-p (part 'anr 'anr 'anl)) (size-n (part 'anr 'anr 'anr))
					(st (λ path (λ (d) (apply pth (cons (at d 1) path))))) (nat-c (st 'anr 'anr 'anl 'anl)) (digits-d (st 'anr 'anl 'anl)) (digits-f (st 'anr 'anl 'anr)) (is-v (st 'anr 'anr 'anr 'anl)) (less (st 'anr 'anr 'anr 'anr))
					(ones (λ (x) (tr `(Lsyl Tmuleq2 (La1i lzWeightNone)) `(Dmul12 ,x)))) (bc (λ (d) (mul (nat-b d) (nat-c d))))
					(same (λ (d) (at d 2))) (goal (λ (ho base-at made size side digits) `(exp (Lsyl (!! lmcEndsAt h1 d1) (iand
						(Lsyl (lz_toSigned hV hE hF hZ ,ho) (iand (iand ,(runs 9) (iand ,(kept state (λ (d) (at d base-at)) 9) (Lmpd anr ,(side (signed 9))))) ,(size 9)))
						(iand ,made ,digits)))))))
				`(Lsyl (!! lplEndI t d f u c) (!! iald t (!! iald d (!! iald f (!! iald u (!! iald c (exp ,(note
					`(Lsyl (!! lcyOnce r z) (iand (iand (iand ,(nat-b 1) ,(nats 1)) (iand ,(nat-c 1) ,((value digits-d) 1))) (iand ,(cut 1) (Lsyl lcyCutI (iand
						,(tr (sym (is-v 1)) `(Lsyl Taddeq2 ,(ones (bc 1))) `(Daddcom ,((value digits-d) 1) ,(bc 1)))
						(mpbid (Lsyl ordLtCongR ,(ones (nat-b 1))) ,(less 1)))))))
					(uses '(j) `(Lsyl (!! lrlBothE j) ,((st 'anl 'anl) 2))
						(uses '(o) `(Lsyl (!! ldlMadeE o) ,(fst (at 3 3)))
							(note `(Lsyl lz_countingStore ,(snd (at 4 4)))
								(uses '(i) `(Lsyl (!! lz_madeTwice i) ,(at 5 3))
									(uses '(w) `(Lsyl (!! ldlMadeE w) ,(fst (at 6 6)))
										(note `(Lsyl lz_countingStore ,(snd (at 7 7)))
											`(iand
												,(goal 'hO 5 (snd (at 9 3)) size-p fst `(mpbid (Lsyl lzDigitsC (iand ,refl ,(tr (ones (nat-c 9)) (fst (same 9))))) ,(digits-f 9)))
												,(goal 'hX 8 (snd (at 9 6)) size-n snd `(mpbid (Lsyl lzDigitsC (iand ,refl ,(snd (same 9)))) ,(digits-d 9))))))))))))))))))))

		# -- Digit Q of a number below its weight is 0, so M written there is a sum

		(theorem F lcyNone ((X Q class) (bound l h set)) #"(pNat X /\ pNat Q) /\ paLT X (lz_weight Q) -> lz_digitIs X Q mz"
			(let ((g (λ path (apply pth (cons (up 2) path)))) (is-l (snd (at 2 1))) (nat-l `(Lsyl indNatCv ,(fst (at 2 1)))) (nat-h `(Lsyl indNatCv ,(fst (at 2 2)))))
				`(!! opsUseNat l ,(pth 'anl 'anl) (!! opsUseNat h ,(nat 0) (Lsyl (!! ldbDigitI l h) (iand (iand ,(g 'anl 'anr) (iand ,(nat 0) (La1i ltkBaseSome))) ,(ex '(l h)
					`(iand (iand (iand ,nat-l ,nat-h) (mpbird (Lsyl word_ltCongL ,is-l) ,(g 'anr)))
						,(sym (tr
							`(Lsyl Taddeq2 ,(tr `(Lsyl Tmuleq1 ,(tr `(Dadd01 ,(mul nat-h base)) `(Lsyl Tmuleq1 ,(snd (at 2 2))) `(Dmul01 ,base))) `(Dmul01 ,weight)))
							`(Dadd02 ,nat-l) is-l))))))))))
		(define put-given #"((lz_digits D N X /\ paLT X (lz_weight Q)) /\ (pNat Q /\ paLT Q N)) /\ (lz_digitAt E Q M /\ lz_digitsBut D E Q)")
		(theorem F lcyZero ((D N X Q C class)) #"((lz_digits D N X /\ paLT X (lz_weight Q)) /\ (pNat Q /\ paLT Q N)) /\ lz_digitAt D Q C -> C = mz"
			(named `(Lsyl (!! lcpOnce q1 q2 q3 q4 q5) (iand
				(Lsyl (!! ldbRead q6 q7 q8 q9) (iand ,(pth 'anl 'anl 'anl) (iand ,(pth 'anl 'anr 'anr) anr)))
				(Lsyl (!! lcyNone q10 q11) (iand (iand ,((value (λ (_) (pth 'anl 'anl 'anl))) 0) ,(pth 'anl 'anr 'anl)) ,(pth 'anl 'anl 'anr)))))))
		(theorem F lcyPut1 ((D E N X Q M class) (bound c u w set)) (str put-given " -> lz_digits E N (pAdd X (pMul M (lz_weight Q)))")
			(let*
				((g (λ (d . path) (apply pth (cons (up d) path)))) (digits (λ (d) (g d 'anl 'anl 'anl))) (nat-w ((value (λ (d) (fst (at d 3)))) 3)))
				(uses '(c) `(Lsyl (!! lz_digitsRead c) (iand ,(digits 0) ,(pth 'anl 'anr)))
					`(!! opsUseNat u ,((value digits) 1)
						,(uses '(w) `(Lsyl (!! lmpSwappedE w) (Lsyl lplSwap (iand (iand (iand ,(at 2 1) ,(g 2 'anr 'anl)) ,(g 2 'anr 'anr))
								(iand (mpbird (Lsyl lzDigitsC (iand ,refl ,(snd (at 2 2)))) ,(digits 2)) ,(g 2 'anl 'anr 'anr)))))
							`(mpbid (Lsyl lzDigitsC (iand ,refl ,(tr
									(sym (tr `(Lsyl Taddeq2 ,(tr `(Lsyl Tmuleq1 (Lsyl lcyZero (iand ,(g 3 'anl) ,(at 3 1)))) `(Dmul01 ,weight))) `(Dadd02 ,nat-w)))
									(snd (at 3 3))
									`(Lsyl Taddeq1 ,(snd (at 3 2)))))) ,(fst (at 3 3))))))))
		(theorem F lcyPut ((D E N X Q M class)) (str put-given " -> lz_digits E N (pAdd X (pMul M (lz_weight Q)))") (named '(!! lcyPut1 q1 q2 q3)))

		# the octets D have the first J digits of P, and only 0 behind them
		(define taken-text #"E. x (lz_digits P J x /\ lz_digits D N x)")
		(def F local lcyTaken ((P D J N class) (dummy x set)) wff taken-text)
		(theorem F lcyTakenE ((P D J N class) (bound x set)) (str "lcyTaken P D J N -> " taken-text) 'Lid)
		(theorem F lcyTakenI1 ((P D J N class) (bound x set)) (str taken-text " -> lcyTaken P D J N") 'Lid)
		(theorem F lcyTakenI ((P D J N X class) (bound x set)) #"lz_digits P J X /\ lz_digits D N X -> lcyTaken P D J N"
			`(!! opsUseNat x ,((value (λ (_) 'anl)) 0) (Lsyl (!! lcyTakenI1 x) ,(ex '(x)
				(let ((to (λ (side) `(mpbird (Lsyl lzDigitsC (iand ,refl (Lsyl anr anr))) (Lsyl ,side anl))))) `(iand ,(to 'anl) ,(to 'anr)))))))

		# -- The numbers of the sizes

		(theorem F lcySizes ((E K J N class))
			#"((pNat E /\ pNat K) /\ pNat J) /\ ((pAdd J K = E /\ ~ paLT u8000000 E) /\ N = ms K) -> (pAdd K J = E /\ pAdd N J = ms E) /\ ((paLT N u100000000 /\ paLT (ms E) u100000000) /\ (paLT K u100000000 /\ paLT E u100000000))"
			(proof (by lia :cert ((((0 1)) ((0 1) (1 1))) ((((1 1) (0 1) (2 1)) ((2 1))) (((0 1) (2 1)) ((2 1))))))))
		(theorem F lcyHowMany ((E N J class)) #"(((pNat E /\ pNat N) /\ pNat J) /\ (~ paLT E N /\ ~ paLT u8000000 E)) /\ paLT J N -> paLT N u100000000 /\ paLT J (ms E)" (proof (by lia :cert (((0 1) (1 1)) ((2 1) (0 1))))))
		(theorem F lcyBelow ((J N class)) #"(pNat J /\ pNat N) /\ (paLT J N /\ paLT N u100000000) -> paLT J u100000000" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lcyNext ((E class)) #"pNat E /\ ~ paLT u8000000 E -> paLT (ms E) u100000000" (proof (by lia :cert ((0 1)))))
		(theorem F lcyNotNone ((N K class)) #"pNat K /\ N = ms K -> ~ N = mz" (proof (by lia :cert (gt ((0 -1))))))
		(theorem F lcySum ((J E K N class)) #"((pNat J /\ pNat K) /\ (pAdd (ms J) K = E /\ N = ms K)) -> pAdd J N = E" (proof (by lia :cert ((0 1) (1 1)))))
		# the dividend V, of N digits, is less than the divisor B at place K, as B is no less than the weight of its last place
		(theorem F lcyWeightMore ((E N class) (bound k set)) #"(pNat E /\ pNat N) /\ ~ paLT E N -> ~ paLT (lz_weight E) (lz_weight N)"
			(uses '(k) '(Lsyl (!! lguLeE k) Lid)
				(let ((k `(Lsyl indNatCv ,(fst 'anr))) (n (pth (up 1) 'anl 'anr)))
					`(mpbird (noteqd (Lsyl word_ltCongL ,(tr `(Lsyl lzWeightC ,(sym (snd 'anr))) `(Lsyl lzWeightAdd (iand ,n ,k)))))
						(Lsyl lguTimesOver (iand (iand ,weight ,weight) (Lsyl lzWeightSome ,k)))))))
		(theorem F lcyLess ((D V N E J K B class) (bound k set))
			#"((lz_digits D N V /\ (pNat E /\ ~ paLT E N)) /\ ((pNat J /\ pNat K) /\ pAdd J K = E)) /\ (pNat B /\ ~ paLT B (lz_weight J)) -> paLT V (pMul B (lz_weight K))"
			(let ((digits '(Lsyl lz_digitsNat (Lsyl anl (Lsyl anl anl)))) (b '(Lsyl anl anr)))
				`(Lsyl lguThenLt2 (iand (iand (iand ,(pth digits 'anr 'anl) ,weight) ,(mul b weight)) (iand ,(pth digits 'anr 'anr)
					(Lsyl lguThen (iand (iand (iand ,(mul b weight) ,weight) ,weight) (iand
						(mpbird (noteqd (Lsyl ordLtCongR ,(tr `(Lsyl lzWeightC ,(sym (pth 'anl 'anr 'anr))) '(Lsyl lzWeightAdd (Lsyl anl (Lsyl anr anl))))))
							(Lsyl lz_timesKeep (iand (iand (iand ,b ,weight) ,weight) (Lsyl anr anr))))
						(Lsyl (!! lcyWeightMore k) (iand (iand ,(pth 'anl 'anl 'anr 'anl) ,(fst digits)) ,(pth 'anl 'anl 'anr 'anr)))))))))))

		# -- What there is before the objects: the dividend V in WA and the divisor NB, whose last digit is AA, with the answers

		(define given-names '(U I T P Y C L H M XV XE A WA NN B JP VG VS VE F Z VR AA NB QQ RR))
		(define given-division
			(str "(" runs-text #" /\ ((((lz_hasOctets H WA p /\ lz_hasOctets H B q) /\ (lz_digits p NN v /\ lz_digits q (ms JP) NB)) /\ ((~ paLT VE NN /\ ~ paLT VE (ms JP)) /\ ((pNat VE /\ ~ paLT u8000000 VE) /\ pNat JP))) /\ "
				#"(((((pNat VS /\ pNat VR) /\ pAdd VS VR = u20) /\ paLT mz VR) /\ (lz_digitAt q JP AA /\ paLT (pMul AA (pow2 VS)) lz_base)) /\ "
				#"(~ paLT NB (lz_weight JP) /\ (pNat A /\ " answers-text "))))) "))
		(define given-hyps
			'((hV #"xSet XV") (hE #"xSet XE") (hI #"xSet A") (hA #"xSet WA") (hN #"xSet NN") (hB #"xSet B") (hG #"xSet VG") (hR #"xSet VS") (hM #"xSet VE") (hF #"xSet F") (hZ #"xSet Z")))
		(define hyps (map car given-hyps))
		(define (parts g)
			(let ((g (λ path (apply part (append g path)))))
				`((runs . ,(g 'anl 'anl)) (state . ,(g 'anl 'anr)) (has-a . ,(g 'anr 'anl 'anl 'anl 'anl)) (has-b . ,(g 'anr 'anl 'anl 'anl 'anr)) (digits-a . ,(g 'anr 'anl 'anl 'anr 'anl)) (digits-b . ,(g 'anr 'anl 'anl 'anr 'anr))
					(over-a . ,(g 'anr 'anl 'anr 'anl 'anl)) (over-b . ,(g 'anr 'anl 'anr 'anl 'anr)) (nat-e . ,(g 'anr 'anl 'anr 'anr 'anl 'anl)) (low-e . ,(g 'anr 'anl 'anr 'anr 'anl 'anr)) (nat-jp . ,(g 'anr 'anl 'anr 'anr 'anr))
					(shifts . ,(g 'anr 'anr 'anl 'anl)) (digit . ,(g 'anr 'anr 'anl 'anr)) (over-w . ,(g 'anr 'anr 'anr 'anl)) (nat-i . ,(g 'anr 'anr 'anr 'anr 'anl)) (answers . ,(g 'anr 'anr 'anr 'anr 'anr)))))
		(define (of ps) (λ (n d) ((cdr (assq n ps)) d)))
		(define (value-j p) (λ (d) `(Lsyl pSuccNat ,(p 'nat-jp d))))
		(define (value-n p) (count (λ (d) (p 'digits-a d))))
		(define (counts p nat-j less) (λ (d) `(Lsyl lcyHowMany (iand (iand (iand (iand ,(p 'nat-e d) ,((value-n p) d)) ,(nat-j d)) (iand ,(p 'over-a d) ,(p 'low-e d))) ,(less d)))))
		(define (runtime-of p) (λ (d) (fst (p 'runs d))))

		# -- The loop `copy`

		(define (env102 j) (env-of (word j) (any "X") (word "A") (any "WA") (word "NN") (any "B") (word "(ms JP)") (word "VG") (word "VS") (word "VE") (any "F") (any "Z")))
		(define (vals102 p nat-j)
			(λ (d) (list (word-at nat-j d) (object 'hX) (number 'hI) (object 'hA) (number 'hN) (object 'hB) (word-at (value-j p) d) (number 'hG) (number 'hR) (number 'hM) (object 'hF) (object 'hZ))))
		(define fixed '(U I T P Y C L H M XV XE A WA NN B JP VG VS VE F Z X G))
		(define (body p) (λ (k t d j)
			(str "((lz_madeAt H " t " (ms VE) " d #" X /\ " (head-of d) #") /\ ((pNat " j #" /\ pAdd " k " " j #" = NN) /\ lcyTaken " p " " d " " j " (ms VE))) -> " (goes-to t (env102 j) 102))))
		(define F (every F 'lcyCopy fixed '(t d m) (body "G")))
		(define names (append given-names '(X)))
		(define copy-hyps (append given-hyps '((hX #"xSet X"))))
		(define hyps102 (map car copy-hyps))
		(define made (part 'anr 'anl 'anl))
		(define head (part 'anr 'anl 'anr))
		(define nat-j (part 'anr 'anr 'anl 'anl))
		(define total (part 'anr 'anr 'anl 'anr))
		(define taken (part 'anr 'anr 'anr))
		(define k102 (body-of 102))

		# at the end the quotient gets its object, and the division begins
		(define F (add-theorem F 'lcyCopy0 `((,@names class) (p q v t d j set) (bound g o x k n w o2 j2 e2 i y c5 t5 d5 f5 u5 j5 o5 i5 w5 r5 z5 h5 e5 set) ,@copy-hyps)
			(str given-division " -> (" ((body "p") "mz" "t" "d" "j") ")")
			(let*
				((p (of (parts '(anl)))) (nat-e (λ (d) (p 'nat-e d))) (nat-n (value-n p)) (m (value-j p)) (store (λ (d) (at d 3))) (nat-k (λ (d) `(Lsyl indNatCv ,(fst (at d 5))))) (is-k (λ (d) (snd (at d 5))))
					(nat-p (λ (d) `(Lsyl indNatCv ,(fst (at d 6))))) (is-p (λ (d) (snd (at d 6)))) (is-w (λ (d) (at d 7)))
					(sizes (λ path (λ (d) (apply pth (cons `(Lsyl lcySizes (iand (iand (iand ,(nat-e d) ,(nat-k d)) ,(m d)) (iand (iand ,(is-k d) ,(p 'low-e d)) ,(is-p d)))) path)))))
					(low-p (sizes 'anr 'anl 'anl)) (low-k (sizes 'anr 'anr 'anl)) (word-e (word-low nat-e (sizes 'anr 'anr 'anr))) (word-k (word-low nat-k low-k)) (word-p (word-low nat-p low-p))
					(is-j (λ (d) (tr (sym `(Dadd01 ,(nat-j d))) (total d)))) (k (then (after 2 k102))) (new (λ (d) (at d 9)))
					(digits-d (λ (d) `(mpbid (Lsyl lzDigitsC (iand ,refl (Lsyl lz_digitsOnce (iand (mpbid (Lsyl lzDigitsC (iand ,(is-j d) ,refl)) ,(fst (at d 4))) ,(p 'digits-a d))))) ,(snd (at d 4)))))
					(size-p (λ (d) `(iand (Lsyl lcyNotNone (iand ,(nat-k d) ,(is-p d))) ,(low-p d)))) (size-e (λ (d) `(iand (Lsyl lcyNotNone (iand ,(nat-e d) ,refl)) ,((sizes 'anr 'anl 'anr) d))))
					(nat-b (value (λ (d) (p 'digits-b d)))))
				`(exp (!! iald g (skr_sets ,(uses '(o) `(Lsyl (!! ldlMadeE o) ,(made 1))
					(note `(Lsyl lz_countingStore ,(snd (at 2 2)))
						(uses '(x) `(Lsyl (!! lcyTakenE x) ,(taken 3))
							(uses '(k) `(Lsyl (!! lguLeE k) (iand (iand ,(nat-e 4) ,(m 4)) ,(p 'over-b 4)))
								`(!! opsUseNat n (Lsyl pSuccNat ,(nat-k 5)) (!! opsUse w (Lsyl abpD_natSet (Lsyl lnwRoomNat ,(nat-p 6)))
									,((const 64 0) k102 7 (env-by 12 (vals102 p nat-j)) (λ (env) ((equal64 1 nat-j nat-n is-j) (after 1 k102) 7 env (λ (env) (branch (after 2 k102) 7 env 1
										(steps
											(list
												(cons 1 (difference nat-e m nat-k word-k (λ (d) `(mpbird (Lsyl skxRemC ,((sizes 'anl 'anl) d)) ,((plain nat-e word-e) d))))) (cons 1 (const 64 1))
												(cons 1 (sum 64 nat-k (lit 1) nat-p word-p (λ (d) `(mpbird (Lsyl skxRemC ,(tr `(Lsyl lzPlaceNumber ,(nat-k d)) (sym (is-p d)))) ,((plain nat-p word-p) d)))))
												(cons 2 (to-size nat-p low-p is-w)))
											k 7 env
											(λ (k d env)
												(new-digits 'o2 'j2 'e2 k d env
													(list (number 'hI) (object 'hX) (object 'hB) (word-at m d) (number 'hG) (number 'hR) (number 'hM) (word-at nat-p d) (object 'hF) (object 'hZ))
													(runtime-of p) (λ (d) (snd (p 'runs d))) (λ (d) (fst (store d))) nat-p is-w
													(λ (d) `(Lsyl (ldvBegin ,OBJ hI hX hB hG hR hM ,V hF hZ) (iand
														(iand
															(iand (iand ,((runtime-of p) d) ,(p 'has-b d)) (iand
																(iand ,(p 'digits-b d) (Lsyl lguThenLt2 (iand (iand (iand ,(nat 0) ,weight) ,(nat-b d)) (iand (Lsyl lzWeightSome ,(p 'nat-jp d)) ,(p 'over-w d)))))
																(iand (iand ,((sizes 'anl 'anr) d) (iand (Lsyl pSuccNat ,(nat-e d)) ,((sizes 'anr 'anl 'anr) d))) (iand ,(nat-p d) ,(low-p d)))))
															(iand (iand (iand ,(nat-e d) (Lsyl lzPlaceNumber ,(nat-e d))) (iand ,(p 'nat-jp d) ,(p 'shifts d)))
																(iand ,(p 'digit d) (iand ,(p 'nat-i d)
																	(Lsyl (!! lcyEnds t5 d5 f5 u5 c5 j5 o5 i5 w5 r5 z5 h5 e5 hV hE hF hZ ,OBJ hX)
																		(iand (iand ,(p 'runs d) ,(p 'state d)) (iand (iand ,(nat-b d) ,(p 'answers d)) (iand ,(size-p d) ,(size-e d)))))))))
														(iand
															(iand
																(iand (Lsyl (!! lrlBothI i) ,(uses '(y) `(Lsyl (!! lz_madeTwice y) (iand ,(made d) ,(fst (new d)))) '(Lsyl (!! lz_madeTwice i) anr))) ,(head d))
																(iand ,(digits-d d) ,(snd (new d))))
															(Lsyl (!! lcyLess c5) (iand
																(iand (iand ,(p 'digits-a d) (iand ,(nat-e d) ,(p 'over-a d)))
																	(iand (iand ,(p 'nat-jp d) ,(nat-p d)) (Lsyl lcySum (iand (iand ,(p 'nat-jp d) ,(nat-k d)) (iand ,(is-k d) ,(is-p d))))))
																(iand ,(nat-b d) ,(p 'over-w d))))))))))))))))))))))))))))

		(define F (add-theorem F 'lcyCopyS `((,@names class) (p q v t d j k set) (bound g o x c z f h t1 d1 j1 x1 set) ,@copy-hyps)
			(str "((" given-division #" /\ pNat k) /\ lcyCopyAll U I T P Y C L H M XV XE A WA NN B JP VG VS VE F Z X p k) -> (" ((body "p") "(ms k)" "t" "d" "j") ")")
			(let*
				((p (of (parts '(anl anl anl)))) (nat-k (part 'anl 'anl 'anr)) (loop (part 'anl 'anr)) (nat-n (value-n p)) (is-o (λ (d) (fst (at d 2)))) (counting (λ (d) (snd (at d 2)))) (store (λ (d) (at d 3))) (less (λ (d) (at d 5))) (digit (λ (d) (at d 6)))
					(nat-c (part-of digit 'anl 'anr 'anl)) (nat-z (λ (d) `(Lsyl indNatCv ,(fst (at d 7))))) (is-z (λ (d) (snd (at d 7)))) (count-n (λ (d) ((counts p nat-j less) d)))
					(low-j (λ (d) `(Lsyl lcyBelow (iand (iand ,(nat-j d) ,(nat-n d)) (iand ,(less d) ,(fst (count-n d))))))) (in-e (λ (d) (snd (count-n d))))
					(later (λ (f) (λ (d) (f (+ d 8))))) (wrote (λ (d) (snd (at d 8)))) (digits-p (λ (d) (fst (at d 4)))) (low-x (λ (d) (pth `(Lsyl lz_digitsNat ,(digits-p d)) 'anr 'anr))) (k (else-of (after 2 k102))))
				`(exp (!! iald g (skr_sets ,(uses '(o) `(Lsyl (!! ldlMadeE o) ,(made 1))
					(note `(Lsyl lz_countingStore ,(counting 2))
						(uses '(x) `(Lsyl (!! lcyTakenE x) ,(taken 3))
							(note `(Lsyl lzAddLeft1 (iand (iand ,(nat-k 4) ,(nat-j 4)) ,(total 4)))
								(uses '(c) `(Lsyl (!! lz_digitsRead c) (iand ,(p 'digits-a 5) (iand ,(nat-j 5) ,(less 5))))
									`(!! opsUseNat z (Lsyl pSuccNat ,(nat-j 6))
										,((const 64 0) k102 7 (env-by 12 (vals102 p nat-j)) (λ (env) ((equal64 0 nat-j nat-n (λ (d) `(Lsyl lzLessNot (iand ,(nat-j d) ,(less d))))) (after 1 k102) 7 env (λ (env) (branch (after 2 k102) 7 env 0
											(steps
												(list (cons 1 (const 64 1)) (cons 2 (far-place nat-j low-j)) (cons 2 (far-place nat-j low-j))
													(cons 1 (read-digit (part-of store 'anl 'anl) (λ (d) `(Lsyl lz_hasOctetsKeep (iand ,(p 'has-a d) ,(snd (store d))))) digit)))
												k 7 env
												(λ (k d env)
													(uses '(f h) (write-headed 'f 'h k d (made-env env 2 is-o) counting (λ (d) `(iand ,(nat-j d) ,(in-e d))) (part-of digit 'anl 'anr) head)
														(run-do k (fst 'anr) `(skr_sets ,(let ((k (after 1 k)) (env (shifted env 8)))
															((to-next later nat-j low-j nat-z is-z) k 1 env (λ (env)
																(jump 102 '(21 2 3 4 5 6 7 8 9 10 11 12) 1 env (later (vals102 p nat-z)) (later (runtime-of p))
																	`(Lmpd
																		(iand
																			(iand (Lsyl (!! ldlMadeI o) ,(ex '(o) `(iand ,(is-o 9) ,(fst (wrote 9))))) ,(pth (wrote 9) 'anr 'anr))
																			(iand
																				(iand ,(nat-z 9) ,(tr `(Lsyl lzAddShift (iand (iand ,(nat-k 9) ,(nat-j 9)) ,(is-z 9))) (total 9)))
																				(Lsyl (!! lcyTakenI x1) (iand
																					(mpbird (Lsyl lzDigitsC (iand ,(is-z 9) ,refl)) (Lsyl lz_digitsMore (iand ,(digits-p 9) ,(digit 9))))
																					(Lsyl lcyPut (iand (iand (iand ,(snd (at 9 4)) ,(low-x 9)) (iand ,(nat-j 9) ,(in-e 9))) ,(pth (wrote 9) 'anr 'anl)))))))
																		(Lsyl (!! lcyCopyAt t1 d1 j1 ,V ,V ,V) ,(loop 9)))))))))))))))))))))))))))))
		(define copy-bounds '(o x k4 n w o2 j2 e2 i y c5 t5 d5 f5 u5 j5 o5 i5 w5 r5 z5 h5 e5 c z f h t1 d1 j1 x1))
		(define F (induct F 'lcyCopy `((,@names class) (p q v set) ,@copy-hyps) '(U I T P Y C L H M XV XE A WA NN B JP VG VS VE F Z X p) '(t d m) `(g ,@copy-bounds) given-division
			`(!! lcyCopy0 g o x k4 n w o2 j2 e2 i y c5 t5 d5 f5 u5 j5 o5 i5 w5 r5 z5 h5 e5 ,@hyps102) `(!! lcyCopyS g o x c z f h t1 d1 j1 x1 ,@hyps102)))

		# -- `rest-made` and the block before it

		(define env101 (env-of (any "X") (word "A") (any "WA") (word "NN") (any "B") (word "(ms JP)") (word "VG") (word "VS") (word "VE") (any "F") (any "Z")))
		(define start-bounds `(g t2 d2 m2 j3 k3 g3 ,@copy-bounds))
		(define F (add-theorem F 'lcyMade1 `((,@names class) (p q v t d set) (bound ,@start-bounds set) ,@copy-hyps)
			(str given-division #" /\ ((lz_madeAt H t (ms VE) d X /\ " (head-of "d") #") /\ lz_digits d (ms VE) mz) -> " (goes-to "t" env101 101))
			(let* ((p (of (parts '(anl)))) (nat-n (value-n p)))
				`(!! iald g (skr_sets ,((const 64 0) (body-of 101) 1 (env-by 11 (λ (d) (cdr ((vals102 p (lit 0)) d)))) (λ (env)
					(jump 102 '(12 1 2 3 4 5 6 7 8 9 10 11) 1 env (vals102 p (lit 0)) (runtime-of p)
						`(Lmpd
							(iand ,(pth (up 1) 'anr 'anl) (iand (iand ,(nat 0) (Dadd02 ,(nat-n 1))) (Lsyl (!! lcyTakenI x1) (iand (La1i lz_digitsNone) ,(pth (up 1) 'anr 'anr)))))
							(Lsyl (!! lcyCopyAt t2 d2 m2 ,V ,V ,(num 0)) (Lmpd ,(nat-n 1) (Lsyl (!! lcyCopyOf j3 k3 t2 d2 m2 g3 ,@copy-bounds ,@hyps102) ,(fst (up 1))))))))))))))
		(define F (add-theorem F 'lcyMade `((,@names class) (p q v t d set) ,@copy-hyps)
			(str given-division #" /\ ((lz_madeAt H t (ms VE) d X /\ " (head-of "d") #") /\ lz_digits d (ms VE) mz) -> " (goes-to "t" env101 101)) (named `(!! lcyMade1 ,@(closed start-bounds) ,@hyps102))))

		(define env97 (env-of (word "VE") (word "A") (any "WA") (word "NN") (any "B") (word "(ms JP)") (any "F") (any "Z") (word "VG") (word "VS")))
		(define F (add-theorem F 'lcyBegin1 `((,@given-names class) (p q v set) (bound g o e s j w set) ,@given-hyps) (str given-division " -> " (goes-to "H" env97 97))
			(let*
				((p (of (parts '()))) (nat-e (λ (d) (p 'nat-e d))) (nat-m (λ (d) `(Lsyl pSuccNat ,(nat-e d)))) (low-m (λ (d) `(Lsyl lcyNext (iand ,(nat-e d) ,(p 'low-e d))))) (word-m (word-low nat-m low-m))
					(store (λ (d) `(Lsyl anl (Lsyl lzWorldE ,(fst (p 'state d)))))) (is-w (λ (d) (at d 2))) (m (value-j p)))
				`(!! iald g (skr_sets (!! opsUse w (Lsyl abpD_natSet (Lsyl lnwRoomNat ,(nat-m 1)))
					,(steps
						(list (cons 1 (const 64 1)) (cons 1 (const 64 0)) (cons 1 (sum 64 nat-e (lit 1) nat-m word-m (λ (d) `(mpbird (Lsyl skxRemC (Lsyl lzPlaceNumber ,(nat-e d))) ,((plain nat-m word-m) d))))) (cons 2 (to-size nat-m low-m is-w)))
						(body-of 97) 2
						(env-by 10 (λ (d) (list (number 'hM) (number 'hI) (object 'hA) (number 'hN) (object 'hB) (word-at m d) (object 'hF) (object 'hZ) (number 'hG) (number 'hR))))
						(λ (k d env)
							(new-digits 'o 'j 's k d env
								(list (number 'hI) (object 'hA) (number 'hN) (object 'hB) (word-at m d) (number 'hG) (number 'hR) (number 'hM) (object 'hF) (object 'hZ))
								(runtime-of p) (λ (d) (snd (p 'runs d))) store nat-m is-w
								(λ (d)
									(uses '(e) `(Lsyl (!! lhdNewE e) (Lsyl lz_newHeadedMade (iand (iand ,(store d) ,(at d (- d 1))) (iand ,(nat-m d) ,(is-w d)))))
										`(Lsyl (lcyMade ,@hyps ,OBJ) (iand ,(up (+ d 1)) (iand (iand ,(pth 'anr 'anl 'anl) (Lsyl anr anr)) ,(pth 'anr 'anl 'anr)))))))))))))))
		(define F (add-theorem F 'lcyBegin `((,@given-names class) (p q v set) ,@given-hyps) (str given-division " -> " (goes-to "H" env97 97)) (named `(!! lcyBegin1 ,@(closed '(g o e s j w)) ,@hyps))))
))
