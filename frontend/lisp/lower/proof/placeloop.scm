# The loop `place` of the division: a digit of the quotient at each place, from the top to 0
(define-library (frontend lisp lower proof placeloop)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof blocks) number-text)
		(only (frontend lisp dialect every) every induct)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp lower proof makes) body-of)
		(only (frontend lisp lower proof lets) const equal64 sum difference after branch then else-of lit split-at)
		(only (frontend lisp lower proof digitloop) object number part goes env-of any word plain)
		(only (frontend lisp lower proof rounds) nat mul add tr sym part-of count value word-at word-low env-by jump)
		(only (frontend lisp lower proof polys) poly-nat same-poly)
		(only (frontend lisp lower proof offloop) head-of closed)
		(only (frontend lisp lower proof roundloop) place-body)
		(prefix (only (frontend lisp lower proof roundloop) F) frontend/lisp/lower/proof/roundloop:))
	(export F ends start-state start-facts)
	(begin
		(define F (unit "frontend/lisp/lower/proof/placeloop"))
		(import-unit F frontend/lisp/lower/proof/roundloop:F)
		(define V 'xSetS)
		(define base '(La1i lzBaseNat))
		(define weight '(La1i lzWeightNat))

		# -- Digit Q of a number that has only 0 up to it is 0, so M written there is a sum

		(theorem F lplNoDigit ((G Q class) (bound l h set)) #"pNat G /\ pNat Q -> lz_digitIs (pMul G (lz_weight (ms Q))) Q mz"
			(let*
				((g (pth (up 2) 'anl)) (q (pth (up 2) 'anr)) (is-l (snd (at 2 1))) (nat-h '(Lsyl indNatCv (Lsyl anl anr))) (hb (mul nat-h base)) (atoms `((g . ,g) (w . ,weight) (o . ,base))))
				`(!! opsUseNat l ,(nat 0) (!! opsUseNat h (Lsyl anl anl) (Lsyl (!! ldbDigitI l h) (iand (iand ,q (iand ,(nat 0) (La1i ltkBaseSome))) ,(ex '(l h)
					`(iand
						(iand (iand (Lsyl indNatCv ,(fst (at 2 1))) ,nat-h) (mpbird (Lsyl word_ltCongL ,is-l) (Lsyl lzWeightSome ,q)))
						,(tr `(Lsyl Tmuleq2 (Lsyl lzWeightNext ,q)) (same-poly atoms '(* g (* w o)) '(* (* g o) w))
							(sym (tr `(Lsyl Taddeq1 ,is-l) `(Dadd01 ,(mul (add (nat 0) hb) weight)) `(Lsyl Tmuleq1 ,(tr `(Dadd01 ,hb) '(Lsyl Tmuleq1 (Lsyl anr anr)))))))))))))))
		(define given-put #"((lz_digits D N (pMul G (lz_weight (ms Q))) /\ pNat G) /\ (pNat Q /\ paLT Q N)) /\ ")
		(theorem F lplZero ((D N G Q C class)) (str given-put "lz_digitAt D Q C -> C = mz")
			(named `(Lsyl (!! lcpOnce q1 q2 q3 q4 q5) (iand
				(Lsyl (!! ldbRead q6 q7 q8 q9) (iand ,(pth 'anl 'anl 'anl) (iand ,(pth 'anl 'anr 'anr) anr)))
				(Lsyl (!! lplNoDigit q10 q11) (iand ,(pth 'anl 'anl 'anr) ,(pth 'anl 'anr 'anl)))))))
		(theorem F lplSwap ((D E I X Z N class) (u set)) #"((lz_digitAt D I X /\ lz_digitAt E I Z) /\ lz_digitsBut D E I) /\ (lz_digits D N u /\ paLT I N) -> lmpSwapped E N u X Z (lz_weight I)"
			(named '(!! lmpSwap q1 q2 q3 q4 q5 q6 q7 q8)))
		(theorem F lplPut1 ((D E N G Q M X class) (bound c u w set))
			(str "(" given-put #"(lz_digitAt E Q M /\ lz_digitsBut D E Q)) /\ X = pAdd (pMul G lz_base) M -> lz_digits E N (pMul X (lz_weight Q))")
			(let*
				((g (λ (d . path) (apply pth (cons (up d) (cons 'anl path))))) (nat-g (λ (d) (g d 'anl 'anl 'anr))) (nat-q (λ (d) (g d 'anl 'anr 'anl))) (digits (λ (d) (g d 'anl 'anl 'anl)))
					(nat-m (pth (g 3 'anr 'anl) 'anl 'anr 'anl)) (nat-w ((value (λ (d) (fst (at d 3)))) 3)))
				(uses '(c) `(Lsyl (!! lz_digitsRead c) (iand ,(digits 0) ,(g 0 'anl 'anr)))
					`(!! opsUseNat u ,(mul (nat-g 1) weight)
						,(uses '(w) `(Lsyl (!! lmpSwappedE w) (Lsyl lplSwap (iand (iand (iand ,(at 2 1) ,(g 2 'anr 'anl)) ,(g 2 'anr 'anr))
								(iand (mpbird (Lsyl lzDigitsC (iand ,refl ,(snd (at 2 2)))) ,(digits 2)) ,(g 2 'anl 'anr 'anr)))))
							`(mpbid (Lsyl lzDigitsC (iand ,refl ,(tr
									(sym (tr `(Lsyl Taddeq2 ,(tr `(Lsyl Tmuleq1 (Lsyl lplZero (iand ,(g 3 'anl) ,(at 3 1)))) `(Dmul01 ,weight))) `(Dadd02 ,nat-w)))
									(snd (at 3 3))
									`(Lsyl Taddeq1 ,(tr (snd (at 3 2)) `(Lsyl Tmuleq2 (Lsyl lzWeightNext ,(nat-q 3)))))
									(same-poly `((g . ,(nat-g 3)) (w . ,weight) (o . ,base) (m . ,nat-m)) '(+ (* g (* w o)) (* m w)) '(* (+ (* g o) m) w))
									(sym `(Lsyl Tmuleq1 ,(pth (up 3) 'anr)))))) ,(fst (at 3 3))))))))
		(theorem F lplPut ((D E N G Q M X class))
			(str "(" given-put #"(lz_digitAt E Q M /\ lz_digitsBut D E Q)) /\ X = pAdd (pMul G lz_base) M -> lz_digits E N (pMul X (lz_weight Q))") (named '(!! lplPut1 q1 q2 q3)))

		# -- What holds at place K: the rest V and the digits C found so far make V0, and V is less than the divisor there

		(define (env-to k) (env-of (word k) (any "O") (word "A") (any "X") (any "B") (word "(ms JP)") (word "VG") (word "VS") (word "VE") (word "VP") (any "F") (any "Z") (word "VT")))
		(define (state v0)
			(λ (k t d f v c)
				(str "((lz_madeBoth H N " d " X " t " VP " f #" O /\ " (head-of d) #") /\ ((lz_digits " d " N " v #" /\ lz_digits " f " VP (pMul " c " (lz_weight " k #"))) /\ "
					"((pNat " c #" /\ ~ paLT VP " k #") /\ (pAdd " v " (pMul (pMul NB " c ") (lz_weight " k ")) = " v0 #" /\ paLT " v " (pMul NB (lz_weight " k "))))))")))
		(define fixed105 '(U I T P Y C L H M S O A X B JP VG VS VE VP F Z VT N NB V0))
		(define xs '(t d f v c))
		(define (body v0) (λ (k t d f v c) (str ((state v0) k t d f v c) " -> " (goes t (env-to k) 105))))
		(define F (every F 'lplPlace fixed105 xs (body "V0")))
		# at the end the program gives the quotient for 9, or else the rest, to `signed`
		(define (end-row v0)
			(λ (k t d f v c) (str ((state v0) k t d f v c) " -> ((A = " (number-text 9) " -> " (goes t (env-of (any "O") (word "VP") (word "VG") (any "F") (any "Z")) 74)
				#") /\ (~ A = " (number-text 9) " -> " (goes t (env-of (any "X") (word "N") (word "VG") (any "F") (any "Z")) 74) "))")))
		(define F (every F 'lplEnd '(U I T P Y C L H M S O A X VG VP F Z N NB V0) xs (end-row "V0")))
		(define end-all (str "A. t A. d A. f A. v A. c (" (apply (end-row "V0") (cons "K" xs)) ")"))
		(define (ends v0 k) (str "lplEndAll U I T P Y C L H M S O A X VG VP F Z N NB " v0 " " k))
		(theorem F lplEndE ((U I T P Y C L H M S O A X VG VP F Z N NB V0 K class) (bound t d f v c set)) (str (ends "V0" "K") " -> " end-all) 'Lid)
		(theorem F lplEndI ((U I T P Y C L H M S O A X VG VP F Z N NB V0 K class) (bound t d f v c set)) (str end-all " -> " (ends "V0" "K")) 'Lid)
		(define round-args "U I T P Y C L H M S O A X B JP VG VS VE VP F Z VT N NB")
		(theorem F lplPlaceI ((U I T P Y C L H M S O A X B JP VG VS VE VP F Z VT N NB FO R0 K class) (bound h d f m v set))
			(str "A. h A. d A. f A. m A. v (" ((place-body "FO") "K" "h" "d" "f" "m" "v") ") -> lrlPlaceAll " round-args " FO R0 K") 'Lid)

		(define (given v0)
			(str #"(((lz_hasRuntime P /\ lz_hasOctets H B q) /\ ((lz_digits q (ms JP) NB /\ paLT mz NB) /\ ((pAdd VP (ms JP) = N /\ (pNat N /\ paLT N u100000000)) /\ (pNat VP /\ paLT VP u100000000)))) /\ "
				#"(((pNat VE /\ pAdd VE u1 = N) /\ (pNat JP /\ (((pNat VS /\ pNat VR) /\ pAdd VS VR = u20) /\ paLT mz VR))) /\ "
				#"((lz_topped NB (lz_weight JP) AA (pow2 VS) (pow2 VR) VT /\ paLT mz VT) /\ (pNat A /\ " (ends v0 "mz") "))))"))
		(define names '(U I T P Y C L H M S O A X B JP VG VS VE VP F Z VT VR AA N NB))
		(define set-hyps
			'((hO #"xSet O") (hI #"xSet A") (hX #"xSet X") (hB #"xSet B") (hG #"xSet VG") (hR #"xSet VS") (hM #"xSet VE") (hP #"xSet VP") (hF #"xSet F") (hZ #"xSet Z") (hT #"xSet VT")))
		(define hyps (map car set-hyps))
		# the parts of the givens at G and of the state at ST
		(define (parts g st)
			(let*
				((g (λ path (apply part (append g path)))) (st (λ path (apply part (append st path)))) (digits-b (g 'anl 'anr 'anl 'anl)) (digits-v (st 'anr 'anl 'anl)))
				`((runtime . ,(g 'anl 'anl 'anl)) (has-b . ,(g 'anl 'anl 'anr)) (digits-b . ,digits-b) (nat-b . ,(value digits-b)) (some-b . ,(g 'anl 'anr 'anl 'anr))
					(is-n . ,(g 'anl 'anr 'anr 'anl 'anl)) (size-n . ,(g 'anl 'anr 'anr 'anl 'anr)) (size-p . ,(g 'anl 'anr 'anr 'anr))
					(more . ,(g 'anr 'anl 'anl)) (nat-jp . ,(g 'anr 'anl 'anr 'anl)) (shifts . ,(g 'anr 'anl 'anr 'anr)) (topped . ,(g 'anr 'anr 'anl)) (nat-i . ,(g 'anr 'anr 'anr 'anl)) (ends . ,(g 'anr 'anr 'anr 'anr))
					(made . ,(st 'anl)) (digits-v . ,digits-v) (nat-v . ,(value digits-v)) (digits-f . ,(st 'anr 'anl 'anr)) (nat-c . ,(st 'anr 'anr 'anl 'anl)) (in-p . ,(st 'anr 'anr 'anl 'anr))
					(is-0 . ,(st 'anr 'anr 'anr 'anl)) (low-v . ,(st 'anr 'anr 'anr 'anr)))))
		(define (of ps) (λ (n d) ((cdr (assq n ps)) d)))
		(define (value-j p) (λ (d) `(Lsyl pSuccNat ,(p 'nat-jp d))))
		(define (passed p)
			(λ (d) (list (object 'hO) (number 'hI) (object 'hX) (object 'hB) (word-at (value-j p) d) (number 'hG) (number 'hR) (number 'hM) (number 'hP) (object 'hF) (object 'hZ) (number 'hT))))
		(define k105 (body-of 105))
		(define (runtime-of p) (λ (d) (p 'runtime d)))

		(define F (add-theorem F 'lplPlace0 `((,@names V0 class) (q ,@xs set) (bound g t9 d9 f9 v9 c9 set) ,@set-hyps) (str (given "V0") " -> (" (apply (body "V0") (cons "mz" xs)) ")")
			(let*
				((p (of (parts '(anl) '(anr)))) (nat-i (λ (d) (p 'nat-i d))) (nat-n (λ (d) (fst (p 'size-n d)))) (low-n (word-low nat-n (λ (d) (snd (p 'size-n d)))))
					(ends (λ (d) `(Lmpd ,(pth (up d) 'anr) (Lsyl (!! lplEndAt t9 d9 f9 v9 c9 ,V ,V ,V ,V ,V) ,(p 'ends d)))))
					(vals (λ (o n) (λ (d) (list o n (number 'hG) (object 'hF) (object 'hZ))))))
				`(exp (!! iald g (skr_sets ,((const 64 1) k105 1 (env-by 13 (λ (d) (cons (word-at (lit 0) d) ((passed p) d)))) (λ (env) ((const 64 0) (after 1 k105) 1 env (λ (env)
					((equal64 1 (lit 0) (lit 0) (λ (_) refl)) (after 2 k105) 1 env (λ (env) (branch (after 3 k105) 1 env 1
						(let ((k (then (after 3 k105)))) ((const 64 9) k 1 env (λ (env) (split-at equal64 (after 1 k) 1 env nat-i (lit 9)
							(λ (k d env) (jump 74 '(2 10 7 11 12) d env (vals (object 'hO) (number 'hP)) (runtime-of p) `(Lmpd ,(at d d) ,(fst (ends d)))))
							(λ (k d env)
								((sum 64 (λ (d) (fst (p 'more d))) (lit 1) nat-n low-n (λ (d) `(mpbird (Lsyl skxRemC ,(snd (p 'more d))) ,((plain nat-n low-n) d)))) k d env (λ (env)
									(jump 74 '(4 19 7 11 12) d env (λ (d) ((vals (object 'hX) (word-at nat-n d)) d)) (runtime-of p) `(Lmpd ,(at d d) ,(snd (ends d))))))))))))))))))))))))

		(theorem F lplIn ((P J N K class)) #"((pNat P /\ pNat J) /\ (pNat N /\ pNat K)) /\ (pAdd P J = N /\ ~ paLT P (ms K)) -> paLT (pAdd J K) N /\ paLT K P" (proof (by lia :cert (((1 1) (0 1)) ((1 1))))))
		(theorem F lplNext ((K P class)) #"(pNat K /\ pNat P) /\ paLT K P -> ~ paLT P K" (proof (by lia :cert ((0 1)))))
		(theorem F lplLow ((K P class)) #"(pNat K /\ pNat P) /\ (paLT K P /\ paLT P u100000000) -> paLT K word_mod64 /\ paLT (ms K) word_mod64" (proof (by lia :cert (((0 1) (1 1)) ((0 1) (1 1))))))
		(theorem F lplLowTop ((J K N class)) #"((pNat J /\ pNat K) /\ pNat N) /\ (paLT (pAdd J K) N /\ paLT N u100000000) -> paLT (pAdd J K) word_mod64" (proof (by lia :cert ((0 1) (1 1)))))
		(define step-names '(t9 d9 m9 v9 j8 k8 t8 d8 m8 v8 h e l m w y t7 d7 f7 v7 c7))
		(define F (add-theorem F 'lplPlaceS `((,@names V0 class) (q ,@xs k set) (bound g n ,@step-names set) ,@set-hyps)
			(str "((" (given "V0") #" /\ pNat k) /\ lplPlaceAll " round-args " V0 k) -> (" (apply (body "V0") (cons "(ms k)" xs)) ")")
			(let*
				((p (of (parts '(anl anl anl) '(anr)))) (nat-k (part 'anl 'anl 'anr)) (loop (part 'anl 'anr)) (nat-j (value-j p)) (nat-h (λ (d) `(Lsyl pSuccNat ,(nat-k d)))) (nat-n (λ (d) (fst (p 'size-n d)))) (nat-p (λ (d) (fst (p 'size-p d))))
					(sum-n (λ (d) (add (nat-j d) (nat-k d)))) (is-n (λ (d) (snd (at d 2)))) (nat-top (λ (d) `(Lsyl indNatCv ,(fst (at d 2))))) (in (λ (d) (at d 3)))
					(low-top (λ (d) `(mpbird (Lsyl word_ltCongL ,(is-n d)) (Lsyl lplLowTop (iand (iand (iand ,(nat-j d) ,(nat-k d)) ,(nat-n d)) (iand ,(fst (in d)) ,(snd (p 'size-n d))))))))
					(lows (λ (d) `(Lsyl lplLow (iand (iand ,(nat-k d) ,(nat-p d)) (iand ,(snd (in d)) ,(snd (p 'size-p d))))))) (low-k (λ (d) (fst (lows d)))) (low-h (λ (d) (snd (lows d))))
					(atoms (λ (d) `((b . ,(p 'nat-b d)) (w . ,weight) (o . ,base) (c . ,(p 'nat-c d)))))
					(at-next (λ (d) `(Lsyl lzWeightNext ,(nat-k d)))))
				`(exp (!! iald g (skr_sets (!! opsUseNat n ,(sum-n 1)
					,(note `(Lsyl lplIn (iand (iand (iand ,(nat-p 2) ,(nat-j 2)) (iand ,(nat-n 2) ,(nat-k 2))) (iand ,(p 'is-n 2) ,(p 'in-p 2))))
						((const 64 1) k105 3 (env-by 13 (λ (d) (cons (word-at nat-h d) ((passed p) d)))) (λ (env) ((const 64 0) (after 1 k105) 3 env (λ (env)
							((equal64 0 nat-h (lit 0) (λ (d) '(mtd (La1i smMsNe) (exp (opsSym anr))))) (after 2 k105) 3 env (λ (env) (branch (after 3 k105) 3 env 0
								(let ((k (else-of (after 3 k105))))
									((difference nat-h (lit 1) nat-k low-k (λ (d) `(mpbird (Lsyl skxRemC (Lsyl lzPlaceNumber ,(nat-k d))) (Lsyl skxRemSelf (iand ,(nat-h d) ,(low-h d)))))) k 3 env (λ (env)
										((sum 64 nat-k nat-j nat-top low-top (λ (d) `(mpbird (Lsyl skxRemC ,(tr `(Daddcom ,(nat-k d) ,(nat-j d)) (sym (is-n d)))) ,((plain nat-top low-top) d)))) (after 1 k) 3 env (λ (env)
											(jump 106 '(15 2 3 4 5 6 7 8 9 10 11 12 13 17 18) 3 env
												(λ (d) (cons (word-at (lit 0) d) (append ((passed p) d) (list (word-at nat-k d) (word-at nat-top d))))) (runtime-of p)
												`(Lmpd
													(iand ,(p 'made 3) (iand (iand ,(p 'digits-v 3) ,(nat 0)) (iand
														,(tr `(Lsyl Taddeq2 ,(tr `(Lsyl Tmuleq1 (Dmul02 ,(p 'nat-b 3))) `(Dmul01 ,weight))) `(Dadd02 ,(p 'nat-v 3)))
														(Lsyl ordLtSuccSelf ,(p 'nat-v 3)))))
													(Lsyl (!! lrlRoundAt t9 d9 m9 v9 ,V ,V ,(num 0) ,V) (Lmpd (Lsyl pSuccNat ,(p 'nat-v 3)) (Lsyl (!! lrlRoundOf j8 k8 t8 d8 m8 v8 ,@hyps ,V)
														(iand
															(iand (iand ,(p 'runtime 3) ,(p 'has-b 3))
																(iand (iand ,(p 'digits-b 3) ,(p 'some-b 3)) (iand (iand ,(fst (in 3)) ,(p 'size-n 3)) (iand ,(nat-k 3) (iand ,(p 'size-p 3) ,(snd (in 3)))))))
															(iand (iand (iand ,(is-n 3) ,(p 'nat-jp 3)) ,(p 'shifts 3))
																(iand ,(p 'topped 3) (iand
																	(mpbid (Lsyl ordLtCongR ,(tr `(Lsyl Tmuleq2 ,(at-next 3)) (same-poly (atoms 3) '(* b (* w o)) '(* (* b w) o)))) ,(p 'low-v 3))
																	(Lsyl (!! lplPlaceI h e l m w) (!! iald h (!! iald e (!! iald l (!! iald m (!! iald w (exp ,(let*
																		((new (λ (d) (at d 4))) (nat-m (λ (d) (pth (new d) 'anr 'anr 'anr 'anl))) (digits-w (λ (d) (pth (new d) 'anr 'anr 'anl))) (more (λ (d) (add (mul (p 'nat-c d) base) (nat-m d)))))
																		`(!! opsUseNat y ,(more 4)
																			(Lmpd
																				(iand ,(fst (new 5)) (iand
																					(iand ,(digits-w 5) (Lsyl lplPut (iand
																						(iand (iand (iand ,(p 'digits-f 5) ,(p 'nat-c 5)) (iand ,(nat-k 5) ,(snd (in 5)))) ,(pth (new 5) 'anr 'anl))
																						,(snd (at 5 5)))))
																					(iand
																						(iand (Lsyl indNatCv ,(fst (at 5 5))) (Lsyl lplNext (iand (iand ,(nat-k 5) ,(nat-p 5)) ,(snd (in 5)))))
																						(iand
																							,(let ((as (append (atoms 5) `((m . ,(nat-m 5)) (v . ,((value digits-w) 5))))))
																								(tr `(Lsyl Taddeq2 (Lsyl Tmuleq1 (Lsyl Tmuleq2 ,(snd (at 5 5)))))
																									(same-poly as '(+ v (* (* b (+ (* c o) m)) w)) '(+ (+ v (* (* b m) w)) (* (* b c) (* w o))))
																									`(Lsyl Taddeq1 ,(pth (new 5) 'anr 'anr 'anr 'anr 'anr))
																									`(Lsyl Taddeq2 (Lsyl Tmuleq2 ,(sym (at-next 5))))
																									(p 'is-0 5)))
																							,(pth (new 5) 'anr 'anr 'anr 'anr 'anl)))))
																				(Lsyl (!! lplPlaceAt t7 d7 f7 v7 c7 ,V ,V ,V ,V ,V) ,(loop 5)))))))))))))))))))))))))))))))))))))))))
		(define F (induct F 'lplPlace `((,@names V0 class) (q set) ,@set-hyps) '(U I T P Y C L H M S O A X B JP VG VS VE VP F Z VT N NB V0) xs `(g n ,@step-names t6 d6 f6 v6 c6) (given "V0")
			`(!! lplPlace0 g t6 d6 f6 v6 c6 ,@hyps) `(!! lplPlaceS g n ,@step-names ,@hyps)))

		# -- The start, with the dividend V in the rest and only 0 in the quotient

		(define start-names `(t5 d5 f5 v5 c5 j4 k4 t4 d4 f4 v4 c4 g n ,@step-names t6 d6 f6 v6 c6))
		(define start-state (str #"(((lz_madeBoth H N d X t VP f O /\ " (head-of "d") #") /\ (lz_digits d N v /\ lz_digits f VP mz)) /\ paLT v (pMul NB (lz_weight VP)))"))
		(define start-facts (str (given "v") #" /\ " start-state))
		(define start-text (str start-facts " -> " (goes "t" (env-to "VP") 105)))
		(define F (add-theorem F 'lplBegin1 `((,@names class) (q t d f v set) (bound ,@start-names set) ,@set-hyps) start-text
			(let*
				((st (λ path (apply part (cons 'anr path)))) (digits-b (part 'anl 'anl 'anr 'anl 'anl)) (nat-p (pth 'anl 'anl 'anr 'anr 'anr 'anl)) (none `(Dmul01 ,weight)))
				`(Lmpd
					(iand ,((st 'anl 'anl) 0) (iand
						(iand ,((st 'anl 'anr 'anl) 0) (mpbird (Lsyl lzDigitsC (iand ,refl ,none)) ,((st 'anl 'anr 'anr) 0)))
						(iand (iand ,(nat 0) (Lsyl ordIrrefl ,nat-p)) (iand
							,(tr `(Lsyl Taddeq2 ,(tr `(Lsyl Tmuleq1 (Dmul02 ,((value digits-b) 0))) none)) `(Dadd02 ,((value (st 'anl 'anr 'anl)) 0)))
							,((st 'anr) 0)))))
					(Lsyl (!! lplPlaceAt t5 d5 f5 v5 c5 ,V ,V ,V ,V ,(num 0)) (Lmpd ,nat-p (Lsyl (!! lplPlaceOf j4 k4 t4 d4 f4 v4 c4 g n ,@step-names t6 d6 f6 v6 c6 ,@hyps) anl)))))))
		(define F (add-theorem F 'lplBegin `((,@names class) (q t d f v set) ,@set-hyps) start-text (named `(!! lplBegin1 ,@(closed start-names) ,@hyps))))
))
