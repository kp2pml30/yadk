# The rounds of the division at 1 place: the divisor is taken off the rest until it is more than the rest
(define-library (frontend lisp lower proof roundloop)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend lisp dialect every) every induct)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp lower proof makes) body-of)
		(only (frontend lisp lower proof lets) const equal64 sum difference shl shl-by shr-by or64 divu after lit split-at)
		(only (frontend lisp lower proof digitops) read-digit)
		(only (frontend lisp lower proof digitloop) object number part goes env-of any word far-place plain made-env)
		(only (frontend lisp lower proof rounds) nat mul add tr sym part-of count value word-at word-low env-by jump)
		(only (frontend lisp lower proof headed) read-under)
		(only (frontend lisp lower proof offloop) head-of closed)
		(prefix (only (frontend lisp lower proof compares) F) frontend/lisp/lower/proof/compares:)
		(prefix (only (frontend lisp lower proof estimate) F) frontend/lisp/lower/proof/estimate:)
		(prefix (only (frontend lisp lower proof twomade) F) frontend/lisp/lower/proof/twomade:))
	(export F place-body steps on-object)
	(begin
		(define F (unit "frontend/lisp/lower/proof/roundloop"))
		(import-unit F frontend/lisp/lower/proof/compares:F)
		(import-unit F frontend/lisp/lower/proof/estimate:F)
		(import-unit F frontend/lisp/lower/proof/twomade:F)
		(define V 'xSetS)
		(define base '(La1i lzBaseNat))
		(define weight '(La1i lzWeightNat))
		(define power '(La1i word_powNat))

		# the lets of OPS in turn, each a pair of how many lets it runs and the step
		(define (steps ops k d env go)
			(if (null? ops) (go k d env) ((cdar ops) k d env (λ (env) (steps (cdr ops) (after (caar ops) k) d env go)))))
		# the read OP where the object at K is the one that IS says
		(define (on-object k is op) (λ (rest d env go) (op rest d (made-env env k is) (λ (made) (go (cons (car made) env))))))

		(def F lz_madeBoth ((H N D X G M E Y class) (dummy j set)) wff #"E. j (lz_madeAt H j N D X /\ lz_madeAt j G M E Y)")
		(theorem F lrlBothE ((H N D X G M E Y class) (bound j set)) #"lz_madeBoth H N D X G M E Y -> E. j (lz_madeAt H j N D X /\ lz_madeAt j G M E Y)" 'Lid)
		(theorem F lrlBothI ((H N D X G M E Y class) (bound j set)) #"E. j (lz_madeAt H j N D X /\ lz_madeAt j G M E Y) -> lz_madeBoth H N D X G M E Y" 'Lid)
		(theorem F lrlDigitC ((D I J X class)) "I = J -> (lz_digitAt D I X <-> lz_digitAt D J X)" (proof (by congr)))
		(theorem F lrlCutC ((X Y M Q R class)) "X = Y -> (lz_cut X M Q R <-> lz_cut Y M Q R)" (proof (by congr)))
		(theorem F lrlNever ((N class)) #"pNat N -> ~ paLT N mz" (proof (by lia)))
		(theorem F lrlNot ((K N class)) #"(pNat K /\ pNat N) /\ paLT K N -> ~ paLT N (ms K)" (proof (by lia :cert ((0 1)))))
		(theorem F lrlBelow ((K T class)) #"(pNat K /\ pNat T) /\ (T = ms K /\ paLT T u100000000) -> paLT K u100000000" (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F lrlEight ((K class)) #"pNat K /\ paLT K u100000000 -> paLT (pMul u8 K) word_mod64" (proof (by lia :cert ((0 8)))))
		(theorem F lrlCounts ((S R class)) #"(pNat S /\ pNat R) /\ (pAdd S R = u20 /\ paLT mz R) -> (paLT (pAdd S u20) u40 /\ paLT (pAdd S u20) word_mod64) /\ (paLT S u40 /\ (paLT R u40 /\ paLT R word_mod64))" (proof (by lia :cert ((((0 1) (1 1)) ((0 1))) (((0 1)) (((0 1)) ((0 1))))))))
		(theorem F lrlSomeOne ((M class)) #"pNat M /\ paLT mz M -> ~ paLT M (ms mz)" (proof (by lia :cert ((0 1)))))
		(theorem F lrlQuotientLow ((X M Q R class)) #"((pNat M /\ paLT mz M) /\ (pNat Q /\ pNat R)) /\ (lz_cut X M Q R /\ paLT X word_mod64) -> paLT Q word_mod64"
			(let ((m (pth 'anl 'anl 'anl)) (q (pth 'anl 'anr 'anl)) (r (pth 'anl 'anr 'anr)) (is '(Lsyl anl (Lsyl lesCutE (Lsyl anl anr)))))
				`(Lsyl lguThenLt (iand (iand (iand ,q (mpbird (Lsyl bNatCong ,is) ,(add (mul m q) r))) (La1i ,(bkM-nat (expt 2 64)))) (iand
					(Lsyl lguThen (iand (iand (iand (mpbird (Lsyl bNatCong ,is) ,(add (mul m q) r)) ,(mul m q)) ,q) (iand
						(Lsyl lguGe (iand (iand ,(mul m q) ,r) ,is))
						(mpbid (noteqd (Lsyl ordLtCongR (Dmul11 ,q))) (Lsyl lz_timesKeep (iand (iand (iand ,m (La1i (ax_mp pZeroNat pSuccNat))) ,q) (Lsyl lrlSomeOne (Lsyl anl anl))))))))
					,(snd 'anr))))))

		# -- What holds at a round: the rest V, of which the digit M has been taken off R0, is below K. FO are the octets of the quotient

		(define (both d t f) (str "lz_madeBoth H N " d " X " t " VP " f " O"))
		(define (env-to q) (env-of (word q) (any "O") (word "A") (any "X") (any "B") (word "(ms JP)") (word "VG") (word "VS") (word "VE") (word "VP") (any "F") (any "Z") (word "VT")))
		(define (env106 m)
			(env-of (word m) (any "O") (word "A") (any "X") (any "B") (word "(ms JP)") (word "VG") (word "VS") (word "VE") (word "VP") (any "F") (any "Z") (word "VT") (word "Q") (word "VH")))
		(define (sum-of v m q) (str "pAdd " v " (pMul (pMul NB " m ") (lz_weight " q ")) = R0"))
		(define (state f)
			(λ (k t d m v) (str "((" (both d t f) #" /\ " (head-of d) #") /\ ((lz_digits " d " N " v #" /\ pNat " m #") /\ (" (sum-of v m "Q") #" /\ paLT " v " " k ")))")))
		(define fixed106 '(U I T P Y C L H M S O A X B JP VG VS VE VP F Z VT Q VH N NB FO R0))
		(define (round-body f) (λ (k t d m v) (str ((state f) k t d m v) " -> " (goes t (env106 m) 106))))
		(define F (every F 'lrlRound fixed106 '(t d m v) (round-body "FO")))
		(theorem F lrlEnvC ((U I T P Y C L H M S O A X B JP VG VS VE VP F Z VT Q VH W E class))
			(str "W = E -> (" (goes "H" (env106 "W") 106) " <-> " (goes "H" (env106 "E") 106) ")") (proof (by congr)))
		# the digit M is written at place K, where the rest is less than the divisor
		(define fixed105 '(U I T P Y C L H M S O A X B JP VG VS VE VP F Z VT N NB FO R0))
		(define (place-body fo)
			(λ (k h d f m v)
				(str "((" (both d h f) #" /\ " (head-of d) #") /\ ((lz_digitAt " f " " k " " m #" /\ lz_digitsBut " fo " " f " " k #") /\ (lz_digits " d " N " v #" /\ (pNat " m
					#" /\ (paLT " v " (pMul NB (lz_weight " k #")) /\ " (sum-of v m k) "))))) -> " (goes h (env-to k) 105))))
		(define F (every F 'lrlPlace fixed105 '(h d f m v) (place-body "FO")))

		(define given
			(str #"(((lz_hasRuntime P /\ lz_hasOctets H B q) /\ ((lz_digits q (ms JP) NB /\ paLT mz NB) /\ ((paLT (pAdd (ms JP) Q) N /\ (pNat N /\ paLT N u100000000)) /\ "
				#"(pNat Q /\ ((pNat VP /\ paLT VP u100000000) /\ paLT Q VP))))) /\ (((VH = pAdd (ms JP) Q /\ pNat JP) /\ (((pNat VS /\ pNat VR) /\ pAdd VS VR = u20) /\ paLT mz VR)) /\ "
				#"((lz_topped NB (lz_weight JP) AA (pow2 VS) (pow2 VR) VT /\ paLT mz VT) /\ (paLT R0 (pMul (pMul NB (lz_weight Q)) lz_base) /\ "
				"lrlPlaceAll U I T P Y C L H M S O A X B JP VG VS VE VP F Z VT N NB r R0 Q))))"))
		(define all-args " U I T P Y C L H M S O A X B JP VG VS VE VP F Z VT Q VH N NB r R0 ")
		(define names '(U I T P Y C L H M S O A X B JP VG VS VE VP F Z VT Q VH VR AA N NB R0))
		(define set-hyps
			'((hO #"xSet O") (hI #"xSet A") (hX #"xSet X") (hB #"xSet B") (hG #"xSet VG") (hR #"xSet VS") (hM #"xSet VE") (hP #"xSet VP") (hF #"xSet F") (hZ #"xSet Z") (hT #"xSet VT") (hH #"xSet VH")))
		(define hyps (map car set-hyps))
		(define round-given (str "(((" given #" /\ pNat k) /\ lrlRoundAll" all-args #"k) /\ " ((state "r") "(ms k)" "t" "d" "m" "v") ")"))

		# the parts of `round-given`, which is at PRE of the context
		(define (parts pre)
			(let*
				((g (λ path (apply part (append pre '(anl anl anl) path)))) (st (λ path (apply part (append pre '(anr) path))))
					(digits-b (g 'anl 'anr 'anl 'anl)) (digits-v (st 'anr 'anl 'anl)))
				`((runtime . ,(g 'anl 'anl 'anl)) (has-b . ,(g 'anl 'anl 'anr)) (digits-b . ,digits-b) (nat-b . ,(value digits-b)) (some-b . ,(g 'anl 'anr 'anl 'anr))
					(top-in . ,(g 'anl 'anr 'anr 'anl 'anl)) (size-n . ,(g 'anl 'anr 'anr 'anl 'anr)) (nat-n . ,(g 'anl 'anr 'anr 'anl 'anr 'anl)) (nat-q . ,(g 'anl 'anr 'anr 'anr 'anl)) (size-p . ,(g 'anl 'anr 'anr 'anr 'anr))
					(is-top . ,(g 'anr 'anl 'anl 'anl)) (nat-jp . ,(g 'anr 'anl 'anl 'anr)) (nat-j . ,(count digits-b)) (shifts . ,(g 'anr 'anl 'anr 'anl)) (some-r . ,(g 'anr 'anl 'anr 'anr))
					(topped . ,(g 'anr 'anr 'anl 'anl)) (some-t . ,(g 'anr 'anr 'anl 'anr)) (low-0 . ,(g 'anr 'anr 'anr 'anl)) (placed . ,(g 'anr 'anr 'anr 'anr))
					(nat-k . ,(apply part (append pre '(anl anl anr)))) (loop . ,(apply part (append pre '(anl anr))))
					(both . ,(st 'anl 'anl)) (head . ,(st 'anl 'anr)) (digits-v . ,digits-v) (nat-v . ,(value digits-v)) (nat-m . ,(st 'anr 'anl 'anr)) (is-0 . ,(st 'anr 'anr 'anl)) (low-v . ,(st 'anr 'anr 'anr)))))
		(define (of ps) (λ (n d) ((cdr (assq n ps)) d)))
		(define (low-rest p d)
			`(Lsyl lesUnder (iand (iand (iand ,(p 'nat-v d) ,(mul (mul (p 'nat-b d) (p 'nat-m d)) weight)) ,(mul (mul (p 'nat-b d) weight) base)) (iand ,(p 'is-0 d) ,(p 'low-0 d)))))
		# the digits of the rest up to the highest that is not 0
		(define (digits-top p d)
			(let ((nat-i (add (p 'nat-j d) (p 'nat-q d))) (nat-m (mul (mul (p 'nat-b d) weight) base)))
				`(Lsyl lz_digitsLow (iand
					(iand ,(p 'digits-v d) (iand (Lsyl pSuccNat ,nat-i) (Lsyl lrlNot (iand (iand ,nat-i ,(p 'nat-n d)) ,(p 'top-in d)))))
					(Lsyl lesTop (iand (iand (iand ,(p 'nat-v d) ,(p 'nat-b d)) (iand ,(p 'nat-j d) ,(p 'nat-q d))) (iand
						(Lsyl anr (Lsyl anr (Lsyl lz_digitsNat ,(p 'digits-b d)))) ,(low-rest p d))))))))
		(define (value-j p) (λ (d) `(Lsyl pSuccNat ,(p 'nat-jp d))))
		# the names of a block from O to VH
		(define (passed p)
			(λ (d) (list (object 'hO) (number 'hI) (object 'hX) (object 'hB) (word-at (value-j p) d) (number 'hG) (number 'hR) (number 'hM) (number 'hP) (object 'hF) (object 'hZ) (number 'hT)
				(word-at (λ (d) (p 'nat-q d)) d) (number 'hH))))
		(define (word-m p d) (word-at (λ (d) (p 'nat-m d)) d))
		(define sets '(q r t d m v k))
		(define (add-closed F name raw classes bounds stmt proof)
			(let ((F (add-theorem F raw `((,@names ,@classes class) (,@sets set) (bound ,@bounds set) ,@set-hyps) stmt proof)))
				(add-theorem F name `((,@names ,@classes class) (,@sets set) ,@set-hyps) stmt (named `(!! ,raw ,@(closed bounds) ,@hyps)))))

		# -- The digit E more is taken off, and the round is done again

		(define F (add-closed F 'lrlTake 'lrlTake1 '(E) '(j i o h f u n w t9 d9 m9 v9)
			(str round-given #" /\ ((pNat E /\ paLT mz E) /\ ~ paLT v (pMul (pMul NB E) (lz_weight Q))) -> "
				(goes "t" (env-of (word "E") (any "O") (word "A") (any "X") (any "B") (word "(ms JP)") (word "VG") (word "VS") (word "VE") (word "VP") (any "F") (any "Z") (word "VT") (word "Q") (word "VH") (word "m")) 110))
			(let*
				((p (of (parts '(anl)))) (nat-e (part 'anr 'anl 'anl)) (some-e (part 'anr 'anl 'anr)) (not-over (part 'anr 'anr)) (more (λ (d) (add (p 'nat-m d) (nat-e d))))
					(nat-u (value (λ (d) (fst (at d 7))))) (found (λ (d) (at d 5))) (taken (λ (d) (mul (mul (p 'nat-b d) (nat-e d)) weight))))
				(uses '(j) `(Lsyl (!! lrlBothE j) ,(p 'both 0))
					(uses '(i) `(Lsyl (!! lz_madeTwice i) ,(at 1 1))
						(uses '(o) `(Lsyl (!! ldlMadeE o) ,(fst (at 2 2)))
							(note `(Lsyl lz_countingStore ,(snd (at 3 3)))
								(note `(Lsyl lesFound (iand (iand (iand (iand ,(p 'nat-v 4) ,(p 'nat-b 4)) (iand ,(p 'nat-m 4) ,(nat-e 4))) ,weight) (iand (iand ,(p 'is-0 4) ,(p 'low-0 4)) ,(not-over 4))))
									`(Lsyl (ltkBegin ,@hyps) (iand
										(iand
											(iand ,(p 'runtime 5) (Lsyl lz_hasOctetsKeep (iand ,(p 'has-b 5) ,(snd (at 5 4)))))
											(iand (iand ,(p 'digits-b 5) (iand ,(p 'top-in 5) ,(p 'size-n 5)))
												(iand
													(iand (iand ,(p 'nat-q 5) ,(p 'nat-v 5)) (iand ,(nat-e 5) (Lsyl lesFirst (iand (iand (iand ,(p 'nat-m 5) ,(nat-e 5)) ,base) ,(found 5)))))
													(iand ,(not-over 5) (iand
														(iand ,(p 'nat-m 5) (Lsyl lzDigitWide (iand ,(more 5) ,(found 5))))
														(Lsyl (!! ltkTakesI h f) (!! iald h (!! iald f (exp ,(uses '(u) `(Lsyl (!! ltkLeftE u) ,(snd (at 6 6)))
															`(!! opsUseNat n ,(more 7)
																(mpbid (Lsyl lrlEnvC ,(snd (at 8 8)))
																	(Lmpd
																		(iand
																			(iand (Lsyl (!! lrlBothI w) (Lsyl (!! lz_madeTwice w) (iand ,(fst (at 8 2)) ,(pth (at 8 6) 'anl 'anl)))) ,(pth (at 8 6) 'anl 'anr))
																			(iand (iand ,(fst (at 8 7)) (Lsyl indNatCv ,(fst (at 8 8))))
																				(iand
																					,(tr `(Lsyl Taddeq2 (Lsyl Tmuleq1 (Lsyl Tmuleq2 ,(snd (at 8 8)))))
																						`(Lsyl lesNext (iand (iand (iand (iand ,(nat-u 8) ,(p 'nat-b 8)) (iand ,(p 'nat-m 8) ,(nat-e 8))) ,weight) (iand ,(snd (at 8 7)) ,(p 'is-0 8)))))
																					(Lsyl lesDrops (iand (iand (iand ,(nat-u 8) ,(taken 8)) ,(p 'nat-k 8)) (iand (iand ,(snd (at 8 7)) ,(p 'low-v 8))
																						(Lsyl lesTimesSome (iand (iand ,(mul (p 'nat-b 8) (nat-e 8)) ,weight) (iand
																							(Lsyl lesTimesSome (iand (iand ,(p 'nat-b 8) ,(nat-e 8)) (iand ,(p 'some-b 8) ,(some-e 8))))
																							(Lsyl lzWeightSome ,(p 'nat-q 8)))))))))))
																		(Lsyl (!! lrlRoundAt t9 d9 m9 v9 ,V ,V ,V ,V) ,(p 'loop 8)))))))))))))))
										(iand (iand ,(snd (at 5 2)) ,(p 'head 5)) (iand ,(digits-top p 5) ,(p 'digits-v 5)))))))))))))

		# -- The blocks behind the comparison, with the quotient E of the window

		(define env109 (env-of (any "O") (word "A") (any "X") (any "B") (word "(ms JP)") (word "VG") (word "VS") (word "VE") (word "VP") (any "F") (any "Z") (word "VT") (word "Q") (word "VH") (word "m") (word "E")))
		(define more-given
			(str round-given #" /\ ((pNat E /\ paLT E word_mod64) /\ ((E = mz -> ~ paLT v (pMul NB (lz_weight Q))) /\ ~ paLT v (pMul (pMul NB E) (lz_weight Q)))) -> "))
		(define nat-more (part 'anr 'anl 'anl))
		(define (vals109 p nat-e) (λ (d) (append ((passed p) d) (list (word-m p d) (word-at nat-e d)))))
		(define more (of (parts '(anl))))
		(define (runtime-of p) (λ (d) (p 'runtime d)))
		(define F (add-closed F 'lrlMore 'lrlMore1 '(E) '(g) (str more-given (goes "t" env109 109))
			(let*
				((p more) (vals110 (λ (nat-f) (λ (d) (cons (word-at nat-f d) (append ((passed p) d) (list (word-m p d))))))) (k (body-of 109))
					(take (λ (one nat-f k d env some over) (jump 110 (cons one (iota 1 1 16)) d env (vals110 nat-f) (runtime-of p) `(Lsyl (lrlTake ,@hyps) (iand (Lsyl anl ,(up d)) (iand (iand ,(nat-f d) ,some) ,over)))))))
				`(!! iald g (skr_sets ,((const 64 1) k 1 (env-by 16 (vals109 p nat-more)) (λ (env) ((const 64 0) (after 1 k) 1 env (λ (env)
					(split-at equal64 (after 2 k) 1 env nat-more (lit 0)
						(λ (k d env) (take 17 (lit 1) k d env `(La1i ,(bkM-lt 0 1))
							`(mpbird (noteqd (Lsyl ordLtCongR (Lsyl Tmuleq1 ,(tr '(La1i (Tmuleq2 lbiOneIs)) `(Dmul12 ,(p 'nat-b d)))))) (Lmpd ,(at d d) ,(pth (up d) 'anr 'anr 'anl)))))
						(λ (k d env) (take 16 nat-more k d env `(sylc ordNonzero ,(nat-more d) ,(at d d)) (pth (up d) 'anr 'anr 'anr)))))))))))))
		(define F (add-closed F 'lrlOver 'lrlOver1 '(E) '(g) (str more-given (goes "t" env109 108))
			`(!! iald g (skr_sets ,(jump 109 (iota 1 1 17) 1 (env-by 16 (vals109 more nat-more)) (vals109 more nat-more) (runtime-of more) `(Lsyl (lrlMore ,@hyps) ,(up 1)))))))

		# -- The loop

		(define F (add-theorem F 'lrlRound0 `((,@names class) (q r t d m v set) ,@set-hyps) (str given " -> (" ((round-body "r") "mz" "t" "d" "m" "v") ")")
			`(exp (sylc absurd (Lsyl lrlNever ,((value (part 'anr 'anr 'anl 'anl)) 0)) ,(pth 'anr 'anr 'anr 'anr)))))

		(define F (add-closed F 'lrlRoundS 'lrlRoundS1 '() '(g j w i o c p u h x y s e h8 f8 h9 d9 f9 m9 v9)
			(str "(" given #" /\ pNat k) /\ lrlRoundAll" all-args "k -> (" ((round-body "r") "(ms k)" "t" "d" "m" "v") ")")
			(let*
				((p (of (parts '()))) (fact (λ (n) (λ (d) (p n d)))) (all (λ (d) (up d)))
					(is-o (λ (d) (fst (at d 6)))) (has (λ (d) `(Lsyl lz_countingOctets ,(snd (at d 6))))) (once (λ (d) (pth (at d 7) 'anl 'anl)))
					(read (λ path (λ (d) (apply pth (cons (at d 10) path))))) (windowed (read 'anr))
					(digit-c (read 'anl 'anl 'anl 'anr)) (digit-p (read 'anl 'anl 'anr 'anl)) (under (read 'anl 'anl 'anr 'anr)) (is-v (read 'anl 'anr 'anl)) (nat-h (λ (d) `(Lsyl indNatCv ,((read 'anl 'anr 'anr 'anl) d))))
					(div-h (read 'anl 'anr 'anr 'anr)) (digits-x (read 'anl 'anl 'anl 'anl)) (nat-c (part-of digit-c 'anl 'anr 'anl)) (nat-p (part-of digit-p 'anl 'anr 'anl)) (nat-u (λ (d) `(Lsyl anl (Lsyl lz_underDigit ,(under d)))))
					(words (λ path (λ (d) (apply pth (cons (at d 11) path))))) (ors (λ (side) (λ (d) (pth (at d 12) side))))
					(cut (λ (d) (snd (at d 13)))) (nat-e (λ (d) `(Lsyl indNatCv ,(pth (at d 13) 'anl 'anl)))) (fin-s (λ (d) (pth (at d 13) 'anl 'anr))) (nat-s (λ (d) `(Lsyl indNatCv ,(fin-s d))))
					(case-c (λ (d) (fst (at d 14)))) (not-over (λ (d) (snd (at d 14))))
					(nat-j (value-j p)) (nat-q (fact 'nat-q)) (nat-k1 (λ (d) (add (p 'nat-jp d) (nat-q d)))) (nat-k2 (λ (d) (add (nat-j d) (nat-q d))))
					(is-k2 (λ (d) `(Lsyl lmpSuc (iand ,(p 'nat-jp d) ,(nat-q d))))) (is-top (λ (d) (tr (p 'is-top d) (is-k2 d))))
					(nat-top (λ (d) `(mpbird (Lsyl bNatCong ,(p 'is-top d)) ,(nat-k2 d))))
					(low-top (λ (d) `(mpbird (Lsyl word_ltCongL ,(p 'is-top d)) (Lsyl ltkLow1 (iand (iand (iand ,(nat-j d) ,(nat-q d)) ,(p 'nat-n d)) (iand ,(p 'top-in d) ,(snd (p 'size-n d))))))))
					(low-k1 (λ (d) `(Lsyl lrlBelow (iand (iand ,(nat-k1 d) ,(nat-top d)) (iand ,(is-top d) ,(low-top d))))))
					(counts (λ path (λ (d) (apply pth (cons `(Lsyl lrlCounts (iand ,(fst (p 'shifts d)) (iand ,(snd (p 'shifts d)) ,(p 'some-r d)))) path)))))
					(nat-a (λ (d) (pth (p 'shifts d) 'anl 'anl))) (nat-b (λ (d) (pth (p 'shifts d) 'anl 'anr))) (nat-a32 (λ (d) (add (nat-a d) (nat 32)))) (low-a32 (counts 'anl 'anr))
					(nat-x1 (λ (d) (mul (nat-c d) power))) (nat-x2 (λ (d) (mul (nat-p d) power))) (nat-y (λ (d) (add (nat-h d) (nat-x2 d)))) (nat-w (λ (d) (add (nat-y d) (nat-x1 d))))
					(low-x1 (words 'anl 'anl 'anl)) (low-x2 (words 'anl 'anl 'anr)) (low-y (words 'anl 'anr 'anl)) (low-w (words 'anl 'anr 'anr))
					(low-h (λ (d) `(Lsyl anl (Lsyl lesSum (iand (iand ,(nat-h d) ,(nat-x2 d)) ,(low-y d))))))
					(nat-t (λ (d) (pth `(Lsyl lesToppedE ,(p 'topped d)) 'anl 'anl 'anr 'anr)))
					(low-e (λ (d) `(Lsyl lrlQuotientLow (iand (iand (iand ,(nat-t d) ,(p 'some-t d)) (iand ,(nat-e d) ,(nat-s d))) (iand ,(cut d) ,(low-w d))))))
					(to-k1 (difference nat-top (lit 1) nat-k1 (word-low nat-k1 low-k1)
						(λ (d) `(mpbird (Lsyl skxRemC ,(tr `(Lsyl lzPlaceNumber ,(nat-k1 d)) (sym (is-top d)))) ,((plain nat-top (word-low nat-top low-top)) d)))))
					(read-c (read-digit once has (λ (d) `(mpbird (Lsyl lrlDigitC ,(p 'is-top d)) ,(digit-c d)))))
					(ops (list
						(cons 1 (const 64 1)) (cons 1 (const 64 0)) (cons 2 (far-place nat-top low-top)) (cons 1 (on-object 4 is-o read-c))
						(cons 1 (const 64 32)) (cons 1 (sum 64 nat-a (lit 32) nat-a32 low-a32 (plain nat-a32 low-a32)))
						(cons 1 (shl-by nat-c nat-a32 nat-x1 low-x1 (λ (d) `(Lsyl lbsShlBy (iand (iand ,(nat-a32 d) ,((counts 'anl 'anl) d)) ,((plain nat-x1 low-x1) d))))))
						(cons 1 to-k1) (cons 2 (far-place nat-k1 low-k1)) (cons 1 (on-object 4 is-o (read-digit once has digit-p)))
						(cons 1 (shl-by nat-p nat-a nat-x2 low-x2 (λ (d) `(Lsyl lbsShlBy (iand (iand ,(nat-a d) ,((counts 'anr 'anl) d)) ,((plain nat-x2 low-x2) d))))))
						(cons 1 to-k1)
						(cons 1 (shl nat-k1 (λ (d) (mul (nat 8) (nat-k1 d))) (λ (d) `(Lsyl lrlEight (iand ,(nat-k1 d) ,(low-k1 d)))) (λ (d) `(Dmulcom ,(nat-k1 d) ,(nat 8)))))
						(cons 1 (on-object 4 is-o (read-under once has (fact 'head) under)))
						(cons 1 (difference (lit 32) nat-a nat-b (counts 'anr 'anr 'anr)
							(λ (d) `(mpbird (Lsyl skxRemC ,(tr `(Daddcom ,(nat-b d) ,(nat-a d)) (snd (p 'shifts d)))) (Lsyl skxRemSelf (iand ,(nat 32) (La1i ,(bkM-lt 32 (expt 2 64)))))))))
						(cons 1 (shr-by nat-u nat-b nat-h low-h (λ (d) `(Lsyl lbsShrBy (iand (iand ,(nat-b d) ,((counts 'anr 'anr 'anl) d)) ,(div-h d))))))
						(cons 1 (or64 nat-x2 nat-h nat-y low-y (ors 'anl))) (cons 1 (or64 nat-x1 nat-y nat-w low-w (ors 'anr)))
						(cons 1 (divu nat-w nat-t nat-e low-e (λ (d) `(Lsyl lz_cutDiv (iand (iand ,(nat-t d) (iand ,(nat-e d) ,(fin-s d))) ,(cut d))))))))
					(k (body-of 106)) (vals (λ (d) (cons (word-m p d) ((passed p) d))))
					(kept (λ (d) `(Lsyl lz_hasOctetsKeep (iand ,(p 'has-b d) ,(snd (at d 4)))))) (as-given (λ (d) (up d))) (word-e (λ (d) `(iand ,(nat-e d) ,(low-e d))))
					# where the window has no quotient
					(compared (λ (d)
						(let ((e-0 (at d d)))
							`(Lsyl (lcrBegin ,@hyps ,V) (iand
								(iand
									(iand (iand ,(p 'runtime d) ,(kept d)) (iand ,(at d 2) (iand
										(iand (iand ,(nat-j d) (iand ,(p 'size-n d) ,(p 'top-in d))) (iand ,(nat-q d) ,(p 'size-p d)))
										(iand ,(p 'nat-m d) (Lsyl lesNow (iand (iand (iand (iand ,(p 'nat-v d) ,(p 'nat-b d)) ,(p 'nat-m d)) ,weight) (iand ,(p 'is-0 d) ,(p 'low-0 d))))))))
									(iand
										(exp (Lsyl (!! lcrThenI h8 f8) (!! iald h8 (!! iald f8 (exp ,(let ((d (+ d 2)))
											`(Lmpd
												(iand
													(iand (Lsyl (!! lrlBothI j) ,(ex '(j) `(iand ,(fst (at d 2)) ,(fst (at d d))))) ,(p 'head d))
													(iand ,(snd (at d d)) (iand ,(p 'digits-v d) (iand ,(p 'nat-m d) (iand ,(at d (- d 1)) ,(p 'is-0 d))))))
												(Lsyl (!! lrlPlaceAt h9 d9 f9 m9 v9 ,V ,V ,V ,V ,V) ,(p 'placed d)))))))))
										(exp ,(let ((d (+ d 1)))
											`(Lsyl (lrlOver ,@hyps) (iand ,(as-given d) (iand ,(word-e d) (iand (exp (Lsyl ,(at d d) anl)) ,(not-over d)))))))))
								(iand
									(mpbird (Lsyl lzDigitsC (iand ,refl ,(tr (is-v d) `(Lsyl Taddeq2 ,(tr `(Lsyl Tmuleq1 (Lmpd ,e-0 ,(case-c d))) `(Dmul01 ,weight))) `(Dadd02 ,((value digits-x) d))))) ,(digits-x d))
									,(p 'digits-b d))))))))
				`(exp (!! iald g (skr_sets ,(uses '(j) `(Lsyl (!! lrlBothE j) ,(p 'both 1))
					(uses '(w) `(Lsyl (!! ldlMadeE w) ,(fst (at 2 2)))
						(note `(Lsyl lz_countingStore ,(snd (at 3 3)))
							(uses '(i) `(Lsyl (!! lz_madeTwice i) ,(at 4 2))
								(uses '(o) `(Lsyl (!! ldlMadeE o) ,(snd (at 5 5)))
									(note `(Lsyl lz_countingStore ,(snd (at 6 6)))
										(note (digits-top p 7)
											(note `(Lsyl lz_estimate (iand (iand ,(p 'topped 8) (iand ,(p 'nat-jp 8) ,(nat-q 8))) (iand ,(at 8 8) ,(low-rest p 8))))
												(uses '(x c y p u h) `(Lsyl (!! lesE x c y p u h) ,(at 9 9))
													(note `(Lsyl lz_estimateWords (iand ,(windowed 10) ,(nat-a 10)))
														(note `(Lsyl lz_estimateOrs (iand ,(windowed 11) ,(p 'shifts 11)))
															(uses '(s e) `(Lsyl (!! lz_cutSome e s) (iand ,(nat-w 12) (iand ,(nat-t 12) ,(p 'some-t 12))))
																(note `(Lsyl lz_estimateCase (iand (iand ,(windowed 13) (iand ,(nat-e 13) ,(nat-s 13))) (mpbird (Lsyl lrlCutC ,((words 'anr) 13)) ,(cut 13))))
																	(steps ops k 14 (env-by 15 vals) (λ (k d env)
																		(split-at equal64 k d env nat-e (lit 0)
																			(λ (k d env)
																				(jump 107 '(6 2 3 4 5 6 7 8 9 10 11 12 13 14 15 1 36) d env
																					(λ (d) (cons (word-at nat-j d) (append ((passed p) d) (list (word-m p d) (word-at nat-e d))))) (fact 'runtime) (compared d)))
																			(λ (k d env)
																				(jump 109 '(2 3 4 5 6 7 8 9 10 11 12 13 14 15 1 36) d env (vals109 p nat-e) (fact 'runtime)
																					`(Lsyl (lrlMore ,@hyps) (iand ,(as-given d) (iand ,(word-e d)
																						(iand (exp (sylc absurd (Lsyl ,(at d d) anl) anr)) ,(not-over d)))))))))))))))))))))))))))))
		(define F (induct F 'lrlRound `((,@names class) (q r set) ,@set-hyps) '(U I T P Y C L H M S O A X B JP VG VS VE VP F Z VT Q VH N NB r R0) '(t d m v) '() given
			`(lrlRound0 ,@hyps) `(lrlRoundS ,@hyps)))
))
