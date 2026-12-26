# The window of a round of the division: the digits it is made of, its words, and what its quotient says
(define-library (frontend lisp lower proof estimate)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend lisp lower proof rounds) nat mul add tr sym part-of count value)
		(only (frontend lisp lower proof polys) poly-nat same-poly)
		(prefix (only (frontend lisp lower proof window) F) frontend/lisp/lower/proof/window:)
		(prefix (only (frontend lisp lower proof orsum) F) frontend/lisp/lower/proof/orsum:)
		(prefix (only (frontend lisp lower proof digitprod) F) frontend/lisp/lower/proof/digitprod:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/estimate"))
		(import-unit F frontend/lisp/lower/proof/window:F)
		(import-unit F frontend/lisp/lower/proof/orsum:F)
		(import-unit F frontend/lisp/lower/proof/digitprod:F)
		(define base '(La1i lzBaseNat))
		(define weight '(La1i lzWeightNat))
		(define power '(La1i word_powNat))

		# -- Its digits

		(define parts-text
			(str #"(((lz_digits D (pAdd (ms J) Q) x /\ lz_digitAt D (pAdd (ms J) Q) c) /\ (lz_digitAt D (pAdd J Q) p /\ lz_under D (pAdd J Q) u)) /\ "
				#"(V = pAdd x (pMul c (lz_weight (pAdd (ms J) Q))) /\ (finiteNat h /\ word_div u Z h))) /\ "
				"lz_windowed y p c h (lz_weight Q) V B (lz_weight J) A S Z T"))
		(define some-parts (str "E. x E. c E. y E. p E. u E. h (" parts-text ")"))
		(def F lz_estimated ((D J Q V B A S Z T class) (dummy x c y p u h set)) wff some-parts)
		(theorem F lesE ((D J Q V B A S Z T class) (bound x c y p u h set)) (str "lz_estimated D J Q V B A S Z T -> " some-parts) 'Lid)
		(theorem F lesI ((D J Q V B A S Z T class) (bound x c y p u h set)) (str some-parts " -> lz_estimated D J Q V B A S Z T") 'Lid)
		(define windowed-text
			(str #"(((pNat X /\ pNat D) /\ (pNat C /\ pNat H)) /\ (pNat G /\ lz_topped B P A S Z T)) /\ (((paLT D lz_base /\ paLT H S) /\ ~ paLT (pMul X S) (pMul H (pMul P G))) /\ "
				#"(V = pAdd (pAdd X (pMul D (pMul P G))) (pMul C (pMul (pMul P G) lz_base)) /\ paLT V (pMul (pMul B G) lz_base)))"))
		(theorem F lesWindowedI ((X D C H G V B P A S Z T class)) (str windowed-text " -> lz_windowed X D C H G V B P A S Z T") 'Lid)
		(theorem F lesWindowedE ((X D C H G V B P A S Z T class)) (str "lz_windowed X D C H G V B P A S Z T -> " windowed-text) 'Lid)
		(theorem F lesToppedE ((B P A S Z T class))
			(str #"lz_topped B P A S Z T -> (((pNat A /\ pNat B) /\ (pNat P /\ pNat T)) /\ lz_split S Z) /\ ((paLT (pMul A S) lz_base /\ paLT B (pMul (ms A) P)) /\ "
				#"(~ paLT lz_base T /\ ~ paLT (pMul T P) (pMul B S)))") 'Lid)
		(theorem F lesSplitE ((S Z class)) #"lz_split S Z -> (pNat S /\ pNat Z) /\ (paLT mz S /\ pMul Z S = lz_base)" 'Lid)
		(theorem F lesPart ((U A L M B class)) #"((pNat U /\ pNat A) /\ (pNat L /\ pNat M)) /\ ((U = pAdd A L /\ paLT U M) /\ B = M) -> paLT A B" (proof (by lia :cert ((0 -1) (2 1) (1 -1)))))
		(theorem F lesSome1 () "paLT mz u100000000" (bkM-lt 0 (expt 2 32)))
		(theorem F lesSome () "paLT mz lz_base" 'lesSome1)
		(theorem F lesBaseNot () "~ lz_base = mz" '(mt (mpbid ordLtCongR (La1i lesSome)) (ax_mp pZeroNat ordIrrefl)))
		(theorem F lesSome2 ((Z S class)) #"(pNat Z /\ pNat S) /\ pMul Z S = lz_base -> paLT mz Z"
			`(sylc ordNonzero (Lsyl anl anl) (mtd (La1i lesBaseNot) (exp ,(tr (sym '(Lsyl anr anl)) '(Lsyl Tmuleq1 anr) '(Dmul01 (Lsyl anr (Lsyl anl anl))))))))
		(theorem F lz_estimateRaw ((D J Q V B A S Z T class) (bound x c y p u h l set))
			(str #"((lz_topped B (lz_weight J) A S Z T /\ (pNat J /\ pNat Q)) /\ (lz_digits D (ms (pAdd (ms J) Q)) V /\ paLT V (pMul (pMul B (lz_weight Q)) lz_base))) -> "
				"lz_estimated D J Q V B A S Z T")
			(let*
				((g (λ (d . path) (apply pth (cons (up d) path)))) (nat-j (λ (d) (g d 'anl 'anr 'anl))) (nat-q (λ (d) (g d 'anl 'anr 'anr))) (nat-k (λ (d) (add (nat-j d) (nat-q d)))) (nat-k2 (λ (d) (add `(Lsyl pSuccNat ,(nat-j d)) (nat-q d))))
					(suc (λ (d) `(Lsyl lmpSuc (iand ,(nat-j d) ,(nat-q d))))) (topped (λ (d) (g d 'anl 'anl))) (split (λ (d . path) (apply pth (cons `(Lsyl lesSplitE (Lsyl anr (Lsyl anl (Lsyl lesToppedE ,(topped d))))) path))))
					(nat-s (λ (d) (split d 'anl 'anl))) (nat-z (λ (d) (split d 'anl 'anr)))
					(low-digits (λ (d) (pth (at d 2) 'anl 'anl))) (under (λ (d) (at d 3))) (digit-u (λ (d) `(Lsyl lz_underDigit ,(under d)))) (nat-u (λ (d) (fst (digit-u d))))
					(fin-h (λ (d) (pth (at d 4) 'anl 'anl))) (nat-h (λ (d) `(Lsyl indNatCv ,(fin-h d)))) (fin-l (λ (d) (pth (at d 4) 'anl 'anr))) (nat-l (λ (d) `(Lsyl indNatCv ,(fin-l d)))) (cut (λ (d) (snd (at d 4))))
					(is-k (λ (d) `(Lsyl lzWeightAdd (iand ,(nat-j d) ,(nat-q d)))))
					(turned (λ (d) (tr (fst (cut d)) `(Lsyl Taddeq1 (Dmulcom ,(nat-z d) ,(nat-h d))))))
					(moved (λ (d) `(Lsyl lz_shiftedUnder (iand (Lsyl anr (Lsyl anl (Lsyl lesToppedE ,(topped d))))
						(iand (iand ,(low-digits d) ,(under d)) (iand (iand ,(nat-h d) ,(nat-l d)) (iand ,(turned d) ,(snd (cut d)))))))))
					(digit-p (λ (d) (pth (at d 2) 'anl 'anr))) (digit-c (λ (d) (pth (at d 1) 'anl 'anr))))
				(uses '(x c) `(Lsyl (!! lz_digitsLast x c) (iand ,(nat-k2 0) ,(g 0 'anr 'anl)))
					(uses '(y p) `(Lsyl (!! lz_digitsLast y p) (iand ,(nat-k 1) (mpbid (Lsyl lzDigitsC (iand ,(suc 1) ,refl)) ,(pth 'anr 'anl 'anl))))
						(uses '(u) `(Lsyl (!! lz_underSome u) (iand ,(low-digits 2) (iand ,(nat-k 2) (Lsyl ordIrrefl ,(nat-k 2)))))
							(uses '(l h) `(Lsyl (!! lz_cutSome h l) (iand ,(nat-u 3) (iand ,(nat-z 3) (Lsyl lesSome2 (iand (iand ,(nat-z 3) ,(nat-s 3)) ,(split 3 'anr 'anr))))))
								`(Lsyl (!! lesI x c y p u h) ,(ex '(x c y p u h)
									`(iand
										(iand (iand (iand ,(pth (at 4 1) 'anl 'anl) ,(digit-c 4)) (iand ,(digit-p 4) ,(under 4)))
											(iand ,(snd (at 4 1)) (iand ,(fin-h 4) (Lsyl lz_cutDiv (iand (iand ,(nat-z 4) (iand ,(nat-h 4) ,(fin-l 4))) ,(cut 4))))))
										(Lsyl lesWindowedI (iand
											(iand (iand (iand ,((value low-digits) 4) ,(pth (digit-p 4) 'anl 'anr 'anl)) (iand ,(pth (digit-c 4) 'anl 'anr 'anl) ,(nat-h 4))) (iand ,weight ,(topped 4)))
											(iand
												(iand
													(iand ,(pth (digit-p 4) 'anl 'anr 'anr)
														(Lsyl lz_timesCancel (iand (iand (iand ,(nat-h 4) ,(nat-s 4)) ,(nat-z 4)) (Lsyl lesPart (iand
															(iand (iand ,(nat-u 4) ,(mul (nat-h 4) (nat-z 4))) (iand ,(nat-l 4) ,base))
															(iand (iand ,(turned 4) ,(snd (digit-u 4))) ,(tr `(Dmulcom ,(nat-s 4) ,(nat-z 4)) (split 4 'anr 'anr))))))))
													(mpbid (noteqd (Lsyl lguLeC (iand ,refl (Lsyl Tmuleq2 ,(is-k 4))))) ,(fst (moved 4))))
												(iand
													,(tr (snd (at 4 1))
														`(Lsyl Taddeq1 ,(tr (snd (at 4 2)) `(Lsyl Taddeq2 (Lsyl Tmuleq2 ,(is-k 4)))))
														`(Lsyl Taddeq2 (Lsyl Tmuleq2 ,(tr `(Lsyl lzWeightC ,(suc 4)) `(Lsyl lzWeightNext ,(nat-k 4)) `(Lsyl Tmuleq1 ,(is-k 4))))))
													,(g 4 'anr 'anr))))))))))))))
		(theorem F pub lz_estimate ((D J Q V B A S Z T class))
			(str #"((lz_topped B (lz_weight J) A S Z T /\ (pNat J /\ pNat Q)) /\ (lz_digits D (ms (pAdd (ms J) Q)) V /\ paLT V (pMul (pMul B (lz_weight Q)) lz_base))) -> "
				"lz_estimated D J Q V B A S Z T")
			(named '(!! lz_estimateRaw q1 q2 q3 q4 q5 q6 q7)))

		# -- Its words

		(define windowed "lz_windowed X D C H G V B P A (pow2 K) (pow2 J) T")
		(define high "(pMul C (pow2 (pAdd K u20)))")
		(define middle "(pMul D (pow2 K))")
		(define low (str "(pAdd H " middle ")"))
		(define whole (str "(pAdd " low " " high ")"))
		(theorem F lesPow ((K class)) "pNat K -> pow2 (pAdd K u20) = pMul lz_base (pow2 K)" (tr `(Lsyl lbdPowSum (iand Lid ,(nat 32))) '(Lsyl Tmuleq1 (La1i lzPow32))))
		(theorem F lesIs ((C D H K class)) (str #"((pNat C /\ pNat D) /\ pNat H) /\ pNat K -> pAdd (pMul (pAdd (pMul C lz_base) D) (pow2 K)) H = " whole)
			(let ((atoms `((c . ,(pth 'anl 'anl 'anl)) (d . ,(pth 'anl 'anl 'anr)) (h . ,(snd 'anl)) (s . ,power) (o . ,base))))
				(tr (same-poly atoms '(+ (* (+ (* c o) d) s) h) '(+ (+ h (* d s)) (* c (* o s)))) (sym '(Lsyl Taddeq2 (Lsyl Tmuleq2 (Lsyl lesPow anr)))))))
		(theorem F lesSum ((A B class)) #"(pNat A /\ pNat B) /\ paLT (pAdd A B) word_mod64 -> paLT A word_mod64 /\ paLT B word_mod64" (proof (by lia :cert (((0 1)) ((0 1))))))
		(define given (str windowed #" /\ pNat K"))
		(define (facts . path) (apply pth (cons '(Lsyl lesWindowedE anl) path)))
		(define nat-c (facts 'anl 'anl 'anr 'anl))
		(define nat-d (facts 'anl 'anl 'anl 'anr))
		(define nat-h (facts 'anl 'anl 'anr 'anr))
		(define nat-middle (mul nat-d power))
		(define nat-low (add nat-h nat-middle))
		(theorem F lesWords ((X D C H G V B P A K J T class))
			(str given " -> ((paLT " high #" word_mod64 /\ paLT " middle #" word_mod64) /\ (paLT " low #" word_mod64 /\ paLT " whole #" word_mod64)) /\ "
				"pAdd (pMul (pAdd (pMul C lz_base) D) (pow2 K)) H = " whole)
			(let ((is `(Lsyl lesIs (iand (iand (iand ,nat-c ,nat-d) ,nat-h) anr))))
				(note is
					(note `(mpbid (Lsyl word_ltCongL anr) (Lsyl lz_windowWord (Lsyl anl anl)))
						(note `(Lsyl lesSum (iand (iand (Lsyl ,nat-low ,(up 2)) (Lsyl ,(mul nat-c power) ,(up 2))) anr))
							`(iand (iand
									(iand ,(snd 'anr) (Lsyl anr (Lsyl lesSum (iand (iand (Lsyl ,nat-h ,(up 3)) (Lsyl ,nat-middle ,(up 3))) ,(fst 'anr)))))
									(iand ,(fst 'anr) ,(at 3 2)))
								,(at 3 1)))))))
		(theorem F pub lz_estimateWords ((X D C H G V B P A K J T class))
			(str given " -> ((paLT " high #" word_mod64 /\ paLT " middle #" word_mod64) /\ (paLT " low #" word_mod64 /\ paLT " whole #" word_mod64)) /\ "
				"lz_window C D (pow2 K) H = " whole)
			(named 'lesWords))

		(theorem F lesWide1 ((K J class)) #"(pNat K /\ pNat J) /\ pAdd K J = u20 -> pAdd K (pAdd J u20) = u40" (proof (by lia :cert ((0 1)))))
		(theorem F lesWide2 ((K J class)) #"(pNat K /\ pNat J) /\ pAdd K J = u20 -> pAdd (pAdd K u20) J = u40" (proof (by lia :cert ((0 1)))))
		(theorem F lesHasI ((W X class)) #"pNat X /\ paLT X (pow2 W) -> lz_hasBits W X" 'Lid)
		(theorem F lesDigitBits ((D class)) #"pNat D /\ paLT D lz_base -> lz_hasBits u20 D" `(Lsyl lesHasI (iand anl (mpbird (Lsyl ordLtCongR (La1i lzPow32)) anr))))
		(theorem F pub lz_estimateOrs ((X D C H G V B P A K J T class))
			(str windowed #" /\ ((pNat K /\ pNat J) /\ pAdd K J = u20) -> abp_isOr u40 " middle " H " low #" /\ abp_isOr u40 " high " " low " " whole)
			(let*
				((nat-k (pth 'anr 'anl 'anl)) (nat-j (pth 'anr 'anl 'anr)) (bits-h `(Lsyl lesHasI (iand ,nat-h ,(facts 'anr 'anl 'anl 'anr)))))
				(named `(iand
					(Lsyl lz_orSum (iand (iand (iand ,nat-k ,(add nat-j (nat 32))) (iand (Lsyl lesWide1 anr) (iand ,bits-h ,nat-d))) (iand ,refl ,refl)))
					(Lsyl lz_orSum (iand
						(iand (iand ,(add nat-k (nat 32)) ,nat-j) (iand (Lsyl lesWide2 anr) (iand
							(Lsyl lbdFits (iand (iand ,nat-k ,(nat 32)) (iand ,bits-h (Lsyl lesDigitBits (iand ,nat-d ,(facts 'anr 'anl 'anl 'anl))))))
							,nat-c)))
						(iand ,refl ,refl)))))))

		# -- Its quotient

		(theorem F lesCutE ((X M Q R class)) #"lz_cut X M Q R -> X = pAdd (pMul M Q) R /\ paLT R M" 'Lid)
		(theorem F lesNone ((X M Q R class)) #"(pNat M /\ pNat R) /\ (Q = mz /\ lz_cut X M Q R) -> paLT X M"
			`(mpbird (Lsyl word_ltCongL ,(tr '(Lsyl anl (Lsyl lesCutE (Lsyl anr anr))) `(Lsyl Taddeq1 ,(tr `(Lsyl Tmuleq2 ,(fst 'anr)) `(Dmul02 ,(fst 'anl)))) `(Dadd01 ,(snd 'anl))))
				(Lsyl anr (Lsyl lesCutE (Lsyl anr anr)))))
		(theorem F pub lz_estimateCase ((X D C H G V B P A S Z T E R class))
			(str #"(lz_windowed X D C H G V B P A S Z T /\ (pNat E /\ pNat R)) /\ lz_cut (lz_window C D S H) T E R -> (E = mz -> C = mz) /\ ~ paLT V (pMul (pMul B E) G)")
			(let*
				((in '(Lsyl anl anl)) (nat-t `(Lsyl anr (Lsyl anr (Lsyl anl (Lsyl anl (Lsyl lesToppedE (Lsyl anr (Lsyl anr (Lsyl anl (Lsyl lesWindowedE ,in))))))))))
					(nat-e (pth 'anl 'anr 'anl)) (nat-r (pth 'anl 'anr 'anr)))
				(named `(iand
					(exp (Lsyl lz_windowLess (iand (Lsyl ,in anl) (Lsyl lesNone (iand (iand (Lsyl ,nat-t anl) (Lsyl ,nat-r anl)) (iand anr (Lsyl anr anl)))))))
					(Lsyl lz_windowQuotient (iand (iand ,in ,nat-e) (Lsyl lguGe (iand (iand ,(mul nat-e nat-t) ,nat-r)
						,(tr '(Lsyl anl (Lsyl lesCutE anr)) `(Lsyl Taddeq1 (Dmulcom ,nat-t ,nat-e)))))))))))

		# -- What a digit takes off the rest V, where D has been found and F more are taken

		(theorem F lesKeep ((V X Y class)) #"((pNat V /\ pNat X) /\ pNat Y) /\ ~ paLT V X -> ~ paLT (pAdd V Y) (pAdd X Y)" (proof (by lia :cert ((0 1)))))
		(theorem F lesUnder ((V Y M R class)) #"((pNat V /\ pNat Y) /\ pNat M) /\ (pAdd V Y = R /\ paLT R M) -> paLT V M" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lesFirst ((D E M class)) #"((pNat D /\ pNat E) /\ pNat M) /\ paLT (pAdd D E) M -> paLT E M" (proof (by lia :cert ((0 1)))))
		(theorem F lesDrops ((U T V K class)) #"((pNat U /\ pNat T) /\ pNat K) /\ ((pAdd U T = V /\ paLT V (ms K)) /\ paLT mz T) -> paLT U K" (proof (by lia :cert ((0 1) (1 1) (2 1)))))
		(define taken-text
			(str #"(((pNat V /\ pNat B) /\ (pNat D /\ pNat E)) /\ pNat G) /\ ((pAdd V (pMul (pMul B D) G) = R /\ paLT R (pMul (pMul B G) lz_base)) /\ ~ paLT V (pMul (pMul B E) G))"))
		(theorem F lesFound ((V B D E G R class)) (str taken-text " -> paLT (pAdd D E) lz_base")
			(let*
				((atoms `((v . ,(pth 'anl 'anl 'anl 'anl)) (b . ,(pth 'anl 'anl 'anl 'anr)) (d . ,(pth 'anl 'anl 'anr 'anl)) (e . ,(pth 'anl 'anl 'anr 'anr)) (g . ,(snd 'anl)))) (n (λ (e) (poly-nat atoms e)))
					(is-r (pth 'anr 'anl 'anl)) (nat-r `(mpbid (Lsyl bNatCong ,is-r) ,(n '(+ v (* (* b d) g))))))
				`(Lsyl lz_guessLow (iand (iand (iand ,nat-r ,(n 'b)) (iand ,(n '(+ d e)) ,(n 'g))) (iand
					(mpbid (noteqd (Lsyl lguLeC (iand ,is-r ,(same-poly atoms '(+ (* (* b e) g) (* (* b d) g)) '(* (* b (+ d e)) g)))))
						(Lsyl lesKeep (iand (iand (iand ,(n 'v) ,(n '(* (* b e) g))) ,(n '(* (* b d) g))) ,(snd 'anr))))
					,(pth 'anr 'anl 'anr))))))
		(theorem F lesNow ((V B D G R class)) #"(((pNat V /\ pNat B) /\ pNat D) /\ pNat G) /\ (pAdd V (pMul (pMul B D) G) = R /\ paLT R (pMul (pMul B G) lz_base)) -> paLT D lz_base"
			(let* ((v (pth 'anl 'anl 'anl 'anl)) (b (pth 'anl 'anl 'anl 'anr)) (d (pth 'anl 'anl 'anr)) (g (snd 'anl)) (off (mul (mul b d) g)))
				`(Lsyl lz_guessLow (iand (iand (iand (mpbid (Lsyl bNatCong ,(fst 'anr)) ,(add v off)) ,b) (iand ,d ,g)) (iand
					(Lsyl lguGe (iand (iand ,off ,v) ,(tr (sym (fst 'anr)) `(Daddcom ,v ,off)))) ,(snd 'anr))))))
		(theorem F lesNext ((U B D E G V R class)) #"(((pNat U /\ pNat B) /\ (pNat D /\ pNat E)) /\ pNat G) /\ (pAdd U (pMul (pMul B E) G) = V /\ pAdd V (pMul (pMul B D) G) = R) -> pAdd U (pMul (pMul B (pAdd D E)) G) = R"
			(let ((atoms `((u . ,(pth 'anl 'anl 'anl 'anl)) (b . ,(pth 'anl 'anl 'anl 'anr)) (d . ,(pth 'anl 'anl 'anr 'anl)) (e . ,(pth 'anl 'anl 'anr 'anr)) (g . ,(snd 'anl)))))
				(tr (same-poly atoms '(+ u (* (* b (+ d e)) g)) '(+ (+ u (* (* b e) g)) (* (* b d) g))) `(Lsyl Taddeq1 ,(fst 'anr)) (snd 'anr))))
		(theorem F lesTimesSome ((A B class)) #"(pNat A /\ pNat B) /\ (paLT mz A /\ paLT mz B) -> paLT mz (pMul A B)"
			`(mpbid (Lsyl word_ltCongL (Dmul01 ,(snd 'anl))) (Lsyl lz_timesLess (iand (iand (iand (iand ,(nat 0) ,(fst 'anl)) ,(snd 'anl)) ,(snd 'anr)) ,(fst 'anr)))))
		# so V has no digits above place J + Q
		(theorem F lesTop ((V B J Q class)) #"((pNat V /\ pNat B) /\ (pNat J /\ pNat Q)) /\ (paLT B (lz_weight J) /\ paLT V (pMul (pMul B (lz_weight Q)) lz_base)) -> paLT V (lz_weight (ms (pAdd J Q)))"
			(let*
				((nat-b (pth 'anl 'anl 'anr)) (nat-j (pth 'anl 'anr 'anl)) (nat-q (pth 'anl 'anr 'anr)) (bq (mul nat-b weight)) (jq (mul weight weight)))
				`(Lsyl lguThenLt2 (iand (iand (iand ,(pth 'anl 'anl 'anl) ,(mul bq base)) ,weight) (iand ,(snd 'anr)
					(mpbird (noteqd (Lsyl lguLeC (iand ,(tr `(Lsyl lzWeightNext ,(add nat-j nat-q)) `(Lsyl Tmuleq1 (Lsyl lzWeightAdd (iand ,nat-j ,nat-q)))) ,refl)))
						(Lsyl lz_timesKeep (iand (iand (iand ,jq ,bq) ,base)
							(Lsyl lz_timesKeep (iand (iand (iand ,weight ,nat-b) ,weight) (Lsyl lguLtNot (iand (iand ,nat-b ,weight) ,(fst 'anr)))))))))))))))
