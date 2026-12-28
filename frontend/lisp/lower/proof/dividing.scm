# The division from 2 new objects on: what is above the first digits of the divisor, and the jump to `place`
(define-library (frontend lisp lower proof dividing)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp lower proof makes) body-of)
		(only (frontend lisp lower proof lets) seen const equal64 sum difference shl shl-by shr-by or64 after lit split-at)
		(only (frontend lisp lower proof digitops) read-digit)
		(only (frontend lisp lower proof digitloop) object number part goes env-of any word far-place plain)
		(only (frontend lisp lower proof rounds) nat mul add tr sym part-of count value word-at word-low env-by jump)
		(only (frontend lisp lower proof polys) same-poly)
		(only (frontend lisp lower proof offloop) closed)
		(only (frontend lisp lower proof roundloop) steps)
		(only (frontend lisp lower proof placeloop) ends start-state start-facts)
		(prefix (only (frontend lisp lower proof placeloop) F) frontend/lisp/lower/proof/placeloop:))
	(export F divide-hyps divide-given)
	(begin
		(define F (unit "frontend/lisp/lower/proof/dividing"))
		(import-unit F frontend/lisp/lower/proof/placeloop:F)
		(define V 'xSetS)
		(define base '(La1i lzBaseNat))
		(define weight '(La1i lzWeightNat))
		(define power '(La1i word_powNat))

		# -- The word above the first digits

		(theorem F ldvPowC ((M N class)) "M = N -> pow2 M = pow2 N" (proof (by congr)))
		(theorem F ldvSplitI ((S Z class)) #"(pNat S /\ pNat Z) /\ (paLT mz S /\ pMul Z S = lz_base) -> lz_split S Z" 'Lid)
		(theorem F ldvSplit ((K R class)) #"(pNat K /\ pNat R) /\ pAdd K R = u20 -> lz_split (pow2 K) (pow2 R)"
			(note (tr (sym '(Lsyl lbdPowSum anl)) '(Lsyl ldvPowC anr) '(La1i lzPow32))
				`(Lsyl ldvSplitI (iand (iand ,power ,power) (iand (Lsyl lesSome2 (iand (iand ,power ,power) ,(tr `(Dmulcom ,power ,power) 'anr))) anr)))))
		(theorem F ldvBelow ((Y M W class)) #"((pNat Y /\ pNat M) /\ pNat W) /\ paLT Y W -> paLT (pAdd Y M) (pAdd M W)" (proof (by lia :cert ((0 1)))))
		(theorem F ldvSome ((X class)) "pNat X -> paLT mz (ms X)" (proof (by lia)))
		(theorem F ldvToppedI ((B P A S Z T class))
			(str #"(((pNat A /\ pNat B) /\ (pNat P /\ pNat T)) /\ lz_split S Z) /\ ((paLT (pMul A S) lz_base /\ paLT B (pMul (ms A) P)) /\ "
				#"(~ paLT lz_base T /\ ~ paLT (pMul T P) (pMul B S))) -> lz_topped B P A S Z T") 'Lid)
		(theorem F ldvToppedC ((B P A S Z T N class)) "T = N -> (lz_topped B P A S Z T <-> lz_topped B P A S Z N)" (proof (by congr)))
		(define turned (λ (z h cut) (tr (fst `(Lsyl lesCutE ,cut)) `(Lsyl Taddeq1 (Dmulcom ,z ,h)))))
		(theorem F ldvPart ((S Z U H L class)) #"(lz_split S Z /\ (pNat U /\ paLT U lz_base)) /\ ((pNat H /\ pNat L) /\ lz_cut U Z H L) -> paLT H S"
			(let*
				((split (λ path (apply pth (cons '(Lsyl lesSplitE (Lsyl anl anl)) path)))) (s (split 'anl 'anl)) (z (split 'anl 'anr)) (h (pth 'anr 'anl 'anl)) (l (pth 'anr 'anl 'anr)) (cut (snd 'anr)))
				`(Lsyl lz_timesCancel (iand (iand (iand ,h ,s) ,z) (Lsyl lesPart (iand
					(iand (iand ,(pth 'anl 'anr 'anl) ,(mul h z)) (iand ,l ,base))
					(iand (iand ,(turned z h cut) ,(pth 'anl 'anr 'anr)) ,(tr `(Dmulcom ,s ,z) (split 'anr 'anr)))))))))
		(define topped-given
			(str #"(((lz_digits D J Y /\ lz_under D J U) /\ (pNat A /\ B = pAdd Y (pMul A (lz_weight J)))) /\ (((pNat K /\ pNat R) /\ pAdd K R = u20) /\ paLT (pMul A (pow2 K)) lz_base)) /\ "
				#"((pNat H /\ pNat L) /\ lz_cut U (pow2 R) H L)"))
		(theorem F ldvTopped ((D J B A K R Y U H L class)) (str topped-given " -> lz_topped B (lz_weight J) A (pow2 K) (pow2 R) (ms (pAdd H (pMul A (pow2 K))))")
			(let*
				((g (λ (d . path) (apply pth (cons (up d) path)))) (split 'anr) (digits (λ (d) (g d 'anl 'anl 'anl 'anl))) (under (λ (d) (g d 'anl 'anl 'anl 'anr))) (nat-y (value digits))
					(nat-a (λ (d) (g d 'anl 'anl 'anr 'anl))) (is-b (λ (d) (g d 'anl 'anl 'anr 'anr))) (low-a (λ (d) (g d 'anl 'anr 'anr)))
					(nat-h (λ (d) (g d 'anr 'anl 'anl))) (nat-l (λ (d) (g d 'anr 'anl 'anr))) (cut (λ (d) (g d 'anr 'anr))) (nat-as (λ (d) (mul (nat-a d) power)))
					(turn (λ (d) `(Lsyl Tsuceq (Daddcom ,(nat-h d) ,(nat-as d)))))
					(low-h `(Lsyl ldvPart (iand (iand ,(at 2 1) (Lsyl lz_underDigit ,(under 2))) ,(g 2 'anr)))))
				(note `(Lsyl ldvSplit ,(pth 'anl 'anr 'anl))
					(note `(Lsyl lz_shiftedUnder (iand ,(at 1 1) (iand (iand ,(digits 1) ,(under 1))
							(iand (iand ,(nat-h 1) ,(nat-l 1)) (iand ,(turned power (nat-h 1) (cut 1)) ,(snd `(Lsyl lesCutE ,(cut 1))))))))
						`(Lsyl ldvToppedI (iand
							(iand (iand (iand ,(nat-a 2) (mpbird (Lsyl bNatCong ,(is-b 2)) ,(add (nat-y 2) (mul (nat-a 2) weight)))) (iand ,weight (Lsyl pSuccNat ,(add (nat-h 2) (nat-as 2))))) ,(at 2 1))
							(iand
								(iand ,(low-a 2)
									(mpbird (Lsyl lguLeC (iand ,(is-b 2) ,(same-poly `((a . ,(nat-a 2)) (w . ,weight)) '(* (s a) w) '(+ (* a w) w))))
										(Lsyl ldvBelow (iand (iand (iand ,(nat-y 2) ,(mul (nat-a 2) weight)) ,weight) (Lsyl anr (Lsyl anr (Lsyl lz_digitsNat ,(digits 2))))))))
								(iand
									(mpbird (noteqd (Lsyl ordLtCongR ,(turn 2))) (Lsyl lz_divisorFits (iand (iand ,(at 2 1) (iand ,(nat-a 2) ,(nat-h 2))) (iand ,(low-a 2) ,low-h))))
									(mpbird (noteqd (Lsyl lguLeC (iand (Lsyl Tmuleq1 ,(turn 2)) (Lsyl Tmuleq1 ,(is-b 2)))))
										(Lsyl lz_divisorOver (iand (iand (iand ,(nat-a 2) ,(nat-y 2)) (iand (iand ,(nat-h 2) ,weight) ,power)) ,(snd (at 2 2)))))))))))))
		(theorem F ldvUnderNot ((D J U class) (bound k set)) #"E. k (J = ms k /\ lz_digitAt D k U) -> ~ J = mz"
			'(!! eex k (mtd (La1i smMsNe) (exp (mEqTrd (opsSym anr) (Lsyl anl anl))))))
		(theorem F ldvUnderZero ((D J U class) (bound k set)) #"lz_under D J U /\ J = mz -> U = mz"
			(split '(Lsyl (!! lhdUnderE k) anl) '(Lsyl anr anr) '(sylc absurd (Lsyl (!! ldvUnderNot k) anr) (Lsyl anr anl))))
		(theorem F ldvUnderSome ((D J U class) (bound k set)) #"lz_under D J U /\ ~ J = mz -> E. k (J = ms k /\ lz_digitAt D k U)"
			(split '(Lsyl (!! lhdUnderE k) anl) '(sylc absurd (Lsyl anr anl) (Lsyl anl anr)) 'anr))
		(theorem F ldvCutZero ((U Z H L class)) #"((pNat Z /\ paLT mz Z) /\ (pNat H /\ pNat L)) /\ (lz_cut U Z H L /\ U = mz) -> H = mz"
			(let ((z (pth 'anl 'anl 'anl 'anl)) (h (pth 'anl 'anl 'anr 'anl)))
				`(casesd (exp anr) (exp (sylc absurd (La1i (ax_mp pZeroNat ordIrrefl)) (mpbid (Lsyl ordLtCongR ,(tr (sym (fst `(Lsyl lesCutE ,(pth 'anl 'anr 'anl)))) (pth 'anl 'anr 'anr)))
					(Lsyl lguSome (iand (iand ,(mul z h) ,(pth 'anl 'anl 'anr 'anr)) (Lsyl lesTimesSome (iand (iand ,z ,h) (iand ,(pth 'anl 'anl 'anl 'anr) (sylc ordNonzero ,h anr))))))))))))
		(theorem F ldvLows1 ((E class)) #"pNat E /\ ~ paLT u100000000 (ms E) -> paLT E word_mod64 /\ paLT (ms E) word_mod64" (proof (by lia :cert (((0 1)) ((0 1))))))
		(theorem F ldvLows ((E class)) #"pNat E /\ ~ paLT lz_base (ms E) -> paLT E word_mod64 /\ paLT (ms E) word_mod64" (named 'ldvLows1))
		(theorem F ldvSizes ((P J N class)) #"((pNat P /\ pNat J) /\ pNat N) /\ (pAdd P (ms J) = N /\ paLT N u100000000) -> paLT J u100000000 /\ paLT (ms J) u100000000"
			(proof (by lia :cert (((0 1) (1 1)) ((0 1) (1 1))))))
		(theorem F ldvEight1 ((J class)) "J = mz -> u8 = pMul u8 (ms J)" (proof (by lia :cert ((0 -8)))))
		(theorem F ldvEight ((J class)) "J = mz -> u8 = lz_digitPlace J" 'ldvEight1)
		(theorem F ldvPlaceOf ((G A X Q class)) "X = Q -> (skv_is G A (pr (yb_bv u40) X) <-> skv_is G A (pr (yb_bv u40) Q))" (proof (by congr)))
		# the environment ENV where the word at K is the place that IS says
		(define (placed env k is)
			(cons (list k (λ (d) `(mpbid (Lsyl ldvPlaceOf ,(is d)) ,((seen env k) d))) #f) env))

		# -- The last block, where the word is less by 1

		(define (env104 w) (env-of (word w) (any "O") (word "A") (any "X") (any "B") (word "(ms JP)") (word "VG") (word "VS") (word "VE") (word "VP") (any "F") (any "Z")))
		(define names '(U I T P Y C L H M S O A X B JP VG VS VE VP F Z VR AA N NB))
		(define divide-hyps
			'((hO #"xSet O") (hI #"xSet A") (hX #"xSet X") (hB #"xSet B") (hG #"xSet VG") (hR #"xSet VS") (hM #"xSet VE") (hP #"xSet VP") (hF #"xSet F") (hZ #"xSet Z")))
		(define hyps (map car divide-hyps))
		(define sets '(q t d f v))
		(define (vals104 w nat-j)
			(λ (d) (list (w d) (object 'hO) (number 'hI) (object 'hX) (object 'hB) (word-at nat-j d) (number 'hG) (number 'hR) (number 'hM) (number 'hP) (object 'hF) (object 'hZ))))
		(define topped "lz_topped NB (lz_weight JP) AA (pow2 VS) (pow2 VR) VT")
		(theorem F ldvEnvC ((U I T P Y C L H M S O A X B JP VG VS VE VP F Z W E class)) (str "W = E -> (" (goes "H" (env104 "W") 104) " <-> " (goes "H" (env104 "E") 104) ")") (proof (by congr)))
		(define F (add-theorem F 'ldvLast `((,@names VT W class) (,@sets set) (bound g set) ,@divide-hyps (hT #"xSet VT") (hW #"xSet W"))
			(str "(" start-facts #") /\ (pNat W /\ VT = ms W) -> " (goes "t" (env104 "W") 104))
			(let*
				((given (part 'anl 'anl)) (nat-w (part 'anr 'anl)) (is-t (part 'anr 'anr)) (nat-j (λ (d) `(Lsyl pSuccNat ,((part-of given 'anr 'anl 'anr 'anl) d)))) (nat-t (λ (d) `(mpbird (Lsyl bNatCong ,(is-t d)) (Lsyl pSuccNat ,(nat-w d)))))
					(low-t (λ (d) `(mpbird (Lsyl word_ltCongL ,(is-t d)) (Lsyl anr (Lsyl ldvLows (iand ,(nat-w d) (mpbid (noteqd (Lsyl ordLtCongR ,(is-t d))) ,(pth `(Lsyl lesToppedE ,((part-of given 'anr 'anr 'anl 'anl) d)) 'anr 'anr 'anl)))))))))
				`(!! iald g (skr_sets ,((const 64 1) (body-of 104) 1 (env-by 12 (vals104 (λ (_) (number 'hW)) nat-j)) (λ (env)
					((sum 64 nat-w (lit 1) nat-t low-t (λ (d) `(mpbird (Lsyl skxRemC ,(tr `(Lsyl lzPlaceNumber ,(nat-w d)) (sym (is-t d)))) ,((plain nat-t low-t) d)))) (after 1 (body-of 104)) 1 env (λ (env)
						(jump 105 '(10 2 3 4 5 6 7 8 9 10 11 12 14) 1 env (λ (d) (cons (number 'hP) (append (cdr ((vals104 (λ (_) #false) nat-j) d)) (list (number 'hT))))) (part-of given 'anl 'anl 'anl)
							`(Lsyl (lplBegin ,@hyps hT) ,(fst (up 1)))))))))))))

		# -- `divided-by`

		(define divide-given
			(str #"((((lz_hasRuntime P /\ lz_hasOctets H B q) /\ ((lz_digits q (ms JP) NB /\ paLT mz NB) /\ ((pAdd VP (ms JP) = N /\ (pNat N /\ paLT N u100000000)) /\ (pNat VP /\ paLT VP u100000000)))) /\ "
				#"(((pNat VE /\ pAdd VE u1 = N) /\ (pNat JP /\ (((pNat VS /\ pNat VR) /\ pAdd VS VR = u20) /\ paLT mz VR))) /\ "
				#"((lz_digitAt q JP AA /\ paLT (pMul AA (pow2 VS)) lz_base) /\ (pNat A /\ " (ends "v" "mz") #")))) /\ " start-state ")"))
		(define env103 (env-of (any "O") (word "A") (any "X") (any "B") (word "(ms JP)") (word "VG") (word "VS") (word "VE") (word "VP") (any "F") (any "Z")))
		(define bounds '(g j w o y c u h l e n k))
		(define F (add-theorem F 'ldvBegin1 `((,@names class) (,@sets set) (bound ,@bounds set) ,@divide-hyps) (str divide-given " -> " (goes "t" env103 103))
			(let*
				((g (part 'anl)) (state (part 'anr)) (rt (part-of g 'anl 'anl 'anl)) (digits-b (part-of g 'anl 'anr 'anl 'anl)) (nat-jp (part-of g 'anr 'anl 'anr 'anl)) (nat-j (λ (d) `(Lsyl pSuccNat ,(nat-jp d))))
					(sizes (λ (d) `(Lsyl ldvSizes (iand (iand (iand ,(pth (g d) 'anl 'anr 'anr 'anr 'anl) ,(nat-jp d)) ,(pth (g d) 'anl 'anr 'anr 'anl 'anr 'anl))
						(iand ,(pth (g d) 'anl 'anr 'anr 'anl 'anl) ,(pth (g d) 'anl 'anr 'anr 'anl 'anr 'anr))))))
					(low-jp (part-of sizes 'anl)) (low-j (part-of sizes 'anr)) (word-jp (word-low nat-jp low-jp)) (word-j (word-low nat-j low-j))
					(shifts (part-of g 'anr 'anl 'anr 'anr)) (nat-s (part-of shifts 'anl 'anl 'anl)) (nat-r (part-of shifts 'anl 'anl 'anr))
					(counts (λ path (λ (d) (apply pth (cons `(Lsyl lrlCounts (iand ,(pth (shifts d) 'anl 'anl) (iand ,(pth (shifts d) 'anl 'anr) ,(snd (shifts d))))) path)))))
					(digit-a (part-of g 'anr 'anr 'anl 'anl)) (low-as (part-of g 'anr 'anr 'anl 'anr)) (nat-a (part-of digit-a 'anl 'anr 'anl)) (nat-as (λ (d) (mul (nat-a d) power)))
					(word-as (λ (d) `(Lsyl lzDigitWide (iand ,(nat-as d) ,(low-as d)))))
					(stored (λ (i) (λ (d) `(Lsyl lz_countingStore ,(snd (at d i)))))) (once (part-of (stored 4) 'anl 'anl))
					(has (λ (d) `(Lsyl lz_hasOctetsKeep (iand (Lsyl lz_hasOctetsKeep (iand ,(pth (g d) 'anl 'anl 'anr) ,(snd ((stored 3) d)))) ,(snd ((stored 4) d))))))
					(under (λ (d) (at d 6))) (digit-u (λ (d) `(Lsyl lz_underDigit ,(under d)))) (fin-h (λ (d) (pth (at d 7) 'anl 'anl))) (nat-h (λ (d) `(Lsyl indNatCv ,(fin-h d)))) (fin-l (λ (d) (pth (at d 7) 'anl 'anr))) (nat-l (λ (d) `(Lsyl indNatCv ,(fin-l d)))) (cut (λ (d) (snd (at d 7))))
					(split (λ (d) `(Lsyl ldvSplit ,(fst (shifts d))))) (some-r (λ (d) `(Lsyl lesSome2 (iand (iand ,power ,power) ,(pth `(Lsyl lesSplitE ,(split d)) 'anr 'anr)))))
					(low-h (λ (d) `(Lsyl ldvPart (iand (iand ,(split d) ,(digit-u d)) (iand (iand ,(nat-h d) ,(nat-l d)) ,(cut d))))))
					(nat-e1 (λ (d) (add (nat-h d) (nat-as d)))) (is-e (λ (d) (snd (at d 8)))) (nat-e (λ (d) `(Lsyl indNatCv ,(fst (at d 8))))) (is-n (λ (d) (snd (at d 9)))) (topped-at (λ (d) (at d 10)))
					(lows (λ (d) `(Lsyl ldvLows (iand ,(nat-e1 d) ,(pth `(Lsyl lesToppedE ,(topped-at d)) 'anr 'anr 'anl))))) (low-e (part-of lows 'anl)) (word-h (λ (d) `(Lsyl anl (Lsyl lesSum (iand (iand ,(nat-h d) ,(nat-as d)) ,(low-e d))))))
					(read-a (read-digit once has digit-a))
					(moved (shl-by nat-a nat-s nat-as word-as (λ (d) `(Lsyl lbsShlBy (iand (iand ,(nat-s d) ,((counts 'anr 'anl) d)) ,((plain nat-as word-as) d))))))
					# the jump to the last block with the word that NAT-W says, which IS says to be the whole one
					(end (λ (from nat-w is) (λ (k d env)
						(jump 104 (cons from (iota 1 1 12)) d env (vals104 (λ (d) (word-at nat-w d)) nat-j) rt
							`(mpbird (Lsyl ldvEnvC ,(tr (is d) (sym (is-e d)))) (Lsyl (!! ldvLast ,@(closed '(g)) ,@hyps ,V ,V) (iand
								(iand
									(iand ,(fst (g d)) (iand ,(pth (g d) 'anr 'anl) (iand
										(iand (mpbid (Lsyl ldvToppedC ,(tr `(Lsyl Tsuceq ,(sym (is-e d))) (sym (is-n d)))) ,(topped-at d)) (mpbird (Lsyl ordLtCongR ,(is-n d)) (Lsyl ldvSome ,(nat-e d))))
										,(pth (g d) 'anr 'anr 'anr))))
									,(state d))
								(iand ,(nat-e d) ,(is-n d)))))))))
					(none (λ (d) `(Lsyl ldvCutZero (iand (iand (iand ,power ,(some-r d)) (iand ,(nat-h d) ,(nat-l d))) (iand ,(cut d) (Lsyl (!! ldvUnderZero k) (iand ,(under d) ,(at d 11))))))))
					(nat-8 (λ (d) (mul (nat 8) (nat-jp d))))
					(k (body-of 103)))
				`(!! iald g (skr_sets ,(uses '(j) `(Lsyl (!! lrlBothE j) ,(pth (state 1) 'anl 'anl 'anl))
					(uses '(w) `(Lsyl (!! ldlMadeE w) ,(fst (at 2 2)))
						(uses '(o) `(Lsyl (!! ldlMadeE o) ,(snd (at 3 2)))
							(uses '(y c) `(Lsyl (!! lz_digitsLast y c) (iand ,(nat-jp 4) ,(digits-b 4)))
								(uses '(u) `(Lsyl (!! lz_underSome u) (iand ,(pth (at 5 5) 'anl 'anl) (iand ,(nat-jp 5) (Lsyl ordIrrefl ,(nat-jp 5)))))
									(uses '(l h) `(Lsyl (!! lz_cutSome h l) (iand ,(fst (digit-u 6)) (iand ,power ,(some-r 6))))
										`(!! opsUseNat e ,(nat-e1 7) (!! opsUseNat n (Lsyl pSuccNat ,(nat-e 8))
											,(note `(Lsyl ldvTopped (iand
													(iand
														(iand (iand ,(pth (at 9 5) 'anl 'anl) ,(under 9))
															(iand ,(nat-a 9) ,(tr (snd (at 9 5)) `(Lsyl Taddeq2 (Lsyl Tmuleq1 (Lsyl lz_digitOnce (iand ,(pth (at 9 5) 'anl 'anr) ,(digit-a 9))))))))
														(iand ,(fst (shifts 9)) ,(low-as 9)))
													(iand (iand ,(nat-h 9) ,(nat-l 9)) ,(cut 9))))
												(steps
													(list (cons 1 (const 64 1))
														(cons 1 (difference nat-j (lit 1) nat-jp word-jp (λ (d) `(mpbird (Lsyl skxRemC (Lsyl lzPlaceNumber ,(nat-jp d))) ,((plain nat-j word-j) d)))))
														(cons 1 (const 64 0)))
													k 10 (env-by 11 (λ (d) (cdr ((vals104 (λ (_) #false) nat-j) d))))
													(λ (k d env) (split-at equal64 k d env nat-jp (lit 0)
														(λ (k d env)
															(steps
																(list (cons 1 (const 64 8)) (cons 1 (λ (k d env go) (read-a k d (placed env 16 (λ (d) `(Lsyl ldvEight ,(at d 11)))) go))) (cons 1 moved))
																k d env (end 18 nat-as (λ (d) (sym (tr `(Lsyl Taddeq1 ,(none d)) `(Dadd01 ,(nat-as d))))))))
														(λ (k d env)
															(uses '(k) `(Lsyl (!! ldvUnderSome k) (iand ,(under d) ,(at d d)))
																(steps
																	(list (cons 2 (far-place nat-jp low-jp)) (cons 1 read-a) (cons 1 moved)
																		(cons 1 (shl nat-jp nat-8 (λ (d) `(Lsyl lrlEight (iand ,(nat-jp d) ,(low-jp d)))) (λ (d) `(Dmulcom ,(nat-jp d) ,(nat 8)))))
																		(cons 1 (λ (k d env go) ((read-digit once has (λ (d) (snd (at d 12)))) k d (placed env 20 (λ (d) `(Lsyl lhdPlace ,(fst (at d 12))))) go)))
																		(cons 1 (const 64 32))
																		(cons 1 (difference (lit 32) nat-s nat-r (counts 'anr 'anr 'anr)
																			(λ (d) `(mpbird (Lsyl skxRemC ,(tr `(Daddcom ,(nat-r d) ,(nat-s d)) (snd (fst (shifts d))))) (Lsyl skxRemSelf (iand ,(nat 32) (La1i ,(bkM-lt 32 (expt 2 64)))))))))
																		(cons 1 (shr-by (λ (d) (fst (digit-u d))) nat-r nat-h word-h (λ (d) `(Lsyl lbsShrBy (iand (iand ,(nat-r d) ,((counts 'anr 'anr 'anl) d))
																			(Lsyl lz_cutDiv (iand (iand ,power (iand ,(nat-h d) ,(fin-l d))) ,(cut d))))))))
																		(cons 1 (or64 nat-as nat-h nat-e1 low-e (λ (d) `(Lsyl lz_orSum (iand
																			(iand (iand ,(nat-s d) ,(add (nat-r d) (nat 32))) (iand (Lsyl lesWide1 ,(fst (shifts d))) (iand (Lsyl lesHasI (iand ,(nat-h d) ,(low-h d))) ,(nat-a d))))
																			(iand ,refl ,refl)))))))
																	k (+ d 1) env (end 25 nat-e1 (λ (_) refl))))))))))))))))))))))
		(define F (add-theorem F 'ldvBegin `((,@names class) (,@sets set) ,@divide-hyps) (str divide-given " -> " (goes "t" env103 103)) (named `(!! ldvBegin1 ,@(closed bounds) ,@hyps))))
))
