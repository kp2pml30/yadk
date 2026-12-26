# A small integer as an object with 1 digit: the lets from its word to the digit and the write, before any block of the runtime
(define-library (frontend lisp lower proof smalldigit)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-add bkM-mul)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) run-do set-of-body)
		(only (frontend lisp lower proof makes) run-make body-of has)
		(only (frontend lisp lower proof digitops) write-digit)
		(only (frontend lisp lower proof digitloop) made-env shifted)
		(only (frontend lisp lower proof lets) const difference and64 xor64 shr after lit known-at seen here-at)
		(prefix (only (frontend lisp lower proof rows) lit) text-)
		(prefix (only (frontend lisp lower proof digittrim) F) frontend/lisp/lower/proof/digittrim:)
		(prefix (only (frontend lisp lower proof digitnew) F) frontend/lisp/lower/proof/digitnew:))
	(export F put-small new-one)
	(begin
		(define F (unit "frontend/lisp/lower/proof/smalldigit"))
		(import-unit F frontend/lisp/lower/proof/digittrim:F)
		(import-unit F frontend/lisp/lower/proof/digitnew:F)
		(define (nat n) `(La1i ,(bkM-nat n)))
		(define M30 (- (expt 2 30) 1))
		(define m30 (text-lit M30))

		# -- The halves of a word

		(theorem F lsdCutC ((X M Q R S class)) "R = S -> (lz_cut X M Q R <-> lz_cut X M Q S)" (proof (by congr)))
		(theorem F lsdDiv ((X M Q R class) (bound r set)) #"((pNat M /\ pNat Q) /\ pNat R) /\ lz_cut X M Q R -> word_div X M Q"
			`(!! opsUseNat r ,(pth 'anl 'anr) (Lsyl lz_cutDiv (iand (iand (Lsyl ,(pth 'anl 'anl 'anl) anl) (iand (Lsyl ,(pth 'anl 'anl 'anr) anl) ,(fst 'anr)))
				(mpbird (Lsyl lsdCutC ,(snd 'anr)) ,(snd 'anl))))))

		# the number N with the sign P, half the word B, and the mask Q
		(define (halves n b p q)
			(str "(((pNat " n #" /\ paLT " n #" u20000000) /\ (pNat " b #" /\ paLT " b #" u40000000)) /\ (((pNat " p #" /\ paLT " p #" u2) /\ (pNat " q #" /\ paLT " q #" u40000000)) /\ ((lz_signs V " n " " p #" /\ word_div W u2 " b
				#") /\ ((" p #" = mz /\ " q #" = mz \/ " p #" = u1 /\ " q " = " m30 #") /\ (word_div W u40000000 " p #" /\ abp_isXor u40 " b " " q " " n ")))))"))
		(define some-halves (str "E. n E. b E. p E. q " (halves "n" "b" "p" "q")))
		(def F local lsdHalves ((V W class) (dummy n b p q set)) wff some-halves)
		(theorem F lsdHalvesE ((V W class) (bound n b p q set)) (str "lsdHalves V W -> " some-halves) 'Lid)
		(theorem F lsdHalvesI ((V W class) (bound n b p q set)) (str some-halves " -> lsdHalves V W") 'Lid)
		(theorem F lsdHalvesC ((V W N B P Q class) (n b p q set)) (str #"(n = N /\ b = B) /\ (p = P /\ q = Q) -> (" (halves "n" "b" "p" "q") " <-> " (halves "N" "B" "P" "Q") ")") (proof (by congr)))
		(theorem F lsdHalvesIn ((V W N B P Q class) (bound n b p q set)) (str (halves "N" "B" "P" "Q") " -> lsdHalves V W")
			`(!! opsUse n (Lsyl abpD_natSet (Lsyl anl (Lsyl anl anl))) (!! opsUse b (Lsyl abpD_natSet ,(pth (up 1) 'anl 'anr 'anl))
				(!! opsUse p (Lsyl abpD_natSet ,(pth (up 2) 'anr 'anl 'anl 'anl)) (!! opsUse q (Lsyl abpD_natSet ,(pth (up 3) 'anr 'anl 'anr 'anl))
					(Lsyl (!! lsdHalvesI n b p q) ,(ex '(n b p q) `(mpbird (Lsyl lsdHalvesC (iand (iand ,(at 4 1) ,(at 4 2)) (iand ,(at 4 3) ,(at 4 4)))) ,(up 4)))))))))

		(define (cut m q r) (str "(W = pAdd (pMul " m " " q ") " r #" /\ paLT " r " " m ")"))
		(define low-n #"pNat N /\ paLT N u20000000")
		(theorem F lsdNat1 ((N W class)) (str "(" low-n #") /\ W = pMul u2 N -> (paLT N u40000000 /\ " (cut "u2" "N" "mz") #") /\ " (cut "u40000000" "mz" "W")) (proof (by lia :cert ((((1 1)) (((0 1)) #false)) (#false ((0 1) (1 2)))))))
		(define neg #"((pNat N /\ pNat T) /\ pNat W) /\ (pAdd (ms N) T = u20000000 /\ pAdd W (pMul u2 (ms N)) = u80000000)")
		(theorem F lsdNeg1 ((N T W class)) (str neg #" -> (paLT (pAdd u20000000 T) u40000000 /\ " (cut "u2" "(pAdd u20000000 T)" "mz") #") /\ (" (cut "u40000000" "u1" "(pMul u2 T)") #" /\ ms (pAdd (pAdd u20000000 T) N) = u40000000)")
			(proof (by lia :cert ((((0 1)) (((0 -2) (1 1)) #false)) ((((0 -2) (1 1)) ((0 2))) ((0 1)))))))
		(theorem F lsdSome ((V W class) (bound n t i r m b p q set)) #"lz_number V W /\ pNat W -> lsdHalves V W"
			(uses '(n) '(Lsyl (!! lzNumberE n) anl)
				(let*
					((low (λ (d) (fst (at d 1)))) (bit (λ (n) `(La1i (iani ,(bkM-nat n) ,(bkM-lt n 2))))) (mask (λ (n) `(La1i (iani ,(bkM-nat n) ,(bkM-lt n (expt 2 30))))))
						(div (λ (m q r cut) `(Lsyl (!! lsdDiv r) (iand (iand (iand ,m ,q) ,r) ,cut)))))
					(split (snd 'anr)
						(note `(Lsyl lsdNat1 (iand ,(low 2) ,(snd 'anr)))
							(let ((n (fst (low 3))) (w `(Lsyl anr ,(up 3))))
								`(Lsyl (!! lsdHalvesIn m b p q) (iand (iand ,(low 3) (iand ,n ,(pth 'anr 'anl 'anl))) (iand (iand ,(bit 0) ,(mask 0)) (iand
									(iand (orld (iand ,refl ,(fst (at 3 2)))) ,(div (nat 2) n (nat 0) (pth 'anr 'anl 'anr)))
									(iand (orld (iand ,refl ,refl)) (iand ,(div (nat (expt 2 30)) (nat 0) w (snd 'anr)) (La1i (ax_mp mEqId (!! lzXorZero i)))))))))))
						(uses '(t) `(Lsyl (!! lzLtE t) ,(snd (low 2)))
							(let ((t `(Lsyl indNatCv ,(fst (at 3 3)))))
								(note `(Lsyl lsdNeg1 (iand (iand (iand ,(fst (low 3)) ,t) (Lsyl anr ,(up 3))) (iand ,(snd (at 3 3)) ,(snd (at 3 2)))))
									(let* ((n (fst (low 4))) (t `(Lsyl indNatCv ,(fst (at 4 3)))) (b `(sylc pAddNat ,(nat (expt 2 29)) ,t)))
										`(Lsyl (!! lsdHalvesIn m b p q) (iand (iand ,(low 4) (iand ,b ,(pth 'anr 'anl 'anl))) (iand (iand ,(bit 1) ,(mask M30)) (iand
											(iand (orrd (iand ,refl ,(fst (at 4 2)))) ,(div (nat 2) b (nat 0) (pth 'anr 'anl 'anr)))
											(iand (orrd (iand ,refl ,refl)) (iand ,(div (nat (expt 2 30)) (nat 1) `(sylc pMulNat ,(nat 2) ,t) (pth 'anr 'anr 'anl))
												(Lsyl (!! lzXorLow i) (iand (iand (iand ,b ,n) (mEqTrd ,(pth 'anr 'anr 'anr) (La1i (Teqcom lzPow30))))
													(La1i (iani (iani ,(bkM-nat M30) (Teqtr lzFull30 (Teqcom lzPow30))) ,(bkM-nat 30)))))))))))))))))))

		# -- The new object

		(theorem F lsdOnlyDigit ((E N class)) "lz_digitAt E mz N -> lz_digits E u1 N"
			`(mpbird (Lsyl lzDigitsC (iand (La1i Tb10) (Lsyl lzOnlySum (iand (Lsyl anl (Lsyl anr anl)) (La1i (iani mEqId lzWeightNone))))))
				(Lsyl lz_digitsMore (iand (La1i lz_digitsNone) Lid))))
		(theorem F pub lz_smallDigit ((U Y C L H G M Z K E N class) (e o set)) (str #"(lz_world U Y C L H M Z /\ lz_cont Y C H K E) /\ (lz_counting H G u1 e o /\ lz_digitAt e mz N) -> "
				#"((lz_world U Y C L G M Z /\ lz_cont Y C G K E) /\ lz_grows H G) /\ (lz_hasOctets G (yo_ofObj o) e /\ lz_digits e u1 N)")
			(note `(Lsyl lz_countingStore ,(fst 'anr))
				`(iand
					(iand (iand (Lsyl lz_worldKeep (iand (iand ,(pth 'anl 'anl 'anl) ,(snd 'anr)) ,(fst 'anr))) (Lmpd ,(pth 'anl 'anl 'anr) (Lsyl lz_contKeep ,(snd 'anr)))) ,(snd 'anr))
					(iand (Lsyl lz_countingOctets ,(pth 'anl 'anr 'anl)) (Lsyl lsdOnlyDigit ,(pth 'anl 'anr 'anr))))))
		(theorem F lsdBit ((P class)) #"pNat P /\ paLT P u2 -> paLT P word_mod64" (proof (by lia :cert ((0 1)))))
		(theorem F lsdDigit1 ((N class)) (str low-n " -> paLT N u100000000") (proof (by lia :cert ((0 1)))))
		(theorem F lsdDigit ((N class)) (str low-n #" -> pNat N /\ paLT N lz_base") (named '(iand anl lsdDigit1)))
		(theorem F lsdRoom1 () "u10 = pMul u8 (ms u1)" (proof (by lia)))
		(theorem F lsdRoom () "u10 = lz_room u1" (named 'lsdRoom1))

		# the `ref_new` K with 16 octets, as `new-digits` of `digitnew` for 1 digit
		(define (new-one o j e k d env vals runtime stops store go)
			(let ((to (list-ref k 3)))
				(run-make o j k (known-at env d) (num 0) (num 16) vals (set-of-body (body-of to)) (has to (runtime d)) (has 1 (runtime d))
					(all-of '(g) `(Lsyl lz_stopsAt ,(stops d)))
					(uses (list e) `(Lsyl (!! lnwE ,e) (Lsyl lz_newDigitsMade (iand (iand ,(store (+ d 1)) anr) (La1i (iani ,(bkM-nat 1) lsdRoom)))))
						(all-of '(g) (go (+ d 2)))))))

		# the 8 lets of `put-small` and its write at K of depth D: NUMBER is `lsdHalves` of the integer V and its word, the name WORD, and
		# MADE is `lz_madeAt` with 1 digit for the name OBJECT. NAMES are 9 names for what comes in: the object, the halves of `lsdHalves`
		# and the mask, the index of the lemmas, the octets and the store. GO gets the rest, ENV, where the object is `yo_ofObj` of the 1st
		# name, and OFF: what it proves at depth 1 is at OFF + 1. The object is at D + 1, the halves at D + 2, and at OFF the store with the digit
		(define (put-small names k d env nat-w number made object go)
			(let*
				((name (λ (n) (list-ref names n))) (d1 (+ d 1)) (d2 (+ d 2)) (d3 (+ d 3)) (half (λ (d) (at d d2))) (mask (λ (d) (at d d3)))
					(h (λ path (λ (d) (apply pth (cons (half d) path))))) (m (λ path (λ (d) (apply pth (cons (mask d) path)))))
					(low-n (h 'anl 'anl)) (low-b (h 'anl 'anr)) (low-p (h 'anr 'anl 'anl)) (low-q (h 'anr 'anl 'anr)) (nat-of (λ (low) (λ (d) (fst (low d)))))
					(wide (λ (low) (λ (d) `(Lsyl lzWide1 ,(low d)))))
					(at-0 (λ (env) (cons (here-at (cadr k) (λ (d) `(mpbid (La1i (ax_mp lzPlaceZero lzWordValueIs)) ,((seen env (cadr k)) d)))) env))))
				(uses (list (name 0)) `(Lsyl (!! ldlMadeE ,(name 0)) ,(made d))
					(uses (list (name 1) (name 2) (name 3) (name 4)) `(Lsyl (!! lsdHalvesE ,(name 1) ,(name 2) ,(name 3) ,(name 4)) ,(number (+ d 1)))
						(uses (list (name 5)) `(Lsyl (!! lzSignMask ,(name 5) ,(name 6) ,(name 7)) ,((h 'anr 'anr 'anr 'anl) d2))
							((const 64 8) k d3 env (λ (env)
								((shr nat-w (nat-of low-b) (wide low-b) (h 'anr 'anr 'anl 'anr)) (after 1 k) d3 env (λ (env)
									((shr nat-w (nat-of low-p) (λ (d) `(Lsyl lsdBit ,(low-p d))) (h 'anr 'anr 'anr 'anr 'anl)) (after 2 k) d3 env (λ (env)
										((const 64 0) (after 3 k) d3 env (λ (env)
											((difference (lit 0) (nat-of low-p) (m 'anl 'anl 'anl) (m 'anl 'anl 'anr) (m 'anl 'anr)) (after 4 k) d3 env (λ (env)
												((const 64 M30) (after 5 k) d3 env (λ (env)
													((and64 (m 'anl 'anl 'anl) (lit M30) (nat-of low-q) (wide low-q) (m 'anr)) (after 6 k) d3 env (λ (env)
														((xor64 (nat-of low-b) (nat-of low-q) (nat-of low-n) (λ (d) `(Lsyl lzWide1 (iand ,(fst (low-n d)) (Lsyl lzWider ,(low-n d))))) (h 'anr 'anr 'anr 'anr 'anr)) (after 7 k) d3 env (λ (env)
															(let ((k (after 8 k)) (off (+ d3 1)) (env2 (made-env env object (λ (d) (fst (at d d1))))))
																(uses (list (name 7) (name 8))
																	(write-digit (name 7) (name 8) k d3 (at-0 env2) (λ (d) (snd (at d d1)))
																		(λ (_) `(La1i (iani ,(bkM-nat 0) ,(bkM-lt 0 1)))) (λ (d) `(Lsyl lsdDigit ,(low-n d))))
																	(run-do k (fst 'anr) `(skr_sets ,(go (after 1 k) (shifted env2 off) off))))))))))))))))))))))))))
))
