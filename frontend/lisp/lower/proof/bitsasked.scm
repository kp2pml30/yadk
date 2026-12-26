# The block `bits-of` for 2 integers in objects, whose result the program gets
(define-library (frontend lisp lower proof bitsasked)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend lisp lower proof digitloop) env-of any word)
		(prefix (only (frontend lisp lower proof bitsof) F) frontend/lisp/lower/proof/bitsof:)
		(prefix (only (frontend lisp lower proof shiftint) F) frontend/lisp/lower/proof/shiftint:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/bitsasked"))
		(import-unit F frontend/lisp/lower/proof/bitsof:F)
		(import-unit F frontend/lisp/lower/proof/shiftint:F)

		(define V 'xSetS)

		# -- The op and its result

		(define op-text #"(((J = lp_band \/ J = lp_bior) \/ J = lp_bxor) /\ lp_bits J V1 V2 X)")
		(define (row op) (str "J = " op #" /\ lp_bits " op " V1 V2 X"))
		(theorem F lbrRows ((J V1 V2 X class)) (str op-text " -> (((" (row "lp_band") #") \/ (" (row "lp_bior") #")) \/ (" (row "lp_bxor") "))")
			(let ((is (λ (d) `(iand anr (mpbid (Lsyl lzBitsC (iand anr ,refl)) ,(snd (up d)))))))
				(split 'anl (split 'anr `(orld (orld ,(is 2))) `(orld (orrd ,(is 2)))) `(orrd ,(is 1)))))
		(theorem F lbrInt ((J V1 V2 X class)) (str op-text " -> lp_isInt X")
			(let ((int (λ (rule d) (pth `(Lsyl ,rule (iand (Lsyl (bi1i lbiRowsOf) ,(snd (up d))) anr)) 'anl 'anr))))
				(split 'anl (split 'anr (int 'lbiRow2E 2) (int 'lbiRow3E 2)) (int 'lbiRow4E 1))))
		(theorem F lbrNumberE ((X class) (bound m set)) #"lbiNumber X -> E. m (finiteNat m /\ (X = lp_nat m \/ X = lp_neg m))" 'Lid)

		# -- `bits-of`

		(theorem F lbrSome ((N class)) #"pNat N /\ paLT mz N -> ~ N = mz" (proof (by lia :cert (gt ((0 1))))))
		# with the numbers of digits N and W
		(define (given n w)
			(str #"(((lz_hasRuntime P /\ lz_stops U I T P Y C L (lm_rt (lm_one X) E)) /\ ((lz_world U Y C L H M Z /\ lz_cont Y C H K E) /\ "
				#"(lz_hasOctets H A p /\ lz_hasOctets H B q))) /\ ((lz_digits p " n #" NA /\ lz_digits q " w #" NB) /\ ((paLT " n #" u8000000 /\ paLT " w #" u8000000) /\ (paLT mz " n #" /\ paLT mz " w #")))) /\ "
				"(" op-text #" /\ (lz_signs V1 NA F /\ lz_signs V2 NB Q))"))
		(define (stmt n w)
			(str (given n w) " -> lz_goes U I T P Y C L H M " (env-of (word "J") (any "A") (word n) (word "F") (any "B") (word w) (word "Q") (any "K") (any "Z"))
				" lzb_128 (lm_rt (lm_one X) E)"))
		(theorem F lbrBits ((U I T P Y C L H M J A N F B W Q X E K Z NA NB V1 V2 class) (p q set) (bound m g g1 w o j e r n i set)
				(hJ #"xSet J") (hA #"xSet A") (hN #"xSet N") (hF #"xSet F") (hB #"xSet B") (hW #"xSet W") (hQ #"xSet Q") (hX #"xSet X") (hE #"xSet E") (hK #"xSet K") (hZ #"xSet Z"))
			(stmt "N" "W")
			(uses '(m) `(Lsyl (!! lbrNumberE m) (Lsyl lbiIntE (Lsyl lbrInt ,(fst 'anr))))
				(let*
					((g (λ path (apply pth (cons (up 2) path)))) (state (g 'anl 'anl 'anr 'anl))
						# an operand: SIDE is `anl` or `anr`
						(operand (λ (side)
							(let ((digits (g 'anl 'anr 'anl side)))
								`(iand
									(iand (iand ,(g 'anl 'anl 'anr 'anr side) ,digits)
										(iand ,(g 'anl 'anr 'anr 'anl side) (Lsyl lbrSome (iand (Lsyl anl (Lsyl lz_digitsNat ,digits)) ,(g 'anl 'anr 'anr 'anr side)))))
									(iand ,(pth `(Lsyl lz_digitsNat ,digits) 'anr 'anl) ,(g 'anr 'anr side))))))
						(case (λ (bit signs)
							`(Lsyl (!! lobBits g g1 w o j e r n i hJ hA hN hF hB hW hQ hK hZ ,(num bit)) (iand
								(iand
									(iand (iand ,(g 'anl 'anl 'anl) (Lsyl anl (Lsyl lzWorldE ,(fst state)))) (iand ,(operand 'anl) ,(operand 'anr)))
									(iand (iand (Lsyl indNatCv ,(fst (at 2 1))) ,signs) (Lsyl lbrRows ,(g 'anr 'anl))))
								(Lsyl (lsiTrims hX hE hK hZ) (iand ,(g 'anl 'anl 'anl) (iand ,state ,signs))))))))
					(split (snd 'anr) (case 0 `(orld (iand ,refl anr))) (case 1 `(orrd (iand ,refl anr)))))))
		(theorem F lbrSame ((U I T P Y C L H M J A N F B W Q X E K Z NA NB V1 V2 S1 S2 class) (p q set))
			(str "S1 = N /\\ S2 = W -> (" (stmt "S1" "S2") " <-> " (stmt "N" "W") ")") (proof (by congr)))
		(theorem F lbrAny ((U I T P Y C L H M J A N F B W Q X E K Z NA NB V1 V2 class) (p q set) (bound s1 s2 m g g1 w o j e r n i set)
				(hJ #"xSet J") (hA #"xSet A") (hF #"xSet F") (hB #"xSet B") (hQ #"xSet Q") (hX #"xSet X") (hE #"xSet E") (hK #"xSet K") (hZ #"xSet Z"))
			(stmt "N" "W")
			(let ((nat-of (λ (d side) `(Lsyl anl (Lsyl lz_digitsNat ,(pth (up d) 'anl 'anr 'anl side))))))
				`(!! opsUseNat s1 ,(nat-of 0 'anl) (!! opsUseNat s2 ,(nat-of 1 'anr)
					(Lmpd ,(up 2) (mpbid (Lsyl lbrSame (iand ,(snd (at 2 1)) ,(snd (at 2 2))))
						(La1i (!! lbrBits m g g1 w o j e r n i hJ hA ,V hF hB ,V hQ hX hE hK hZ))))))))
		(theorem F pub lz_toBits((U I T P Y C L H M J A N F B W Q X E K Z NA NB V1 V2 class) (p q set)
				(hJ #"xSet J") (hA #"xSet A") (hF #"xSet F") (hB #"xSet B") (hQ #"xSet Q") (hX #"xSet X") (hE #"xSet E") (hK #"xSet K") (hZ #"xSet Z"))
			(stmt "N" "W") (named '(!! lbrAny s1 s2 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 hJ hA hF hB hQ hX hE hK hZ)))
))
