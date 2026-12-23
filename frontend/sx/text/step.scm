# A step of the reader (read.scm, `rd-step`): if the state behind an octet says what completes the text, so does the one before it
(define-library (frontend sx text step)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx text literal) num)
		(prefix (only (frontend sx text start) F set differ plain) frontend/sx/text/start:))
	(export F)
	(begin
		(define F (unit "frontend/sx/text/step"))
		(import-unit F frontend/sx/text/start:F)
		(define set frontend/sx/text/start:set)
		(define differ frontend/sx/text/start:differ)
		(define plain frontend/sx/text/start:plain)
		(define (nat-set p) `(Lsyl sxzNatSet ,p))
		# the closed fact I of the numeral N: that it is one, or its value
		(define (numeral n i) `(La1i (ax_mp ,(num n) ,i)))

		# -- Octets that are left

		(theorem F sxsStopCons ((C I class)) #"sxrSeq I /\ ~ sxt_inner C -> sxuStop (seq_cons C I)"
			`(Lsyl (bi2i (!! sxuStopAt c2 k2)) (!! nexd c2 (!! nexd k2 (mtd anr
				(exp (mpbid (Lsyl sxrInnerC (sylc sxrHead ,(fst 'anl) ,(sym (fst 'anr)))) ,(snd 'anr))))))))
		(define inside '(cLetter cDigit cInner))
		(theorem F sxsNoLine ((Q class)) #"sx_head Q = sym_cLetter \/ sx_head Q = sym_cDigit \/ sx_head Q = sym_cInner -> ~ sx_head Q = sym_cLine"
			(cases* 'Lid (cases* 'anr (differ 'anr 'cLetter 'cLine) (differ 'anr 'cDigit 'cLine)) (differ 'anr 'cInner 'cLine)))
		(theorem F sxsLineIs ((J I class)) #"sxsLine J I -> (sxrSeq J /\ sxuStop J) /\ sxt_note J I" '(Lsyl anl (bi1i (!! sxsLineAt e1 j1))))
		(theorem F sxsStopped ((C Q J I class))
			#"((sx_isNat C /\ sxrSeq I) /\ sxsOctet C Q J I) /\ (~ (sx_head Q = sym_cLetter \/ sx_head Q = sym_cDigit \/ sx_head Q = sym_cInner) /\ ~ sx_head Q = sym_cBad) -> sxrSeq J /\ sxuStop J"
			(lets ((h (fst (up 2))) (c (fst h)) (seq (snd h)) (other `(Lmpd anr ,(snd (snd (fst (up 1)))))))
				`(casesda
					,(fst `(Lsyl sxsLineIs (Lmpd anr ,(fst (snd (fst (up 1)))))))
					(iand
						(mpbird (Lsyl sxrSeqC ,(fst other)) (sylc sxrSeqCons ,(nat-set c) ,seq))
						(mpbird (Lsyl sxuStopC ,(fst other)) (Lsyl sxsStopCons (iand ,seq
							(Lsyl sxsNotInner (iand (iand (Lsyl natvNat ,c) ,(snd other)) ,(snd 'anl))))))))))

		# -- Types

		(theorem F sxsReadTy ((S class)) #"sx_isReadState S -> sx_head S = sym_rAt -> sx_isToken (sx_arg1 S) /\ (sx_isDatum (sx_arg2 S) /\ sx_isOpen (sx_arg3 S))"
			`(Lsyl (eori
				(exp (sylc absurd (mtbird (Lsyl Teqeq1 (mEqTrd (Lsyl sx_headEq anl) (La1i sx_headNode))) (La1i sym_rBad_ne_rAt)) anr))
				(a1d anr)) sx_isReadStateInv))
		# from what a token has, by its head: the case I of 6 in `sx_isTokenInv`
		(define (token i name)
			(lets ((heads '(tNone tNote tHash tHex tName tNumber))
					(no (λ (k) (let ((s (lref heads k)))
						`(exp (sylc absurd ,(differ (if (< k 4) `(mEqTrd (Lsyl sx_headEq anl) (La1i sx_headNode)) (fst 'anl)) s name) anr))))))
				`(Lsyl ,(el-or (map (λ (k) (if (= k i) '(a1d anr) (no k))) (iota 0 1 6))) sx_isTokenInv)))
		(theorem F sxsNameTy ((T class)) #"sx_isToken T -> sx_head T = sym_tName -> sx_isNat (sx_arg1 T)" (token 4 'tName))
		(theorem F sxsNumberTy ((T class)) #"sx_isToken T -> sx_head T = sym_tNumber -> sx_isNat (sx_arg1 T) /\ sx_isNat (sx_arg2 T)" (token 5 'tNumber))

		# -- An octet behind a name or a numeral X, and a digit

		(theorem F sxsAfterIs ((X C Q A K class))
			#"sx_head (rd_give X A K) = sym_rAt -> rd_after X C Q A K = rd_start C Q (sx_arg2 (rd_give X A K)) (sx_arg3 (rd_give X A K))" 'ws_ifT)
		(theorem F sxsAfterNot ((X C Q A K class)) #"~ sx_head (rd_give X A K) = sym_rAt -> rd_after X C Q A K = sx_rBad" 'ws_ifF)
		(theorem F sxsAfter ((D X C Q A K J I class))
			#"sx_isDatum X /\ (((sx_isNat C /\ sxrSeq I) /\ (sx_isDatum A /\ sx_isOpen K)) /\ sxsOctet C Q J I) -> sxsLive D (rd_after X C Q A K) I -> ~ sx_head Q = sym_cBad /\ sxzThen D A K X J"
			(lets ((x (fst (up 2))) (h (snd (up 2))) (types (snd (fst h)))
					(live '(mpbid (Lsyl sxsLiveC (Lsyl sxsAfterIs anr)) (Lsyl anr anl)))
					(give `(Lmpd anr (Lsyl sxsReadTy (sxn_syl3 rd_giveTy ,x ,(fst types) ,(snd types))))))
				`(exp (casesda
					(iand
						(Lsyl inot (exp (Lmpd ,(down live) (Lsyl sxsBad (Lsyl sxsStartBad (iand (La1i tru) anr))))))
						(Lmpd (Lmpd ,live (Lsyl sxsStart (iand (iand ,(fst (fst h)) ,(snd give)) ,(snd h))))
							(Lsyl sxzGive (iand (iand ,x ,(fst types)) ,(snd types)))))
					(Lmpd (Lsyl anr anl) (Lsyl sxsBad (Lsyl sxsAfterNot anr)))))))
		(theorem F sxsDigits ((D B N C A K I class))
			#"(sx_isNat C /\ (sxt_letter (natv C) \/ sxt_decimal (natv C))) /\ (sx_isNat B /\ (natv B = Tb0 (Tb1 (Tb0 u1)) \/ natv B = u10)) -> sxsLive D (rd_digit B N C A K) I -> sxt_digit (natv B) (natv C) (natv (rd_value C)) /\ sxzNumber D A K (natv B) (natv (rd_more B N (rd_value C))) I"
			(lets ((h (up 2)) (c (fst (fst h))) (b (fst (snd h))) (base (snd (snd h))) (lt '(iand (La1i tru) anr)))
				`(exp (casesda
					(iand
						(Lsyl sxdDigit (iand ,(fst h) (iand ,base (mpbid (sylc sxa_ltV (Lsyl rd_valueTy ,c) ,b) anr))))
						(sylc sxsIsNumber (iand ,refl ,base) (Lmpd (Lsyl anr anl) (Lsyl sxsAt (Lsyl sxsDigit ,lt)))))
					(Lmpd (Lsyl anr anl) (Lsyl sxsBad (Lsyl sxsNoDigit ,lt)))))))
		(theorem F sxsFirst ((B V class)) #"sx_isNat B /\ sx_isNat V -> natv (rd_more B sx_Z V) = natv V"
			(lets ((v '(Lsyl natvNat anr)))
				(tr (sym '(sxn_syl3 sxdMore anl (La1i sx_isNat_Z) anr))
					(tr `(sylc pAddEq ,(tr `(sylc pMulEq ,refl (La1i natv_Z)) '(Lsyl pMul0 (Lsyl natvNat anl))) ,refl)
						(tr `(sylc sxdComm (La1i pZeroNat) ,v) `(Lsyl pAdd0 ,v))))))

		# -- The step

		(define (digits-at p) (all '(x j) `(aneq2d (aneq1d (Lsyl sx_indCong ,(pair p refl))))))
		(theorem F sxsNameT ((D A K B N I J class)) #"I = J -> (sxzName D A K B N I <-> sxzName D A K B N J)" (digits-at 'Lid))
		(theorem F sxsNumberT ((D A K B N I J class)) #"I = J -> (sxzNumber D A K B N I <-> sxzNumber D A K B N J)" (digits-at 'Lid))
		(theorem F sxsStep ((D C Q T A K J I class))
			#"((sx_isNat C /\ sxrSeq I) /\ (sx_isToken T /\ (sx_isDatum A /\ sx_isOpen K))) /\ sxsOctet C Q J I -> sxsLive D (rd_step C Q T A K) I -> sxsState D T A K J"
			# D facts behind the context, of which the 1st is the state and the 2nd the head of the token
			(lets ((h (λ (d) (fst (up d)))) (c (λ (d) (fst (fst (h d))))) (seq (λ (d) (snd (fst (h d))))) (types (λ (d) (snd (snd (h d)))))
					(token (λ (d) (fst (snd (h d))))) (octet (λ (d) (snd (up d))))
					(start (λ (d) `(iand (iand ,(fst (h d)) ,(types d)) ,(octet d))))
					(c-set (λ (d) (nat-set (c d)))) (i-set (λ (d) `(Lsyl sxrSeqSet ,(seq d))))
					(line (λ (d q) `(Lmpd ,q ,(fst (octet d))))) (other (λ (d q) `(Lmpd ,q ,(snd (octet d)))))
					(heads (λ (d . ps) (fold (λ (l p) `(iand ,l ,p)) `(iand (La1i tru) ,(at d 2)) ps)))
					(live (λ (step d . ps) `(mpbid (Lsyl sxsLiveC (Lsyl ,step ,(apply heads (cons d ps)))) ,(at d 1))))
					(says (λ (is step d . ps) `(Lsyl ,is (Lmpd ,(at d 1) (Lsyl sxsAt (Lsyl ,step ,(apply heads (cons d ps))))))))
					(bad (λ (step d . ps) `(Lmpd ,(at d 1) (Lsyl sxsBad (Lsyl ,step ,(apply heads (cons d ps)))))))
					(is-next (λ (eq p) `(mpbird (Lsyl sxzNextC (iand (iand ,refl ,refl) ,eq)) ,p)))
					(note-of (λ (p body) (open `(Lsyl (bi1i (!! sxsNoteAt i1)) ,p) (list '(i1) body))))
					(is-c (λ (n d) `(Lsyl (sxoEq ,(num n)) ,(c d))))
					(notes (λ (d q p) `(sxrNoteMore ,(c-set d) ,(seq d) (La1i xSetS) ,(fst (snd (other d q))) ,p)))
					(no-line (λ (p) `(Lsyl sxsNoLine ,p)))
					(numeral-of (λ (d p q) `(Lsyl sxsNumeral (iand ,(snd (other d (no-line p))) ,q))))
					(stopped (λ (d no after) `(Lsyl sxsStopped (iand (iand ,(fst (h d)) ,(octet d)) (iand ,no ,(fst after))))))
					(after (λ (step d datum . ps) `(Lmpd ,(apply live (append (list step d) ps)) (Lsyl sxsAfter (iand ,datum ,(start d))))))
					(name (λ (d) `(Lmpd ,(at d 2) (Lsyl sxsNameTy ,(token d))))) (number (λ (d) `(Lmpd ,(at d 2) (Lsyl sxsNumberTy ,(token d))))))
				`(exp (iand (iand (iand
					(exp (Lmpd ,(live 'sxsNone 2) (Lsyl sxsStart ,(start 2))))
					# a comment
					(exp (casesda
						(!! opsUse i1 ,(i-set 3) (Lsyl (bi2i (!! sxsNoteAt i1)) ,(ex '(i1) `(iand
							(mpbird (Lsyl sx_indCong ,(pair refl 'anr)) (Lsyl sxuNoteInd ,(snd `(Lsyl sxsLineIs ,(line 4 (at 2 1))))))
							,(is-next 'anr (down (says 'sxsIsNone 'sxsNoteLine 3 'anr)))))))
						,(note-of (says 'sxsIsNote 'sxsNoteMore 3 'anr)
							`(Lsyl (bi2i (!! sxsNoteAt i1)) ,(ex '(i1) `(iand
								(mpbird (Lsyl sx_indCong ,(pair (fst (other 4 (at 2 1))) refl)) ,(notes 4 (at 2 1) (fst 'anr)))
								,(snd 'anr))))))))
					(iand
						# a `#`
						(exp (casesda
							(Lmpd ,(says 'sxsIsNone 'sxsHashLine 3 'anr)
								(Lsyl sxzComment ,(let ((l `(Lsyl sxsLineIs ,(line 3 'anr)))) `(iand (iand ,(fst (fst l)) ,(snd l)) ,(i-set 3)))))
							(casesda
								,(note-of (says 'sxsIsNote 'sxsHashNote 4 (at 2 1) 'anr)
									(is-next `(Lsyl seq_consCong ,(fst (other 5 (at 3 1))))
										`(Lmpd ,(snd 'anr) (Lsyl sxzComment (iand (iand (sylc sxrSeqCons ,(c-set 5) ,(seq 5))
											(sxrNoteStart ,(seq 5) (orld (mpbid ,(is-c 32 5) ,(at 3 2))) ,(notes 5 (at 3 1) (fst 'anr)))) (La1i xSetS))))))
								(casesda
									,(is-next `(Lsyl seq_consCong ,(tr (fst (other 5 (at 3 1))) `(Lsyl seq_consCongX (mpbid ,(is-c 120 5) anr))))
										(says 'sxsIsHex 'sxsHashHex 5 (at 3 1) (at 3 2) 'anr))
									,(bad 'sxsHashBad 5 (at 3 1) (at 3 2) 'anr)))))
						# a `#x`
						(exp (casesda
							,(let ((digits `(Lmpd ,(live 'sxsHexDigit 3 'anr) (Lsyl sxsDigits (iand (iand ,(c 3) ,(numeral-of 3 '(orld anr) 'anr))
									(iand ,(numeral 16 'anl) (orrd ,(numeral 16 'anr))))))))
								(is-next `(Lsyl seq_consCong (Lsyl seq_consCong ,(fst (other 3 (no-line '(orld anr))))))
									`(Lmpd (mpbid (Lsyl sxsNumberC (iand (iand ,refl ,refl) (iand ,(numeral 16 'anr)
											(Lsyl sxsFirst (iand ,(numeral 16 'anl) (Lsyl rd_valueTy ,(c 3))))))) ,(snd digits))
										(Lsyl sxzHexStart (iand (iand ,(c-set 3) ,(seq 3)) (iand ,(nat-set `(Lsyl rd_valueTy ,(c 3)))
											(mpbid (Lsyl sxrDigitC (iand (iand ,(numeral 16 'anr) ,refl) ,refl)) ,(fst digits))))))))
							,(bad 'sxsHexBad 3 'anr)))))
					(iand
						# a name
						(exp (casesda
							(mpbird (Lsyl sxsNameT ,(fst (other 3 (no-line 'anr))))
								(Lmpd ,(says 'sxsIsName 'sxsNameMore 3 'anr)
									(Lsyl sxzNameMore (iand
										(iand (iand (La1i ,(num-set 256)) ,(nat-set (name 3))) (iand ,(c-set 3) ,(c-set 3)))
										(iand (iand ,(seq 3)
											,(tr `(sylc pAddEq (sylc pMulEq ,(sym (numeral 256 'anr)) ,refl) ,refl) `(sxn_syl3 sxdMore ,(numeral 256 'anl) ,(name 3) ,(c 3))))
											,(nth-or 0 3 `(iand ,refl (iand (Lsyl sxsInner (iand ,(snd (other 3 (no-line 'anr))) anr)) ,refl))))))))
							,(let ((a (after 'sxsNameEnd 3 `(Lsyl sx_isDatum_dName ,(name 3)) 'anr)))
								`(Lmpd ,(snd a) (Lsyl sxzNameStop (iand (iand (La1i ,(num-set 256)) ,(name 3)) ,(stopped 3 'anr a)))))))
						# a numeral
						(exp (exp (casesda
							,(let ((digits `(Lmpd ,(live 'sxsNumberMore 4 'anr) (Lsyl sxsDigits (iand (iand ,(c 4) ,(numeral-of 4 '(orld anr) 'anr))
									(iand ,(fst (number 4)) ,(at 2 1)))))))
								`(mpbird (Lsyl sxsNumberT ,(fst (other 4 (no-line '(orld anr)))))
									(Lmpd ,(snd digits) (Lsyl sxzNumberMore (iand
										(iand (iand ,(nat-set (fst (number 4))) ,(nat-set (snd (number 4)))) (iand ,(c-set 4) ,(nat-set `(Lsyl rd_valueTy ,(c 4)))))
										(iand (iand ,(seq 4) (sxn_syl3 sxdMore ,(fst (number 4)) ,(snd (number 4)) (Lsyl rd_valueTy ,(c 4)))) ,(fst digits)))))))
							(casesda
								,(bad 'sxsNumberBad 5 (at 2 1) 'anr)
								,(let ((a (after 'sxsNumberEnd 5 `(Lsyl sx_isDatum_dNumber ,(snd (number 5))) (at 2 1) 'anr)))
									`(Lmpd ,(snd a) (Lsyl sxzNumberStop (iand (iand ,(nat-set (fst (number 5))) ,(snd (number 5)))
										,(stopped 5 '(Lsyl (bi2i notor) (iand (Lsyl anr anl) anr)) a))))))))))))))
))
