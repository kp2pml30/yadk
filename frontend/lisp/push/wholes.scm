# The digits and whole numbers of the pushing's reader are those of the grammar
(define-library (frontend lisp push wholes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(backend object proof eval)
		(frontend sx text terms)
		(only (frontend lisp push letters) mp* is-nat value)
		(prefix (only (frontend lisp source numbers) F) frontend/lisp/source/numbers:)
		(prefix (only (frontend lisp push gives) F) frontend/lisp/push/gives:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/wholes"))
		(import-unit F frontend/lisp/push/gives:F)
		(import-unit F frontend/lisp/source/numbers:F)

		# -- Digits
		(theorem F lhwAbove ((C E class)) #"(pNat C /\ E = sxt_c0) /\ sxt_decimal C -> ~ paLT C E" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lhwShift ((C D E class)) #"((pNat C /\ pNat D) /\ E = sxt_c0) /\ pAdd E D = C -> C = pAdd D sxt_c0" (proof (by lia :cert ((1 -1) (0 1)))))
		(theorem F lhwSwap ((A B class)) #"pNat A /\ pNat B -> pAdd A B = pAdd B A" (proof (by lia)))
		(define c0 (is-nat 48))
		(define (minus-0 typed) (mp* 'nat_subTy typed `(La1i ,c0)))
		(theorem F lhwDigit ((C class)) #"sx_isNat C /\ sxt_decimal (natv C) -> sxt_digit lr_ten (natv C) (natv (nat_sub C (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 (sx_B1 sx_Z))))))))"
			`(orld (orrd (iand (orld ,refl) (iand anr (Lsyl lhwShift (iand
				(iand (iand (Lsyl natvNat anl) (Lsyl natvNat ,(minus-0 'anl))) (La1i ,(value 48)))
				,(mp* 'sxa_subV 'anl `(La1i ,c0) `(Lsyl lhwAbove (iand (iand (Lsyl natvNat anl) (La1i ,(value 48))) anr))))))))))
		(theorem F lhwMore ((N C class)) #"sx_isNat N /\ sx_isNat C -> natv (lps_more N C) = pAdd (pMul lr_ten (natv N)) (natv (nat_sub C (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 (sx_B1 sx_Z))))))))"
			(let* ((digit (minus-0 'anr)) (times (mp* 'nat_mulTy `(La1i ,(is-nat 10)) 'anl)))
				(tr (mp* 'sxa_addV digit times)
					(tr `(Lsyl lhwSwap (iand (Lsyl natvNat ,digit) (Lsyl natvNat ,times)))
						`(Lsyl Taddeq1 ,(tr (mp* 'sxa_mulV `(La1i ,(is-nat 10)) 'anl) `(Lsyl Tmuleq1 (La1i ,(value 10)))))))))

		# -- Whole numbers
		(theorem F lhwSum0 ((A class)) #"pNat A -> pAdd mz A = A" (proof (by lia)))
		(theorem F lhwPlusOf ((A class) (na #"pNat A")) #"lp_diff (lp_nat A) A mz" `(lmnDiffNat na ,(nat 0) na (ax_mp na lhwSum0)))
		(theorem F lhwMinusOf ((P class) (np #"pNat P")) #"lp_diff (lp_neg P) mz (ms P)"
			`(lmnDiffNeg ,(nat 0) (ax_mp np pSuccNat) np (ax_mp (ax_mp np pSuccNat) lhwSum0)))
		# the same behind a hypothesis, by a class that is a number without it
		(theorem F lhwNatC ((A B class)) #"A = B -> (pNat A <-> pNat B)" (proof (by congr)))
		(theorem F lhwIfNat ((A class)) #"pNat (ws_if (pNat A) A mz)"
			`(ax_mp tru ,(cases* '(La1i em) '(mpbird (Lsyl lhwNatC (Lsyl ws_ifT anr)) anr) `(mpbird (Lsyl lhwNatC (Lsyl ws_ifF anr)) (La1i ,(nat 0))))))
		(theorem F lhwPlusC ((A B class)) #"A = B -> (lp_diff (lp_nat A) A mz <-> lp_diff (lp_nat B) B mz)" (proof (by congr)))
		(theorem F lhwMinusC ((A B class)) #"A = B -> (lp_diff (lp_neg A) mz (ms A) <-> lp_diff (lp_neg B) mz (ms B))" (proof (by congr)))
		(theorem F lhwPlus ((A class)) #"pNat A -> lp_diff (lp_nat A) A mz" '(mpbid (Lsyl lhwPlusC ws_ifT) (La1i (lhwPlusOf lhwIfNat))))
		(theorem F lhwMinus ((A class)) #"pNat A -> lp_diff (lp_neg A) mz (ms A)" '(mpbid (Lsyl lhwMinusC ws_ifT) (La1i (lhwMinusOf lhwIfNat))))

		# -- The number of the digits N behind the sign S, which is - if M says so
		(def F local lhwSigned ((M S class)) wff #"M = sx_True /\ S = sxt_minus \/ M = sx_False /\ ~ S = sxt_minus")
		(theorem F lhwSignedOf ((S class)) #"sx_isNat S -> lhwSigned (nat_eq S (sx_B1 (sx_B0 (sx_B1 (sx_B1 (sx_B0 (sx_B1 sx_Z))))))) (natv S)"
			(let ((c45 `(La1i ,(is-nat 45))))
				(cases* `(Lsyl sx_isBoolInv ,(mp* 'nat_eqTy 'Lid c45))
					`(orld (iand anr ,(tr `(Lsyl natvEq (mpbid ,(mp* 'sxa_eqV 'anl c45) anr)) `(La1i ,(value 45)))))
					`(orrd (iand anr (mtand (La1i obq_neFT)
						,(tr (sym (down 'anr)) `(mpbird ,(mp* 'sxa_eqV '(Lsyl anl anl) c45)
							,(mp* 'natvInj '(Lsyl anl anl) c45 (tr 'anr `(La1i (ax_mp ,(value 45) Teqcom))))))))))))
		(generate F (λ (env mutation)
			(list
				(equation env '(lhwNumberPlusE (N) () (lps_number (sx_False) N)))
				(equation env '(lhwNumberZeroE () () (lps_number (sx_True) (sx_Z))))
				(equation env '(lhwNumberMinusE (N) ((wn (wceq (sx_head N) (sym_Z)))) (lps_number (sx_True) N))))))
		(theorem F lhwNatEq ((A B class)) #"A = B -> lp_nat A = lp_nat B" (proof (by congr)))
		(theorem F lhwNumC ((V A B W C D class)) #"V = W /\ (A = C /\ B = D) -> (lp_diff V A B <-> lp_diff W C D)"(proof (by congr)))
		(theorem F lhwNotZ ((N class)) #"sx_isNat N /\ ~ N = sx_Z -> ~ sx_head N = sym_Z"
			(let ((other (λ (kind) `(mpbird (noteqd (Lsyl Teqeq1 ,(fst 'anr))) (La1i ,(sx-sym-ne kind 'Z))))))
				(cases* '(Lsyl sx_isNatInv anl)
					(cases* 'anr '(sylc absurd (Lsyl anr (Lsyl anl anl)) anr) (other 'B0))
					(other 'B1))))
		(theorem F lhwNumber ((M N S class)) #"(sx_isBool M /\ sx_isNat N) /\ lhwSigned M S -> lr_number S (natv N) (lpd_datum (lps_number M N))"
			(let*
				((typed '(Lsyl anr (Lsyl anl anl))) (typed-2 (down typed)))
				(cases* 'anr
					`(orld (iand ,(snd 'anr)
						,(cases* '(La1i em)
							`(mpbird (Lsyl lhwNumC (iand
									,(tr `(Lsyl lwkDatumC ,(tr (mp* 'lps_numberEq (down (fst 'anr)) 'anr) '(La1i lhwNumberZeroE))) `(La1i (mEqTr (ax_mp sx_isNat_Z lpd_datumInt) (ax_mp natv_Z lhwNatEq))))
									(iand ,refl ,(tr '(Lsyl natvEq anr) '(La1i natv_Z)))))
								(La1i (ax_mp ,(nat 0) lhwPlus)))
							(let ((pred (mp* 'nat_predTy typed-2)))
								`(mpbird (Lsyl lhwNumC (iand
										,(tr `(Lsyl lwkDatumC ,(tr (mp* 'lps_numberEq (down (fst 'anr)) refl) `(Lsyl lhwNumberMinusE (Lsyl lhwNotZ (iand ,typed-2 anr))))) `(Lsyl lpd_datumNeg ,pred))
										(iand ,refl ,(sym (mp* 'sxa_predV typed-2 'anr)))))
									(Lsyl lhwMinus (Lsyl natvNat ,pred)))))))
					`(orrd (iand ,(snd 'anr)
						(mpbird (Lsyl lhwNumC (iand
								,(tr `(Lsyl lwkDatumC ,(tr (mp* 'lps_numberEq (fst 'anr) refl) '(La1i lhwNumberPlusE))) `(Lsyl lpd_datumInt ,typed))
								(iand ,refl ,refl)))
							(Lsyl lhwPlus (Lsyl natvNat ,typed))))))))))
