# The value that the reader (read.scm) gives a digit is that of the grammar
(define-library (frontend sx text digits)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx text literal) num)
		(prefix (only (frontend sx text octets) F) frontend/sx/text/octets:))
	(export F)
	(begin
		(define F (unit "frontend/sx/text/digits"))
		(import-unit F frontend/sx/text/octets:F)

		(theorem F sxdNotLt ((A C class)) #"pNat A -> pNat C -> paLT A (ms C) -> ~ paLT C A" (proof (by lia :cert ((0 1)))))
		(theorem F sxdHigher ((C class)) #"pNat C -> ~ paLT C sxt_a -> ~ paLT C sxt_cA" (proof (by lia :cert ((0 1)))))
		(theorem F sxdUnder () #"~ paLT sxt_under sxt_cA" (proof (by lia)))
		(theorem F sxdLetter ((C class)) #"pNat C -> sxt_letter C -> ~ paLT C sxt_cA"
			(let ((from (λ (a p d) `(sxn_syl3 sxdNotLt (La1i ,(nat a)) ,(downs d 'anl) ,(fst p)))))
				`(exp ,(split '((97 . 65) . 95) 'anr
					(λ (a p d)
						(case a
							((97) `(sylc sxdHigher ,(downs d 'anl) ,(from a p d)))
							((65) (from a p d))
							(else `(mtbird (Lsyl word_ltCongL ,p) (La1i sxdUnder)))))))))

		# a digit C with the value V: 48 + V = C and a decimal one, or 55 + V or 87 + V, and not below A or a
		(def F local sxdOf ((C V class)) wff
			#"(sxt_decimal C /\ pAdd sxt_c0 V = C) \/ ((~ paLT C sxt_cA /\ pAdd (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 u1))))) V = C) \/ (~ paLT C sxt_a /\ pAdd (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 u1)))))) V = C))")
		(theorem F sxdDecimal ((C V class)) #"pNat C -> pNat V -> pAdd sxt_c0 V = C -> C = pAdd V sxt_c0" (proof (by lia :cert ((0 -1)))))
		(define (letter-of a k f)
			(let ((facts (string-append "pNat C -> pNat V -> ~ paLT C " a " -> pAdd (" k ") V = C -> ")))
				(list (string-append facts "~ paLT V (Tb0 (Tb1 (Tb0 u1)))") (string-append facts "paLT V u10 -> paLT C (ms " f ")")
					(string-append facts "pAdd C (Tb0 (Tb1 (Tb0 u1))) = pAdd V " a))))
		(define low (letter-of "sxt_a" "Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 u1)))))" "sxt_f"))
		(define high (letter-of "sxt_cA" "Tb1 (Tb1 (Tb1 (Tb0 (Tb1 u1))))" "sxt_cF"))
		(theorem F sxdLow10 ((C V class)) (lref low 0) (proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F sxdLow16 ((C V class)) (lref low 1) (proof (by lia :cert ((0 -1) (2 1)))))
		(theorem F sxdLowV ((C V class)) (lref low 2) (proof (by lia :cert ((0 -1)))))
		(theorem F sxdHigh10 ((C V class)) (lref high 0) (proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F sxdHigh16 ((C V class)) (lref high 1) (proof (by lia :cert ((0 -1) (2 1)))))
		(theorem F sxdHighV ((C V class)) (lref high 2) (proof (by lia :cert ((0 -1)))))
		(theorem F sxdDigitOf ((B C V class))
			#"((pNat C /\ pNat V) /\ ((B = Tb0 (Tb1 (Tb0 u1)) \/ B = u10) /\ paLT V B)) /\ sxdOf C V -> sxt_digit B C V"
			(lets ((c (fst (fst 'anl))) (v (snd (fst 'anl))) (base (fst (snd 'anl))) (below (snd (snd 'anl)))
					# in the case of a letter and that of a base, which are 3 facts behind the context
					(c3 (downs 3 c)) (v3 (downs 3 v)) (not-below (fst (at 2 1))) (sum (snd (at 2 1)))
					(use (λ (l) `(Lmpd ,sum (Lmpd ,not-below (sylc ,l ,c3 ,v3)))))
					(under `(mpbid (Lsyl ordLtCongR anr) ,(downs 3 below)))
					(letter (λ (place a ten sixteen value)
						(cases* (downs 2 base)
							`(sylc absurd ,(use ten) ,under)
							(nth-or 2 3 `(iand anr ,(place `(iand
								(iand (sxn_syl3 sxoLe (La1i ,(nat a)) ,c3 ,not-below) (Lmpd ,under ,(use sixteen))) ,(use value)))))))))
				(cases* 'anr
					(nth-or 1 3 `(iand ,(down base) (iand ,(fst 'anr) (sxn_syl3 sxdDecimal ,(down c) ,(down v) ,(snd 'anr)))))
					(cases* 'anr
						(letter (λ (p) `(orrd ,p)) 65 'sxdHigh10 'sxdHigh16 'sxdHighV)
						(letter (λ (p) `(orld ,p)) 97 'sxdLow10 'sxdLow16 'sxdLowV)))))

		(theorem F sxdBelow55 ((C class)) #"pNat C -> ~ paLT C sxt_cA -> ~ paLT C (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 u1)))))" (proof (by lia :cert ((0 1)))))
		(theorem F sxdBelow87 ((C class)) #"pNat C -> ~ paLT C sxt_a -> ~ paLT C (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 u1))))))" (proof (by lia :cert ((0 1)))))
		(theorem F sxdLt ((C K N class) (h #"sx_isNat K /\ natv K = N")) #"sx_isNat C -> (nat_lt C K = sx_True <-> paLT (natv C) N)"
			'(bitrd (sylc sxa_ltV Lid (La1i (ax_mp h anl))) (La1i (ax_mp (ax_mp h anr) ordLtCongR))))
		(theorem F sxdSub ((C K N X class) (h #"sx_isNat K /\ natv K = N"))
			#"(sx_isNat C /\ X = nat_sub C K) /\ ~ paLT (natv C) N -> pAdd N (natv X) = natv C"
			(let ((n '(La1i (ax_mp h anr))))
				(tr `(sylc pAddEq ,(sym n) (Lsyl natvEq ,(snd 'anl)))
					`(Lmpd (mpbird (Lsyl (noteqd ordLtCongR) ,n) anr) (sylc sxa_subV ,(fst 'anl) (La1i (ax_mp h anl)))))))
		(theorem F sxdValue ((C class)) #"sx_isNat C /\ (sxt_letter (natv C) \/ sxt_decimal (natv C)) -> sxdOf (natv C) (natv (rd_value C))"
			(lets ((c 'anl) (n `(Lsyl natvNat ,c)) (test (λ (k d) `(Lsyl (sxdLt ,(num k)) ,(downs d c))))
					(sub (λ (k d e below) `(Lsyl (sxdSub ,(num k)) (iand (iand ,(downs d c) ,e) ,below))))
					(not-lt (λ (k d) `(mpbid (noteqd ,(test k d)) anr))) (lt-65 `(mpbid ,(test 65 1) anr))
					(f (at 2 1)))
				`(casesda
					,(cases* (down 'anr)
						`(sylc absurd (sylc sxdLetter ,(downs 2 n) anr) ,(down lt-65))
						`(orld (iand anr ,(sub 48 2 `(Lsyl ws_ifT ,f) `(sxn_syl3 sxdNotLt (La1i ,(nat 48)) ,(downs 2 n) ,(fst 'anr))))))
					(orrd (casesda
						(orld (iand ,(down (not-lt 65 1))
							,(sub 55 2 (tr `(Lsyl ws_ifF ,f) '(Lsyl ws_ifT anr)) `(sylc sxdBelow55 ,(downs 2 n) ,(down (not-lt 65 1))))))
						(orrd (iand ,(not-lt 97 2)
							,(sub 87 2 (tr `(Lsyl ws_ifF ,f) '(Lsyl ws_ifF anr)) `(sylc sxdBelow87 ,(downs 2 n) ,(not-lt 97 2))))))))))
		(theorem F sxdDigit ((B C class))
			#"(sx_isNat C /\ (sxt_letter (natv C) \/ sxt_decimal (natv C))) /\ ((B = Tb0 (Tb1 (Tb0 u1)) \/ B = u10) /\ paLT (natv (rd_value C)) B) -> sxt_digit B (natv C) (natv (rd_value C))"
			`(Lsyl sxdDigitOf (iand (iand (iand (Lsyl natvNat ,(fst 'anl)) (Lsyl natvNat (Lsyl rd_valueTy ,(fst 'anl)))) anr) (Lsyl sxdValue anl))))
		(theorem F sxdBelow65 ((C class)) #"pNat C -> paLT C (ms sxt_c9) -> paLT C sxt_cA" (proof (by lia :cert ((0 1)))))
		(theorem F sxdFirst ((C class)) #"sx_isNat C /\ sxt_decimal (natv C) -> sxt_digit (Tb0 (Tb1 (Tb0 u1))) (natv C) (natv (rd_value C))"
			(lets ((c 'anl) (n `(Lsyl natvNat ,c)))
				(nth-or 1 3 `(iand (orld ,refl) (iand anr (sxn_syl3 sxdDecimal ,n (Lsyl natvNat (Lsyl rd_valueTy ,c))
					(Lsyl (sxdSub ,(num 48)) (iand
						(iand ,c (Lsyl ws_ifT (mpbird (Lsyl (sxdLt ,(num 65)) ,c) (sylc sxdBelow65 ,n ,(snd 'anr)))))
						(sxn_syl3 sxdNotLt (La1i ,(nat 48)) ,n ,(fst 'anr))))))))))
		(theorem F sxdComm((A B class)) #"pNat A -> pNat B -> pAdd A B = pAdd B A" (proof (by lia)))
		(theorem F sxdMore((B N V class)) #"sx_isNat B -> sx_isNat N -> sx_isNat V -> pAdd (pMul (natv B) (natv N)) (natv V) = natv (rd_more B N V)"
			(lets ((b (fst 'anl)) (n (snd 'anl)) (v 'anr) (bn `(sylc nat_mulTy ,b ,n)))
				`(exp (exp ,(tr `(sylc pAddEq ,(sym `(sylc sxa_mulV ,b ,n)) ,refl)
					(to `(sylc sxdComm (Lsyl natvNat ,bn) (Lsyl natvNat ,v)) `(sylc sxa_addV ,v ,bn)))))))
))
