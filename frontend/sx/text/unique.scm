# A text is at most 1 list of datums
(define-library (frontend sx text unique)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(prefix (only (logic nat peano ops summand) F) logic/nat/peano/ops/summand:)
		(prefix (only (frontend sx text rules) F) frontend/sx/text/rules:))
	(export F)
	(begin
		(define F (unit "frontend/sx/text/unique"))
		(import-unit F frontend/sx/text/rules:F)
		(import-unit F logic/nat/peano/ops/summand:F)

		# -- Octets and digits

		(theorem F sxuMid ((B C D class)) #"pNat B -> pNat C -> paLT C (ms B) -> paLT D (ms C) -> paLT B D -> paLT C C"
			(proof (by lia :cert ((2 1) (1 1) (0 1)))))
		(theorem F sxuApart ((B C D class) (Q wff) (nb #"pNat B") (l #"paLT B D")) #"pNat C -> paLT C (ms B) /\ paLT D (ms C) -> Q"
			'(exp @ sylc absurd (Lsyl ordIrrefl anl) @ Lmpd (La1i l) @ Lmpd (Lsyl anr anr) @ Lmpd (Lsyl anl anr) @ Lmpd anl (La1i (ax_mp nb sxuMid))))
		(theorem F sxuPred ((A class)) #"xSet A -> pNat (ms A) -> pNat A"
			`(exp @ !! opsUse a anl @ !! opsUse b (La1i successorExists) @ mpbid (Lsyl bNatCong ,(at 2 1)) @ Lsyl indNatCv @
				sylc finitePred anr @ sylc (!! natSet n) (mpbird (Lsyl bNatCong (Lsyl Tsuceq ,(at 2 1))) ,(snd (up 2))) (Lsyl mSuccBridge anr)))
		(theorem F sxuBelow ((G wff) (C B class) (nb #"pNat B") (hc #"G -> xSet C") (h #"G -> paLT C (ms B)")) #"G -> pNat C"
			'(sylc sxuPred hc @ Lsyl (!! eex d @ Lmpd (mpbird (Lsyl bNatCong anr) (La1i (pSuccNat nb))) @ Lmpd (Lsyl indNatCv anl) @
				Lsyl pAddNatL (mpbird (Lsyl (noteqd Teqeq1) anr) (La1i (ax_mp nb pPeano1)))) h))
		(define (is-nat n) `(mpbird (Lsyl bNatCong anr) (La1i ,(nat n))))
		(define (below e) `(sxuBelow ,(nat e) anl ,(snd 'anr)))
		(theorem F sxuLetterNat ((C class)) #"xSet C -> sxt_letter C -> pNat C"
			`(eord (eord (exp ,(below 122)) (exp ,(below 90))) (exp ,(is-nat 95))))
		(theorem F sxuDecimalNat ((C class)) #"xSet C -> sxt_decimal C -> pNat C" `(exp ,(below 57)))
		(theorem F sxuInnerNat ((C class)) #"xSet C -> sxt_inner C -> pNat C"
			(let ((is (λ (n) `(exp ,(is-nat n)))))
				`(eord (eord sxuLetterNat sxuDecimalNat) (eord (eord ,(is 42) ,(is 43)) (eord ,(is 45) (eord ,(is 62) ,(is 63)))))))
		(theorem F sxuCancel ((V W K class)) #"pNat V -> pNat W -> pNat K -> pAdd V K = pAdd W K -> V = W" (proof (by lia :cert ((0 1)))))
		(theorem F sxuNz0 ((C class)) #"pNat C -> paLT sxt_c0 (ms C) -> ~ C = mz" (proof (by lia :cert (gt ((0 1))))))
		(theorem F sxuNzA ((C class)) #"pNat C -> paLT sxt_cA (ms C) -> ~ pAdd C (Tb0 (Tb1 (Tb0 u1))) = mz" (proof (by lia)))
		(theorem F sxuNza ((C class)) #"pNat C -> paLT sxt_a (ms C) -> ~ pAdd C (Tb0 (Tb1 (Tb0 u1))) = mz" (proof (by lia)))
		# of S = V + K not 0, that V is a natural, and the only one
		(theorem F sxuPart ((G wff) (S V K class) (nk #"pNat K") (ns #"G -> pNat S") (nz #"G -> ~ S = mz") (e #"G -> S = pAdd V K")) #"G -> pNat V"
			'(Lmpd (mpbid (Lsyl bNatCong e) ns) @ Lmpd (La1i nk) @ Lsyl pAddNatL (mpbid (Lsyl (noteqd Teqeq1) e) nz)))
		(theorem F sxuParts ((G wff) (S V W K class) (nk #"pNat K") (ns #"G -> pNat S") (nz #"G -> ~ S = mz") (e #"G -> S = pAdd V K")
				(f #"G -> S = pAdd W K"))
			#"G -> V = W"
			'(Lmpd (sylc Teqtr3 e f) @ Lmpd (La1i nk) @ Lmpd (sxuPart nk ns nz f) @ Lsyl sxuCancel (sxuPart nk ns nz e)))

		# The cases of a digit by its base, and of a hexadecimal letter. K of a case, its proof and its depth behind G; for the
		# last 3 the proof is of the range and the sum
		(define (digits p k)
			(split '((name . decimal) . hex) p
				(λ (t p d)
					(if (eq? t 'hex) (split '(low . high) (snd p) (λ (t q e) (k t q (+ d e) (downs e (fst p))))) (k t (snd p) d (fst p))))))
		(define last-of '((decimal . 57) (low . 102) (high . 70)))
		(define (octet t hc p) `(sxuBelow ,(nat (cdr (assq t last-of))) ,hc ,(snd (fst p))))
		# for sxuPart and sxuParts: K, and that the sum is a natural and not 0
		(define (sum t hc p)
			(let ((c (octet t hc p)) (ten (λ (c) `(sylc pAddNat ,c (La1i ,(nat 10))))))
				(define (nz lemma) `(sylc ,lemma ,c ,(fst (fst p))))
				(case t
					((decimal) (list (nat 48) c (nz 'sxuNz0)))
					((low) (list (nat 97) (ten c) (nz 'sxuNza)))
					(else (list (nat 65) (ten c) (nz 'sxuNzA))))))
		(theorem F sxuDigitNat ((B C V class)) #"xSet C /\ sxt_digit B C V -> pNat V"
			(digits 'anr
				(λ (t p d b)
					(let ((hc (downs d 'anl)))
						(if (eq? t 'name) `(mpbird (Lsyl bNatCong ,(snd p)) (sylc sxuInnerNat ,hc ,(fst p)))
							`(sxuPart ,@(sum t hc p) ,(snd p)))))))
		(theorem F sxuDigitInner ((B C V class)) #"xSet C /\ sxt_digit B C V -> sxt_inner C"
			(digits 'anr
				(λ (t p d b)
					(define (widen e f)
						`(iand ,(fst (fst p))
							(Lmpd (La1i (mpbir (ax_mp ,(suc e) word_ltCongL) (mpbir (ax_mp ,(suc f) ordLtCongR) ,(lt (+ e 1) (+ f 1)))))
								(Lmpd ,(snd (fst p)) (Lsyl ordTrans ,(octet t (downs d 'anl) p))))))
					(case t
						((name) (fst p))
						((decimal) `(orld (orrd ,(fst p))))
						((low) `(orld (orld (orld (orld ,(widen 102 122))))))
						(else `(orld (orld (orld (orrd ,(widen 70 90))))))))))
		(define bases '((name = 256) (decimal or (= 10) (= 16)) (low = 16) (high = 16)))
		(define ranges '((decimal in 48 57) (low in 97 102) (high in 65 70)))
		(theorem F sxuDigitFun ((B C V W class)) #"(xSet C /\ sxt_digit B C V) /\ sxt_digit B C W -> V = W"
			(digits '(Lsyl anr anl)
				(λ (t p d b)
					(digits (downs d 'anr)
						(λ (u q e a)
							(lets ((p (downs e p)) (b (downs e b)) (hc (downs (+ d e) '(Lsyl anl anl))))
								(cond
									((and (eq? t 'name) (eq? u 'name)) (to (snd p) (snd q)))
									((eq? t u) `(sxuParts ,@(sum t hc p) ,(snd p) ,(snd q)))
									((or (eq? t 'name) (eq? u 'name)) (clash (cdr (assq t bases)) (cdr (assq u bases)) b a #false))
									(else (clash (cdr (assq t ranges)) (cdr (assq u ranges)) (fst p) (fst q) (octet t hc p))))))))))
))
