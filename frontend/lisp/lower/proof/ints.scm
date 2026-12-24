# Integers of the language as the numbers that the runtime computes with
(define-library (frontend lisp lower proof ints)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp source primitives) F) frontend/lisp/source/primitives:)
		(prefix (only (frontend lisp lower proof small) F) frontend/lisp/lower/proof/small:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/ints"))
		(import-unit F frontend/lisp/lower/proof/small:F)
		(import-unit F frontend/lisp/source/primitives:F)
		(define V 'xSetS)
		# the theorem THM, `a -> b -> .. -> c`, from proofs of a, b, .. in the context
		(define (by-all thm . ps) (fold (λ (t p) `(Lmpd ,p ,t)) `(La1i ,thm) ps))
		(define (diff z a b) (str "(pNat " a " /\\ pNat " b ") /\\ E. n (finiteNat n /\\ (" z " = lp_nat n /\\ " a " = pAdd " b " n \\/ " z " = lp_neg n /\\ " b " = pAdd " a " (ms n)))"))
		(theorem F lzDiffE ((Z A B class) (bound n set)) (str "lp_diff Z A B -> " (diff "Z" "A" "B")) 'Lid)
		(theorem F lzDiffI ((Z A B class) (bound n set)) (str (diff "Z" "A" "B") " -> lp_diff Z A B") 'Lid)

		# -- Sums

		(define five "((pNat A /\\ pNat B) /\\ ((pNat C /\\ pNat D) /\\ pNat N)) /\\ ")
		(define four "((pNat A /\\ pNat B) /\\ (pNat N /\\ pNat K)) /\\ ")
		(theorem F lzShiftNat ((A B C D N class)) (str five "(A = pAdd B N /\\ pAdd A D = pAdd C B) -> C = pAdd D N") (proof (by lia :cert ((0 1) (1 -1)))))
		(theorem F lzShiftNeg ((A B C D N class)) (str five "(B = pAdd A (ms N) /\\ pAdd A D = pAdd C B) -> D = pAdd C (ms N)") (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lzOnceNat ((A B N K class)) (str four "(A = pAdd B N /\\ A = pAdd B K) -> N = K") (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F lzOnceNeg ((A B N K class)) (str four "(B = pAdd A (ms N) /\\ B = pAdd A (ms K)) -> N = K") (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F lzOneSign ((A B N K class)) (str four "A = pAdd B N -> ~ B = pAdd A (ms K)") (proof (by lia :cert (lt ((0 -1))))))
		(theorem F lzGap ((A B K class)) #"((pNat A /\ pNat B) /\ pNat K) /\ pAdd (ms A) K = B -> B = pAdd A (ms K)" (proof (by lia :cert ((0 -1)))))

		(define (number p) `(Lsyl indNatCv ,p))
		(theorem F lzDiffShift ((Z A B C D class) (bound n set)) #"lp_diff Z A B /\ ((pNat C /\ pNat D) /\ pAdd A D = pAdd C B) -> lp_diff Z C D"
			(uses '(n) '(Lsyl anr (Lsyl (!! lzDiffE n) anl))
				(let ((facts (λ (e) `(iand (iand (Lsyl anl (Lsyl (!! lzDiffE n) ,(fst (up 2)))) (iand ,(fst (snd (up 2))) ,(number (fst 'anlr)))) (iand ,e ,(snd (snd (up 2))))))))
					`(Lsyl (!! lzDiffI n) (iand ,(fst (snd 'anl)) ,(ex '(n) `(iand ,(fst 'anr)
						,(split (snd 'anr)
							`(orld (iand ,(fst 'anr) (Lsyl lzShiftNat ,(facts (snd 'anr)))))
							`(orrd (iand ,(fst 'anr) (Lsyl lzShiftNeg ,(facts (snd 'anr)))))))))))))
		(theorem F pub lz_diffShift ((Z A B C D class)) #"lp_diff Z A B /\ ((pNat C /\ pNat D) /\ pAdd A D = pAdd C B) -> lp_diff Z C D" (named 'lzDiffShift))

		(theorem F lzDiffOnce ((Y Z A B class) (bound n k set)) #"lp_diff Y A B /\ lp_diff Z A B -> Y = Z"
			(uses '(n) '(Lsyl anr (Lsyl (!! lzDiffE n) anl)) (uses '(k) `(Lsyl anr (Lsyl (!! lzDiffE k) ,(snd 'anl)))
				(let* ((of (λ (i j) `(iand (Lsyl anl (Lsyl (!! lzDiffE n) ,(fst (up 4)))) (iand ,(number (fst (at 4 i))) ,(number (fst (at 4 j)))))))
						(nats (of 1 2))
						(facts (λ (a b) `(iand ,nats (iand ,a ,b)))) (y (at 4 3)) (z (at 4 4))
						(same (λ (cong thm) `(mEqTrd ,(fst y) (mEqTrd (Lsyl ,cong (Lsyl ,thm ,(facts (snd y) (snd z)))) (opsSym ,(fst z)))))))
					(split (snd 'anlr)
						(split (snd 'anlr) (same 'lzNatC 'lzOnceNat) `(sylc absurd (Lsyl lzOneSign (iand ,nats ,(snd y))) ,(snd z)))
						(split (snd 'anlr) `(sylc absurd (Lsyl lzOneSign (iand ,(of 2 1) ,(snd z))) ,(snd y)) (same 'lzNegC 'lzOnceNeg)))))))
		(theorem F pub lz_diffOnce ((Y Z A B class)) #"lp_diff Y A B /\ lp_diff Z A B -> Y = Z" (named 'lzDiffOnce))

		(theorem F lzLeE ((A B class) (bound k set)) #"word_le A B -> E. k (finiteNat k /\ pAdd A k = B)" 'Lid)
		(theorem F lzLtE ((A B class) (bound k set)) #"paLT A B -> E. k (finiteNat k /\ pAdd (ms A) k = B)" 'Lid)
		(theorem F lzDiffSome ((A B class) (bound z n set)) #"pNat A /\ pNat B -> E. z lp_diff z A B"
			(let ((some (λ (tag side) (put-as 'z `(xSetP ,(num tag) ,V)
						`(Lsyl (!! lzDiffI n) (iand ,(up 3) ,(ex '(n) `(iand ,(fst 'anlr) ,(side)))))))))
				(split '(sylc word_compare anl anr)
					(uses '(n) '(Lsyl (!! lzLeE n) anr) (some 8 (λ () `(orld (iand anr (opsSym ,(snd 'anlr)))))))
					(uses '(n) '(Lsyl (!! lzLtE n) anr) (some 9 (λ () `(orrd (iand anr (Lsyl lzGap (iand (iand ,(up 3) ,(number (fst 'anlr))) ,(snd 'anlr)))))))))))
		(theorem F pub lz_diffSome ((A B class) (bound z set)) #"pNat A /\ pNat B -> E. z lp_diff z A B" (named '(!! lzDiffSome z q1)))

		# -- The word of an integer

		(theorem F lzSmallRow ((Y V W class) (bound n m set))
			(flat #"paLT W u80000000 /\ (
				(V = lm_nil /\ W = Tb1 u2 \/ (V = lm_false /\ W = Tb1 (Tb0 (Tb1 u1)) \/ V = lp_true /\ W = Tb1 (Tb0 (Tb1 u2)))) \/
				E. n (pNat n /\ (
					(V = lm_prim n /\ W = pAdd (pMul u8 n) (Tb1 u1) \/ E. m ((V = lp_sym m /\ pr m n e. Y) /\ W = pAdd (pMul u8 n) u1)) \/
					paLT n u20000000 /\ (V = lp_nat n /\ W = pMul u2 n \/ V = lp_neg n /\ pAdd W (pMul u2 (ms n)) = u80000000)))) -> lz_small Y V W") 'Lid)
		(define two "(pNat S /\\ pNat N) /\\ ")
		(theorem F lzHighBelow ((S N class)) (str two "(S = pAdd u40000000 N /\\ paLT S (pAdd u40000000 u20000000)) -> paLT N u20000000") (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F lzLowBelow ((S N class)) (str two "(u40000000 = pAdd S (ms N) /\\ ~ paLT S u20000000) -> paLT N u20000000") (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F lzTwiceBelow ((R class)) #"pNat R /\ paLT R u40000000 -> paLT (pMul u2 R) u80000000" (proof (by lia :cert ((0 2)))))
		(theorem F lzWider ((N class)) #"pNat N /\ paLT N u20000000 -> paLT N u40000000" (proof (by lia :cert ((0 1)))))
		(theorem F lzLowWord ((S N class)) (str two "u40000000 = pAdd S (ms N) -> paLT S u40000000") (proof (by lia :cert ((0 -1)))))
		(theorem F lzLowTwice ((R S N class)) #"(pNat R /\ (pNat S /\ pNat N)) /\ (R = S /\ u40000000 = pAdd S (ms N)) -> pAdd (pMul u2 R) (pMul u2 (ms N)) = u80000000"
			(proof (by lia :cert ((0 2) (1 -2)))))
		(theorem F lzHighSum ((S N class)) (str two "S = pAdd u40000000 N -> pAdd (pMul u1 u40000000) N = S") (proof (by lia :cert ((0 -1)))))
		(theorem F lzRemI ((S M R class) (bound q set)) #"paLT R M /\ E. q (finiteNat q /\ pAdd (pMul q M) R = S) -> paRem S M R" 'Lid)
		(theorem F lzQuoC ((Q K S M R class)) #"Q = K -> (pAdd (pMul Q M) R = S <-> pAdd (pMul K M) R = S)" (proof (by congr)))
		(theorem F lzHighRem1 ((S N class) (bound q set)) (str two "(S = pAdd u40000000 N /\\ paLT N u40000000) -> paRem S u40000000 N")
			`(Lsyl (!! lzRemI q) (iand ,(snd 'anr) ,(put-as 'q (num 1)
				`(iand (Lsyl lit_fin (mpbird (Lsyl bNatCong anr) (La1i ,(bkM-nat 1))))
					(mpbird (Lsyl lzQuoC anr) (Lsyl lzHighSum (iand ,(fst 'anl) ,(fst (snd 'anl))))))))))
		(theorem F lzHighRem ((S N class)) (str two "(S = pAdd u40000000 N /\\ paLT N u40000000) -> paRem S u40000000 N") (named 'lzHighRem1))
		(theorem F lzRemLt ((S M R class)) #"paRem S M R -> paLT R M" 'anl)
		(theorem F lzTwiceC ((A B class)) #"A = B -> pMul u2 A = pMul u2 B" (proof (by congr)))
		(define in-range #"(~ paLT S u20000000 /\ paLT S (pAdd u40000000 u20000000))")
		(define M `(La1i ,(bkM-nat (expt 2 30))))
		(theorem F lzIntSmall ((Y V S R class) (bound n m set)) (str "lp_diff V S u40000000 /\\ (" in-range " /\\ (pNat R /\\ paRem S u40000000 R)) -> lz_small Y V (pMul u2 R)")
			(uses '(n) '(Lsyl anr (Lsyl (!! lzDiffE n) anl))
				(let* ((d (λ (p) `(Lsyl ,p ,(up 2)))) (s (d '(Lsyl anl (Lsyl anl (Lsyl (!! lzDiffE n) anl))))) (n (number (fst 'anlr))) (r (d (pth 'anr 'anr 'anl))) (rem (d (pth 'anr 'anr 'anr)))
						(least (d (pth 'anr 'anl 'anl))) (most (d (pth 'anr 'anl 'anr))) (two `(iand ,s ,n))
						(out (λ (below is) `(Lsyl (!! lzSmallRow n m) (iand (Lsyl lzTwiceBelow (iand ,r (Lsyl lzRemLt ,rem))) (orrd ,(ex '(n) `(iand ,n (orrd (iand ,below ,is))))))))))
					(split (snd 'anr)
						(let ((below `(Lsyl lzHighBelow (iand ,two (iand ,(snd 'anr) ,most)))))
							(out below `(orld (iand ,(fst 'anr) (Lsyl lzTwiceC
								,(by-all 'word_remUnique M r n rem `(Lsyl lzHighRem (iand ,two (iand ,(snd 'anr) (Lsyl lzWider (iand ,n ,below)))))))))))
						(out `(Lsyl lzLowBelow (iand ,two (iand ,(snd 'anr) ,least)))
							`(orrd (iand ,(fst 'anr) (Lsyl lzLowTwice (iand (iand ,r ,two) (iand
								,(by-all 'word_remUnique M r s rem (by-all 'word_remSmall M s `(Lsyl lzLowWord (iand ,two ,(snd 'anr)))))
								,(snd 'anr)))))))))))
		(theorem F pub lz_intSmall ((Y V S R class)) (str "lp_diff V S u40000000 /\\ (" in-range " /\\ (pNat R /\\ paRem S u40000000 R)) -> lz_small Y V (pMul u2 R)") (named 'lzIntSmall))
))
