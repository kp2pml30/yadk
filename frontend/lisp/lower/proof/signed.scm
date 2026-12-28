# Sums of integers by the numbers and signs that the runtime has for them
(define-library (frontend lisp lower proof signed)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-add bkM-suc)
		(frontend sx baseline proof tac)
		(prefix (only (frontend lisp lower proof digittrim) F) frontend/lisp/lower/proof/digittrim:)
		(prefix (only (frontend lisp lower proof digitrest) F) frontend/lisp/lower/proof/digitrest:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/signed"))
		(import-unit F frontend/lisp/lower/proof/digittrim:F)
		(import-unit F frontend/lisp/lower/proof/digitrest:F)
		(define V 'xSetS)
		(define (nat n) `(La1i ,(bkM-nat n)))
		(define never `(La1i ,(ne 0 1)))

		# -- The parts

		(define parts-text #"P = mz /\ (A = N /\ B = mz) \/ P = u1 /\ (A = mz /\ B = ms N)")
		(def F lz_parts ((N P A B class)) wff parts-text)
		(define total-row #"((lz_parts A F a b /\ lz_parts B Q c d) /\ lp_diff X (pAdd (pAdd a c) T) (pAdd b d))")
		(def F lz_total ((X A F B Q T class) (dummy a b c d set)) wff (str "E. a E. b E. c E. d " total-row))
		(theorem F lzTotalE ((X A F B Q T class) (bound a b c d set)) (str "lz_total X A F B Q T -> E. a E. b E. c E. d " total-row) 'Lid)
		(theorem F lzPartsLow ((N P A B class)) #"lz_parts N P A B /\ P = mz -> A = N /\ B = mz"
			(split 'anl (snd 'anr) `(sylc absurd ,never (mEqTrd (opsSym ,(snd (up 1))) ,(fst 'anr)))))
		(theorem F lzPartsHigh ((N P A B class)) #"lz_parts N P A B /\ P = u1 -> A = mz /\ B = ms N"
			(split 'anl `(sylc absurd ,never (mEqTrd (opsSym ,(fst 'anr)) ,(snd (up 1)))) (snd 'anr)))

		# -- Bits that differ

		(def F lz_differs ((F Q R class)) wff #"((F = mz /\ Q = mz) /\ R = mz \/ (F = u1 /\ Q = u1) /\ R = mz) \/ ((F = mz /\ Q = u1) /\ R = u1 \/ (F = u1 /\ Q = mz) /\ R = u1)")
		# of the 4 cases, each with F, Q and R as facts
		(define (each p same0 same1 up down) (split p (split 'anr same0 same1) (split 'anr up down)))
		(define case-f (pth 'anr 'anl 'anl))
		(define case-q (pth 'anr 'anl 'anr))
		(define case-r (snd 'anr))
		(theorem F lzXorAll ((F Q R A B C class)) #"(F = A /\ Q = B) /\ R = C -> (abp_isXor u40 F Q R <-> abp_isXor u40 A B C)" (proof (by congr)))
		(theorem F lzDiffersXor ((F Q R class) (bound i set)) "lz_differs F Q R -> abp_isXor u40 F Q R"
			(let*
				((known (λ (p) `(mpbird (Lsyl lzXorAll anr) ,p))) (same (known `(La1i (ax_mp mEqId (!! lzXorZero i)))))
					(turned (λ (b x) (known `(La1i (ax_mp (iani
						(iani (iani ,(bkM-nat b) ,(bkM-nat x)) (Teqtr (Teqtr (Tsuceq ,(bkM-add b x)) ,(bkM-suc 1)) (Teqcom abp_pow1)))
						(iani (iani ,(bkM-nat 1) (Teqtr ,(bkM-suc 1) (Teqcom abp_pow1))) ,(bkM-nat 1))) (!! lzXorLow i)))))))
				(each 'Lid same (turned 1 0) (turned 0 1) same)))
		(theorem F pub lz_differsXor ((F Q R class)) "lz_differs F Q R -> abp_isXor u40 F Q R" (named '(!! lzDiffersXor q1)))
		(theorem F lzDiffersNat ((F Q R class)) #"lz_differs F Q R -> (pNat F /\ pNat Q) /\ pNat R"
			(let*
				((is (λ (p n) `(mpbird (Lsyl bNatCong ,p) ,(nat n)))) (all (λ (f q r) `(iand (iand ,(is case-f f) ,(is case-q q)) ,(is case-r r)))))
				(each 'Lid (all 0 0 0) (all 1 1 0) (all 0 1 1) (all 1 0 1))))
		(theorem F lzDiffersLow ((F Q R class)) #"lz_differs F Q R /\ F = mz -> R = Q"
			(let ((same (to case-r case-q)) (no `(sylc absurd ,never (mEqTrd (opsSym ,(snd (up 2))) ,case-f)))) (each 'anl same no same no)))
		(theorem F lzDiffersHigh ((F Q R class)) #"lz_differs F Q R /\ F = u1 -> pAdd R Q = u1"
			(let ((is (λ (r q) `(mEqTrd (sylc pAddEq ,case-r ,case-q) (La1i ,(bkM-add r q))))) (no `(sylc absurd ,never (mEqTrd (opsSym ,case-f) ,(snd (up 2)))))) (each 'anl no (is 0 1) no (is 1 0))))

		# -- The integer of a difference

		(theorem F lzDiffNat ((X S D V class) (bound n set)) #"(lp_diff X S D /\ pNat V) /\ S = pAdd D V -> X = lp_nat V"
			(let ((is `(opsSym ,(snd 'anr))))
				`(Lsyl lz_diffOnce (iand ,(fst 'anl) (!! opsUseNat n ,(snd 'anl)
					(Lsyl (!! lzDiffI n) (iand (Lsyl anl (Lsyl (!! lzDiffE n) ,(fst (fst (up 1))))) ,(ex '(n) `(iand ,(fst 'anr) (orld (iand (Lsyl lzNatC ,is) (mEqTrd ,(snd (up 1)) (Lsyl Taddeq2 ,is)))))))))))))
		(theorem F lzDiffNeg ((X S D V class) (bound n set)) #"(lp_diff X S D /\ pNat V) /\ D = pAdd S (ms V) -> X = lp_neg V"
			(let ((is `(opsSym ,(snd 'anr))))
				`(Lsyl lz_diffOnce (iand ,(fst 'anl) (!! opsUseNat n ,(snd 'anl)
					(Lsyl (!! lzDiffI n) (iand (Lsyl anl (Lsyl (!! lzDiffE n) ,(fst (fst (up 1))))) ,(ex '(n) `(iand ,(fst 'anr) (orrd (iand (Lsyl lzNegC ,is) (mEqTrd ,(snd (up 1)) (Lsyl Taddeq2 (Lsyl Tsuceq ,is))))))))))))))

		# -- The 6 ways of a sum, by the signs F and Q and whether the difference is below 0. A certificate has the parts, the bits, the sum

		(define nats #"((pNat A /\ pNat B) /\ (pNat V /\ (pNat J /\ pNat T))) /\ ")
		(define (parts f q)
			(str (if (= f 0) #"((a = A /\ b = mz) /\ " #"((a = mz /\ b = ms A) /\ ") (if (= q 0) #"(c = B /\ d = mz))" #"(c = mz /\ d = ms B))")))
		(define (bits f) (if (= f 0) "J = T" "pAdd J T = u1"))
		(define plain "V = pAdd (pAdd A B) J")
		(define over "pAdd V (ms B) = pAdd A J")
		(define under "pAdd V (pAdd A J) = B")
		(define natural "pAdd (pAdd a c) T = pAdd (pAdd b d) V")
		(define negative "pAdd b d = pAdd (pAdd (pAdd a c) T) (ms V)")
		(define (way f q sum goal) (str nats "((" (parts f q) #" /\ " (bits f) #") /\ " sum ") -> " goal))
		(theorem F lzWay00 ((A B V J T class) (a b c d set)) (way 0 0 plain natural) (proof (by lia :cert ((0 1) (1 -1) (2 1) (3 -1) (4 -1) (5 -1)))))
		(theorem F lzWay11 ((A B V J T class) (a b c d set)) (way 1 1 plain negative) (proof (by lia :cert ((0 -1) (1 1) (2 -1) (3 1) (4 -1) (5 -1)))))
		(theorem F lzWay01 ((A B V J T class) (a b c d set)) (way 0 1 over natural) (proof (by lia :cert ((0 1) (1 -1) (2 1) (3 -1) (4 -1) (5 -1)))))
		(theorem F lzWay10 ((A B V J T class) (a b c d set)) (way 1 0 over negative) (proof (by lia :cert ((0 -1) (1 1) (2 -1) (3 1) (4 -1) (5 -1)))))
		(theorem F lzWay01u ((A B V J T class) (a b c d set)) (way 0 1 under negative) (proof (by lia :cert ((0 -1) (1 1) (2 -1) (3 1) (4 1) (5 -1)))))
		(theorem F lzWay10u ((A B V J T class) (a b c d set)) (way 1 0 under natural) (proof (by lia :cert ((0 1) (1 -1) (2 1) (3 -1) (4 1) (5 -1)))))

		(define sum-text (str #"((((pNat A /\ pNat B) /\ pNat V) /\ (lz_differs F Q R /\ lz_differs F T J)) /\ lz_total X A F B Q T) /\ lz_sumIs N R F A B J M G V -> lz_signs X V G"))
		(theorem F lzSumSigns ((X N R F Q T A B J M G V class) (bound a b c d n set)) sum-text
			(let*
				# depth 1 has the parts, 2 and 3 the case of F and Q, then those of the sum
				((g (λ (d . path) (apply pth (cons (up d) path)))) (row (λ (d) (at d 1))) (bit (λ (d . path) (apply pth (cons (at d 3) path))))
					(differ (λ (d) (g d 'anl 'anl 'anr 'anr)))
					(way (λ (d f q thm sum neg? sign)
						(let*
							((part (λ (n path) `(Lsyl ,(if (= n 0) 'lzPartsLow 'lzPartsHigh) (iand ,(pth (row d) 'anl path) ,(bit d 'anl (if (eq? path 'anl) 'anl 'anr))))))
								(nats (λ () `(Lsyl lzDiffersNat ,(differ d)))) (v (g d 'anl 'anl 'anl 'anr))
								(eq `(Lsyl ,thm (iand (iand ,(g d 'anl 'anl 'anl 'anl) (iand ,v (iand ,(snd (nats)) ,(pth (nats) 'anl 'anr))))
									(iand (iand (iand ,(part f 'anl) ,(part q 'anr)) (Lsyl ,(if (= f 0) 'lzDiffersLow 'lzDiffersHigh) (iand ,(differ d) ,(bit d 'anl 'anl)))) ,sum)))))
							`(,(if neg? 'orrd 'orld) (iand ,sign (Lsyl (!! ,(if neg? 'lzDiffNeg 'lzDiffNat) n) (iand (iand ,(snd (row d)) ,v) ,eq)))))))
					# the sum of 2 equal signs, and that of others; the wrong one of the 2 is absurd by the bit R
					(no (λ (d r p) (let ((is `(mEqTrd (opsSym ,(if (= r 0) (bit d 'anr) p)) ,(if (= r 0) p (bit d 'anr))))) `(sylc absurd ,never ,is))))
					(same (λ (f neg? thm) (split (g 3 'anr)
						(way 4 f f thm (pth 'anr 'anr 'anr) neg? `(mEqTrd ,(pth 'anr 'anr 'anl 'anr) ,(bit 4 'anl 'anl))) (no 4 0 (fst 'anr)))))
					(others (λ (f thm thm-under)
						(split (g 3 'anr) (no 4 1 (fst 'anr))
							(split (pth 'anr 'anr 'anr)
								(way 5 f (- 1 f) thm (snd 'anr) (= f 1) `(mEqTrd ,(fst 'anr) ,(bit 5 'anl 'anl)))
								(split (fst 'anr)
									(if (= f 0) (way 6 0 1 thm-under (snd 'anlr) #true (snd 'anr)) `(sylc absurd ,never (mEqTrd (opsSym ,(fst 'anr)) ,(bit 6 'anl 'anl))))
									(if (= f 1) (way 6 1 0 thm-under (snd 'anlr) #false (snd 'anr)) `(sylc absurd ,never (mEqTrd (opsSym ,(bit 6 'anl 'anl)) ,(fst 'anr))))))))))
				(uses '(a b c d) `(Lsyl (!! lzTotalE a b c d) ,(snd 'anl))
					(split (g 1 'anl 'anl 'anr 'anl)
						(split 'anr (same 0 #false 'lzWay00) (same 1 #true 'lzWay11))
						(split 'anr (others 0 'lzWay01 'lzWay01u) (others 1 'lzWay10 'lzWay10u))))))
		(theorem F pub lz_sumSigns ((X N R F Q T A B J M G V class)) sum-text (named '(!! lzSumSigns q1 q2 q3 q4 q5)))
))
