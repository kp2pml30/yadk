# The rows of the dialect for 2 integers, from the numbers that the runtime holds
(define-library (frontend lisp lower proof sums)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-add)
		(frontend sx baseline proof tac)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp lower proof ops) at-all)
		(prefix (only (frontend lisp lower proof truth) F) frontend/lisp/lower/proof/truth:)
		(prefix (only (frontend lisp lower proof ints) F) frontend/lisp/lower/proof/ints:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/sums"))
		(import-unit F frontend/lisp/lower/proof/truth:F)
		(import-unit F frontend/lisp/lower/proof/ints:F)
		(define V 'xSetS)
		(define half (num (expt 2 29)))

		(theorem F lzNatOnce ((Z class) (n k set)) #"Z = lp_nat n /\ Z = lp_nat k -> n = k" '(:steps (by decide)))
		(theorem F lzNegSame ((Z class) (n k set)) #"Z = lp_neg n /\ Z = lp_neg k -> n = k" '(:steps (by decide)))
		(theorem F lzSignSame ((Z class) (n k set) (Q wff)) #"Z = lp_nat n /\ Z = lp_neg k -> Q" '(:steps (by decide)))
		(define four "((pNat A /\\ pNat B) /\\ (pNat C /\\ pNat D)) /\\ (pNat N /\\ N = K) /\\ ")
		(theorem F lzCrossNat ((A B C D N K class)) (str four "(A = pAdd B N /\\ C = pAdd D K) -> pAdd A D = pAdd C B") (proof (by lia :cert ((2 -1) (1 1) (0 1)))))
		(theorem F lzCrossNeg ((A B C D N K class)) (str four "(B = pAdd A (ms N) /\\ D = pAdd C (ms K)) -> pAdd A D = pAdd C B") (proof (by lia :cert ((2 1) (1 -1) (0 -1)))))
		(theorem F lzDiffCross ((Z A B C D class) (bound n k set)) #"lp_diff Z A B /\ lp_diff Z C D -> pAdd A D = pAdd C B"
			(uses '(n) '(Lsyl anr (Lsyl (!! lzDiffE n) anl)) (uses '(k) `(Lsyl anr (Lsyl (!! lzDiffE k) ,(snd 'anl)))
				(let*
					((nats (λ (d) `(iand (Lsyl anl (Lsyl (!! lzDiffE n) ,(fst (up d)))) (Lsyl anl (Lsyl (!! lzDiffE k) ,(snd (up d)))))))
						(y (at 4 3)) (z (at 4 4))
						(same (λ (thm eq) `(Lsyl ,thm (iand (iand ,(nats 4) (iand (Lsyl indNatCv ,(fst (at 4 1))) (Lsyl ,eq (iand ,(fst y) ,(fst z))))) (iand ,(snd y) ,(snd z)))))))
					(split (snd 'anlr)
						(split (snd 'anlr) (same 'lzCrossNat 'lzNatOnce) `(Lsyl lzSignSame (iand ,(fst y) ,(fst z))))
						(split (snd 'anlr) `(Lsyl lzSignSame (iand ,(fst z) ,(fst y))) (same 'lzCrossNeg 'lzNegSame)))))))
		(theorem F pub lz_diffCross ((Z A B C D class)) #"lp_diff Z A B /\ lp_diff Z C D -> pAdd A D = pAdd C B" (named 'lzDiffCross))
		(theorem F lzDiffNats ((Z A B class)) #"lp_diff Z A B -> pNat A /\ pNat B" (named '(Lsyl anl (!! lzDiffE q1))))

		# -- A row with the numbers

		(def F local lzArithIn ((N A B V P Q R S class)) wff
			(flat #"(lp_diff A P Q /\ lp_diff B R S) /\ (
				N = lp_add /\ lp_diff V (pAdd P R) (pAdd Q S) \/
				N = lp_sub /\ lp_diff V (pAdd P S) (pAdd Q R) \/
				N = lp_mul /\ lp_diff V (pAdd (pMul P R) (pMul Q S)) (pAdd (pMul P S) (pMul Q R)) \/
				N = lp_equal /\ lp_says V (A = B) \/
				N = lp_less /\ lp_says V (paLT (pAdd P S) (pAdd Q R)))"))
		(theorem F lzArithInC ((N A B V P Q R S a b c d class)) #"a = P /\ (b = Q /\ (c = R /\ d = S)) -> (lzArithIn N A B V a b c d <-> lzArithIn N A B V P Q R S)"
			(proof (by congr)))
		(theorem F lzArithI ((N A B V class) (bound a b c d set)) #"lzArithIn N A B V a b c d -> lp_arith N A B V" (named `(orld ,(ex '(a b c d) 'Lid))))
		(theorem F lzArithAt ((N A B V H class) (x y set) (bound a b c d set) (hH #"xSet H")) #"lzArithIn N A B V x H y H -> lp_arith N A B V"
			(wits `((a ,V) (b hH) (c ,V) (d hH)) `(Lsyl (!! lzArithI a b c d) (mpbird ,(at-all 4 'lzArithInC 1 2 3 4) ,(up 4)))))
		(define ints "(lp_diff A x u20000000 /\\ lp_diff B y u20000000) /\\ ")
		(define (row i p) (named `(Lsyl (lzArithAt ,half) (iand anl ,(dis i 5 `(iand ,refl ,p))))))
		(define (nats side) `(Lsyl lzDiffNats ,(side 'anl)))
		(theorem F lzDiffTo ((Z A B D class)) #"B = D -> (lp_diff Z A B <-> lp_diff Z A D)" (proof (by congr)))
		(theorem F pub lz_addRow ((A B V class) (x y set)) (str ints "lp_diff V (pAdd x y) u40000000 -> lp_arith lp_add A B V")
			(row 0 `(mpbird (La1i (ax_mp ,(bkM-add (expt 2 29) (expt 2 29)) lzDiffTo)) anr)))
		(theorem F lzSubSum ((X Y S class)) #"((pNat X /\ pNat Y) /\ pNat S) /\ pAdd S Y = pAdd X u40000000 -> pAdd S (pAdd u20000000 Y) = pAdd (pAdd X u20000000) u40000000"
			(proof (by lia :cert ((0 1)))))
		(theorem F lzSubNats ((X Y class)) #"pNat X /\ pNat Y -> pNat (pAdd X u20000000) /\ pNat (pAdd u20000000 Y)" (proof (by lia)))
		(define two `(iand ,(fst (nats fst)) ,(fst (nats snd))))
		(theorem F pub lz_subRow ((A B V class) (x y s set)) (str ints "(lp_diff V s u40000000 /\\ pAdd s y = pAdd x u40000000) -> lp_arith lp_sub A B V")
			(row 1 `(Lsyl lz_diffShift (iand ,(fst 'anr) (iand (Lsyl lzSubNats ,two)
				(Lsyl lzSubSum (iand (iand ,two (Lsyl anl (Lsyl lzDiffNats ,(fst 'anr)))) ,(snd 'anr))))))))
		(theorem F lzMulSum ((X Y S P class))
			#"((pNat X /\ pNat Y) /\ (pNat S /\ pNat P)) /\ pAdd S (pMul u20000000 (pAdd X Y)) = pAdd P (pAdd u400000000000000 u40000000) -> pAdd S (pAdd (pMul X u20000000) (pMul u20000000 Y)) = pAdd (pAdd P (pMul u20000000 u20000000)) u40000000"
			(proof (by lia :cert ((0 1)))))
		(define half-nat `(La1i ,(bkM-nat (expt 2 29))))
		(theorem F pub lz_mulRow ((A B V class) (x y s set))
			(str ints "(lp_diff V s u40000000 /\\ pAdd s (pMul u20000000 (pAdd x y)) = pAdd (pMul x y) (pAdd u400000000000000 u40000000)) -> lp_arith lp_mul A B V")
			(let* ((times (λ (p q) `(sylc pMulNat ,p ,q))) (p-nat (times (fst (nats fst)) (fst (nats snd)))))
				(row 2 `(Lsyl lz_diffShift (iand ,(fst 'anr) (iand
					(iand (sylc pAddNat ,p-nat ,(times half-nat half-nat)) (sylc pAddNat ,(times (fst (nats fst)) half-nat) ,(times half-nat (fst (nats snd)))))
					(Lsyl lzMulSum (iand (iand ,two (iand (Lsyl anl (Lsyl lzDiffNats ,(fst 'anr))) ,p-nat)) ,(snd 'anr)))))))))
		(theorem F lzSaysC ((V class) (A B wff)) #"(A <-> B) -> (lp_says V A <-> lp_says V B)" '(oreqd (aneqd (La1i Lbiid) Lid) (aneqd (La1i Lbiid) (noteqd Lid))))
		(theorem F lzEvenSum ((X Y H class)) #"((pNat X /\ pNat Y) /\ pNat H) /\ pAdd X H = pAdd Y H -> X = Y" (proof (by lia :cert ((0 1)))))
		(theorem F lzDiffFrom ((Z A B C class)) #"A = C -> (lp_diff Z A B <-> lp_diff Z C B)" (proof (by congr)))
		(theorem F lzDiffOf ((Y Z A B class)) #"Y = Z -> (lp_diff Y A B <-> lp_diff Z A B)" (proof (by congr)))
		(theorem F lzEqualSame((A B class) (x y set)) #"lp_diff A x u20000000 /\ lp_diff B y u20000000 -> (x = y <-> A = B)"
			`(ibid
				(exp (Lsyl lz_diffOnce (iand ,(fst 'anl) (mpbird (Lsyl lzDiffFrom anr) ,(snd 'anl)))))
				(exp (Lsyl lzEvenSum (iand (iand ,two (La1i ,(bkM-nat (expt 2 29)))) (Lsyl lz_diffCross (iand ,(fst 'anl) (mpbird (Lsyl lzDiffOf anr) ,(snd 'anl)))))))))
		(theorem F pub lz_equalRow ((A B V class) (x y set)) (str ints "lp_says V (x = y) -> lp_arith lp_equal A B V")
			(row 3 '(mpbid (Lsyl lzSaysC (Lsyl lzEqualSame anl)) anr)))
		(theorem F lzLessUp ((X Y class)) #"(pNat X /\ pNat Y) /\ paLT X Y -> paLT (pAdd X u20000000) (pAdd u20000000 Y)" (proof (by lia :cert ((0 1)))))
		(theorem F lzLessDown ((X Y class)) #"(pNat X /\ pNat Y) /\ paLT (pAdd X u20000000) (pAdd u20000000 Y) -> paLT X Y" (proof (by lia :cert ((0 1)))))
		(theorem F lzLessSame ((X Y class)) #"pNat X /\ pNat Y -> (paLT X Y <-> paLT (pAdd X u20000000) (pAdd u20000000 Y))" '(ibid (exp lzLessUp) (exp lzLessDown)))
		(theorem F pub lz_lessRow ((A B V class) (x y set)) (str ints "lp_says V (paLT x y) -> lp_arith lp_less A B V")
			(row 4 `(mpbid (Lsyl lzSaysC (Lsyl lzLessSame ,two)) anr)))

		# -- Quotient and remainder

		(define nat0 `(La1i ,(bkM-nat 0)))
		(def F local lzDividesIn ((Q R X Y A B M N O S T class)) wff
			(flat #"((lp_diff X A B /\ (A = mz \/ B = mz)) /\ (A = pAdd (pMul M N) S /\ B = pAdd (pMul M O) T)) /\
				(((paLT S M /\ paLT T M) /\ lp_diff R S T) /\ (lp_diff Y M mz /\ lp_diff Q N O \/ lp_diff Y mz M /\ lp_diff Q O N))"))
		(theorem F lzDividesInC ((Q R X Y A B M N O S T a b m p q r s class))
			(flat #"a = A /\ (b = B /\ (m = M /\ (p = N /\ (q = O /\ (r = S /\ s = T))))) ->
				(lzDividesIn Q R X Y a b m p q r s <-> lzDividesIn Q R X Y A B M N O S T)") (proof (by congr)))
		(theorem F lzDividesI ((Q R X Y class) (bound a b m p q r s set)) #"lzDividesIn Q R X Y a b m p q r s -> lp_divides Q R X Y" (ex '(a b m p q r s) 'Lid))
		(theorem F lzDividesE ((Q R X Y class) (bound a b m p q r s set))
			#"lp_divides Q R X Y -> E. a E. b E. m E. p E. q E. r E. s lzDividesIn Q R X Y a b m p q r s" 'Lid)
		(theorem F lzDividesAt ((Q R X Y M class) (x n o set) (bound a b m p q r s set) (hM #"xSet M"))
			#"lzDividesIn Q R X Y x mz M n mz o mz -> lp_divides Q R X Y"
			(wits `((a ,V) (b ,(num 0)) (m hM) (p ,V) (q ,(num 0)) (r ,V) (s ,(num 0)))
				`(Lsyl (!! lzDividesI a b m p q r s) (mpbird ,(at-all 7 'lzDividesInC 1 2 3 4 5 6 7) ,(up 7)))))
		(theorem F lzDividesBelow ((Q R X Y M class) (x n o set) (bound a b m p q r s set) (hM #"xSet M"))
			#"lzDividesIn Q R X Y mz x M mz n mz o -> lp_divides Q R X Y"
			(wits `((a ,(num 0)) (b ,V) (m hM) (p ,(num 0)) (q ,V) (r ,(num 0)) (s ,V))
				`(Lsyl (!! lzDividesI a b m p q r s) (mpbird ,(at-all 7 'lzDividesInC 1 2 3 4 5 6 7) ,(up 7)))))
		(theorem F lzZeroAdd ((N class)) #"pNat N -> N = pAdd mz N" (proof (by lia)))
		(theorem F lzNatIs1 ((A class) (n set) (bound k set)) #"A = n /\ finiteNat n -> lp_diff (lp_nat n) A mz"
			(let ((nat `(Lsyl indNatCv ,(snd 'anl))))
				(wits `((k ,V))
					`(Lsyl (!! lzDiffI k) (iand (iand (mpbird (Lsyl bNatCong ,(fst 'anl)) ,nat) ,nat0)
						,(ex '(k) `(iand (Lsyl lit_fin (mpbird (Lsyl bNatCong anr) ,nat)) (orld (iand (opsSym (Lsyl lzNatC anr))
							(mEqTrd (mEqTrd ,(fst 'anl) (opsSym anr)) (Lsyl lzZeroAdd (mpbird (Lsyl bNatCong anr) ,nat))))))))))))
		(theorem F lzNatIs ((A class) (n set)) #"A = n /\ finiteNat n -> lp_diff (lp_nat n) A mz" (named 'lzNatIs1))
		(theorem F lzEitherC ((N A B V R r class))
			#"r = R -> (N = lp_quotient /\ lp_divides V r A B \/ N = lp_remainder /\ lp_divides r V A B <-> N = lp_quotient /\ lp_divides V R A B \/ N = lp_remainder /\ lp_divides R V A B)"
			(proof (by congr)))
		(theorem F lzZeroRest ((M class)) #"pNat M -> mz = pAdd (pMul M mz) mz" (proof (by lia)))
		(theorem F lzSomeRest ((M R class)) #"(pNat M /\ pNat R) /\ paLT R M -> paLT mz M" (proof (by lia :cert ((0 1)))))
		(def F lz_signed ((C V N class)) wff #"C = mz /\ lp_diff V N mz \/ C = u1 /\ lp_diff V mz N")
		(def F lz_differ ((C E O class)) wff #"C = mz /\ O = E \/ C = u1 /\ (E = mz /\ O = u1 \/ E = u1 /\ O = mz)")
		(theorem F lzSigned0 ((C V N class)) #"lz_signed C V N /\ C = mz -> lp_diff V N mz"
			(split 'anl (snd 'anr) `(sylc absurd (La1i ,(ne 1 0)) (mEqTrd (opsSym ,(fst 'anr)) ,(snd 'anl)))))
		(theorem F lzSigned1 ((C V N class)) #"lz_signed C V N /\ C = u1 -> lp_diff V mz N"
			(split 'anl `(sylc absurd (La1i ,(ne 1 0)) (mEqTrd (opsSym ,(snd 'anl)) ,(fst 'anr))) (snd 'anr)))
		(theorem F lzSignedI ((C V N class)) #"C = mz /\ lp_diff V N mz \/ C = u1 /\ lp_diff V mz N -> lz_signed C V N" 'Lid)
		(theorem F pub lz_signedSome ((C N class) (bound v set)) #"(C = mz \/ C = u1) /\ pNat N -> E. v lz_signed C v N"
			(split 'anl
				(map-ex '(v) `(Lsyl (!! lz_diffSome v) (iand ,(snd 'anl) ,nat0)) '(Lsyl lzSignedI (orld (iand anlr anr))))
				(map-ex '(v) `(Lsyl (!! lz_diffSome v) (iand ,nat0 ,(snd 'anl))) '(Lsyl lzSignedI (orrd (iand anlr anr))))))
		(define cut #"((pNat m /\ (pNat q /\ pNat r)) /\ (a = pAdd (pMul m q) r /\ paLT r m))")
		(define cut-rest `(Lsyl lzZeroRest ,(pth 'anr 'anl 'anl)))
		(define cut-less (pth 'anr 'anr 'anr))
		(define cut-some `(Lsyl lzSomeRest (iand (iand ,(pth 'anr 'anl 'anl) ,(pth 'anr 'anl 'anr 'anr)) ,cut-less)))
		(theorem F lzDivideUp ((Q R A B class) (a m q r set))
			(str #"((lp_diff A a mz /\ lp_diff R r mz) /\ (lp_diff B m mz /\ lp_diff Q q mz \/ lp_diff B mz m /\ lp_diff Q mz q)) /\ " cut " -> lp_divides Q R A B")
			(named `(Lsyl (lzDividesAt ,V) (iand
				(iand (iand ,(pth 'anl 'anl 'anl) (orrd ,refl)) (iand ,(pth 'anr 'anr 'anl) ,cut-rest))
				(iand (iand (iand ,cut-less ,cut-some) ,(pth 'anl 'anl 'anr)) ,(snd 'anl))))))
		(theorem F lzDivideDown ((Q R A B class) (a m q r set))
			(str #"((lp_diff A mz a /\ lp_diff R mz r) /\ (lp_diff B m mz /\ lp_diff Q mz q \/ lp_diff B mz m /\ lp_diff Q q mz)) /\ " cut " -> lp_divides Q R A B")
			(named `(Lsyl (lzDividesBelow ,V) (iand
				(iand (iand ,(pth 'anl 'anl 'anl) (orld ,refl)) (iand ,cut-rest ,(pth 'anr 'anr 'anl)))
				(iand (iand (iand ,cut-some ,cut-less) ,(pth 'anl 'anl 'anr)) ,(snd 'anl))))))
		(define divide (str #"((lz_signed c A a /\ lz_signed e B m) /\ (lz_differ c e o /\ (lz_signed o Q q /\ lz_signed c R r))) /\ " cut))
		(theorem F lzDivideSigned ((Q R A B c e o class) (a m q r set)) (str divide " -> lp_divides Q R A B")
			(let*
				((of (λ (d . path) (apply pth (cons (up d) path)))) (a-is (λ (d) (of d 'anl 'anl 'anl))) (b-is (λ (d) (of d 'anl 'anl 'anr))) (q-is (λ (d) (of d 'anl 'anr 'anr 'anl))) (r-is (λ (d) (of d 'anl 'anr 'anr 'anr)))
					(by (λ (n p eq) `(Lsyl ,(if (= n 0) 'lzSigned0 'lzSigned1) (iand ,p ,eq))))
					# with the signs C, E and O, proved by the last 3
					(case (λ (c e o c-is e-is o-is)
						`(Lsyl ,(if (= c 0) 'lzDivideUp 'lzDivideDown) (iand (iand (iand ,(by c (a-is 2) c-is) ,(by c (r-is 2) c-is))
							(,(if (= e 0) 'orld 'orrd) (iand ,(by e (b-is 2) e-is) ,(by o (q-is 2) o-is)))) ,(of 2 'anr))))))
				(split (pth 'anl 'anr 'anl)
					(split (of 1 'anl 'anl 'anr)
						(case 0 0 0 (fst 'anlr) (fst 'anr) `(mEqTrd ,(snd 'anlr) ,(fst 'anr)))
						(case 0 1 1 (fst 'anlr) (fst 'anr) `(mEqTrd ,(snd 'anlr) ,(fst 'anr))))
					(split (snd 'anr)
						(case 1 0 1 (fst 'anlr) (fst 'anr) (snd 'anr))
						(case 1 1 0 (fst 'anlr) (fst 'anr) (snd 'anr))))))
		(theorem F lzArithDivides ((N A B V R class) (bound r set) (h #"xSet R"))
			#"N = lp_quotient /\ lp_divides V R A B \/ N = lp_remainder /\ lp_divides R V A B -> lp_arith N A B V"
			(named `(orrd ,(put-as 'r 'h '(mpbird (Lsyl lzEitherC anr) anl)))))
		(theorem F pub lz_divideRow ((Q R A B c e o class) (a m q r set) (hQ #"xSet Q") (hR #"xSet R"))
			(str divide " -> lp_arith lp_quotient A B Q /\\ lp_arith lp_remainder A B R")
			(named `(iand (Lsyl (lzArithDivides hR) (orld (iand ,refl lzDivideSigned))) (Lsyl (lzArithDivides hQ) (orrd (iand ,refl lzDivideSigned))))))
		(theorem F lzSignedUp ((Q S class)) #"(pNat Q /\ pNat S) /\ S = pAdd u40000000 Q -> pAdd Q u40000000 = pAdd S mz" (proof (by lia :cert ((0 -1)))))
		(theorem F lzSignedDown ((Q S class)) #"(pNat Q /\ pNat S) /\ pAdd S Q = u40000000 -> pAdd mz u40000000 = pAdd S Q" (proof (by lia :cert ((0 -1)))))
		(theorem F pub lz_signedShift ((C V Q S class))
			#"lz_signed C V Q /\ ((pNat Q /\ pNat S) /\ (C = mz /\ S = pAdd u40000000 Q \/ C = u1 /\ pAdd S Q = u40000000)) -> lp_diff V S u40000000"
			(let* ((nats (pth (up 1) 'anr 'anl)) (to (λ (sign eq) `(Lsyl lz_diffShift (iand (Lsyl ,sign (iand ,(fst 'anl) ,(fst 'anr)))
						(iand (iand ,(snd nats) (La1i ,(bkM-nat (expt 2 30)))) (Lsyl ,eq (iand ,nats ,(snd 'anr)))))))))
				(split (pth 'anr 'anr) (to 'lzSigned0 'lzSignedUp) (to 'lzSigned1 'lzSignedDown))))
		(theorem F lzNoneUnder ((M R class)) #"((pNat M /\ pNat R) /\ pAdd M u20000000 = pAdd u20000000 mz) -> ~ paLT R M" (proof (by lia :cert ((0 1)))))
		(theorem F lzNoneAbove ((M R class)) #"((pNat M /\ pNat R) /\ pAdd mz u20000000 = pAdd u20000000 M) -> ~ paLT R M" (proof (by lia :cert ((0 -1)))))
		(define no-divides #"lp_diff B u20000000 u20000000 /\ lp_divides Q R A B -> C")
		(theorem F lzNoDivides1 ((Q R A B class) (C wff) (bound a b m p q r s set)) no-divides
			(uses '(a b m p q r s) '(Lsyl (!! lzDividesE a b m p q r s) anr)
				(let ((no (λ (thm side) `(sylc absurd
						(Lsyl ,thm (iand (iand (Lsyl ,side (Lsyl lzDiffNats ,(fst 'anr))) (Lsyl anl (Lsyl lzDiffNats ,(pth (up 1) 'anr 'anr 'anl 'anr))))
							(Lsyl lz_diffCross (iand ,(fst 'anr) ,(fst (up 2)))))) ,(pth (up 1) 'anr 'anr 'anl 'anl 'anl)))))
					(split (pth 'anr 'anr 'anr) (no 'lzNoneUnder 'anl) (no 'lzNoneAbove 'anr)))))
		(theorem F lzNoDivides ((Q R A B class) (C wff)) no-divides (named 'lzNoDivides1))
		(theorem F lzNoSum ((A B V a b c d class) (N set) (C wff)) #"(N = lp_quotient \/ N = lp_remainder) /\ lzArithIn N A B V a b c d -> C" '(:steps (by decide lp_diff lp_says)))
		(theorem F lzArithE ((N A B V class) (bound a b c d r set))
			(flat #"lp_arith N A B V -> E. a E. b E. c E. d lzArithIn N A B V a b c d \/
				E. r (N = lp_quotient /\ lp_divides V r A B \/ N = lp_remainder /\ lp_divides r V A B)") 'Lid)
		(theorem F lzZeroNone ((A B V class) (N set) (bound a b c d r set)) #"(N = lp_quotient \/ N = lp_remainder) /\ lp_diff B u20000000 u20000000 -> ~ lp_arith N A B V"
			`(Lsyl inot (exp ,(let ((divides `(Lsyl lzNoDivides (iand ,(snd (fst (up 2))) ,(snd 'anr)))))
				(el2 '(Lsyl (!! lzArithE a b c d r) anr)
					(case-ex '(a b c d) `(Lsyl lzNoSum (iand ,(fst (fst 'anl)) anr)))
					(case-ex '(r) (split 'anr divides divides)))))))
		(theorem F pub lz_zeroNone ((A B V class) (N set)) #"(N = lp_quotient \/ N = lp_remainder) /\ lp_diff B u20000000 u20000000 -> ~ lp_arith N A B V" (named 'lzZeroNone))
		(theorem F lzDiffC ((Z A B a b class)) #"a = A /\ b = B -> (lp_diff Z a b <-> lp_diff Z A B)" (proof (by congr)))
		(theorem F lzIntI1 ((Z A B class) (bound a b set) (hA #"xSet A") (hB #"xSet B")) #"lp_diff Z A B -> lp_isInt Z"
			`(!! opsUse a (La1i hA) (!! opsUse b (La1i hB) ,(ex '(a b) `(mpbird (Lsyl lzDiffC (iand ,(at 2 1) ,(at 2 2))) ,(up 2))))))
		(theorem F lzIntI ((Z A B class) (hA #"xSet A") (hB #"xSet B")) #"lp_diff Z A B -> lp_isInt Z" (named '(lzIntI1 hA hB)))
		(theorem F lzDividesInts1 ((Q R A B class) (bound a b m p q r s set)) #"lp_divides Q R A B -> lp_isInt A /\ lp_isInt B"
			(uses '(a b m p q r s) '(!! lzDividesE a b m p q r s)
				(let ((int (λ (h1 h2 p) `(Lsyl (lzIntI ,h1 ,h2) ,p))))
					`(iand ,(int V V (pth 'anr 'anl 'anl 'anl)) ,(split (pth 'anr 'anr 'anr) (int V (num 0) (fst 'anr)) (int (num 0) V (fst 'anr)))))))
		(theorem F lzDividesInts ((Q R A B class)) #"lp_divides Q R A B -> lp_isInt A /\ lp_isInt B" (named 'lzDividesInts1))
		(theorem F lzArithInts ((N A B V class) (bound a b c d r set)) #"lp_arith N A B V -> lp_isInt A /\ lp_isInt B"
			(let ((int (λ (p) `(Lsyl (lzIntI ,V ,V) ,p))) (divides `(Lsyl lzDividesInts ,(snd 'anr))))
				(el2 '(!! lzArithE a b c d r)
					(case-ex '(a b c d) `(iand ,(int (pth 'anr 'anl 'anl)) ,(int (pth 'anr 'anl 'anr))))
					(case-ex '(r) (split 'anr divides divides)))))
		(theorem F pub lz_arithInts ((N A B V class)) #"lp_arith N A B V -> lp_isInt A /\ lp_isInt B" (named 'lzArithInts))
))
