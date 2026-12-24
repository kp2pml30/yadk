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
		(define divide "(lp_diff A a mz /\\ lp_diff B M mz) /\\ ((finiteNat q /\\ finiteNat r) /\\ (a = pAdd (pMul M q) r /\\ paLT r M))")
		(theorem F lzDivideRow ((A B M class) (a q r set) (hM #"xSet M")) (str divide " -> lp_divides (lp_nat q) (lp_nat r) A B")
			(let ((nat-m `(Lsyl anl (Lsyl lzDiffNats ,(snd 'anl)))) (less (pth 'anr 'anr 'anr)))
				(named `(Lsyl (lzDividesAt hM)
					(iand
						(iand (iand ,(fst 'anl) (orrd ,refl)) (iand ,(pth 'anr 'anr 'anl) (Lsyl lzZeroRest ,nat-m)))
						(iand
							(iand (iand ,less (Lsyl lzSomeRest (iand (iand ,nat-m (Lsyl indNatCv ,(pth 'anr 'anl 'anr))) ,less))) (Lsyl lzNatIs (iand ,refl ,(pth 'anr 'anl 'anr))))
							(orld (iand ,(snd 'anl) (Lsyl lzNatIs (iand ,refl ,(pth 'anr 'anl 'anl)))))))))))
		(theorem F lzArithDivides ((N A B V R class) (bound r set) (h #"xSet R"))
			#"N = lp_quotient /\ lp_divides V R A B \/ N = lp_remainder /\ lp_divides R V A B -> lp_arith N A B V"
			(named `(orrd ,(put-as 'r 'h '(mpbird (Lsyl lzEitherC anr) anl)))))
		(theorem F pub lz_divideRow ((A B M class) (a q r set) (hM #"xSet M"))
			(str divide " -> lp_arith lp_quotient A B (lp_nat q) /\\ lp_arith lp_remainder A B (lp_nat r)")
			(let ((one (λ (side) `(Lsyl (lzArithDivides (xSetP ,(num 8) ,V)) (,side (iand ,refl (lzDivideRow hM)))))))
				(named `(iand ,(one 'orld) ,(one 'orrd)))))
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
