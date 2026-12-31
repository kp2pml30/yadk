# Linear facts by certificates: sums of multiples as lists, so that a step looks at 1 multiple
(define-library (backend baseline proof linear)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof bounds) F) backend/baseline/proof/bounds:)
		(prefix (only (backend baseline proof digits) F) backend/baseline/proof/digits:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/linear"))
		(import-unit F backend/baseline/proof/bounds:F)
		(import-unit F backend/baseline/proof/digits:F)
		(def F yl_n ((A class) (dummy x set)) class #"{x | pNat A ∧ x ∈ A}")
		(def F yl_m ((K A R class)) class #"pAdd (pMul K (yl_n A)) R")
		(def F yl_sum ((X Y Z class)) wff #"(pNat X ∧ pNat Y) ∧ pAdd X Y = Z")
		(def F yl_times ((K X Z class)) wff #"(pNat K ∧ pNat X) ∧ pMul K X = Z")
		(def F yl_le ((N P class)) wff #"(pNat N ∧ pNat P) ∧ ¬ paLT P N")
		(def F yl_is ((T N P class)) wff #"(pNat T ∧ (pNat N ∧ pNat P)) ∧ pAdd T N = P")

		# --Numbers
		(theorem F yl_n_is ((A class) (bound t set)) #"pNat A → yl_n A = A"
			(proof
				(m #"t ∈ yl_n A ↔ pNat A ∧ t ∈ A" (by member))
				(s1 #"t ∈ yl_n A ↔ t ∈_class yl_n A" set_mem)
				(s2 #"t ∈ A ↔ t ∈_class A" set_mem)
				(k #"pNat A → (t ∈_class yl_n A ↔ t ∈_class A)" (by taut m s1 s2))
				(!! iald t k)))
		(theorem F yl_n_no ((A class) (bound t set)) #"¬ pNat A → yl_n A = mz"
			(proof
				(m #"t ∈ yl_n A ↔ pNat A ∧ t ∈ A" (by member))
				(n #"¬ t ∈_class mz" mNoBits)
				(s1 #"t ∈ yl_n A ↔ t ∈_class yl_n A" set_mem)
				(k #"¬ pNat A → (t ∈_class yl_n A ↔ t ∈_class mz)" (by taut m n s1))
				(!! iald t k)))
		(theorem F yl_n_nat ((A class)) #"pNat (yl_n A)"
			(proof
				(a #"pNat A → yl_n A = A" (!! yl_n_is t))
				(b #"¬ pNat A → yl_n A = mz" (!! yl_n_no t))
				(c #"yl_n A = A → (pNat (yl_n A) ↔ pNat A)" (by congr))
				(d #"yl_n A = mz → (pNat (yl_n A) ↔ pNat mz)" (by congr))
				(e #"pNat mz" pZeroNat)
				(by taut a b c d e)))
		(theorem F yl_m_nat ((K A R class)) #"pNat K → pNat R → pNat (yl_m K A R)"
			(proof
				(a #"pNat (yl_n A)" yl_n_nat)
				(m #"pNat K → pNat (yl_n A) → pNat (pMul K (yl_n A))" pMulNat)
				(s #"pNat (pMul K (yl_n A)) → pNat R → pNat (pAdd (pMul K (yl_n A)) R)" pAddNat)
				(t #"pNat K → pNat R → pNat (pAdd (pMul K (yl_n A)) R)" (by taut a m s))
				t))
		(theorem F yl_sum_nat ((X Y Z class)) #"yl_sum X Y Z → pNat Z"
			(proof (a #"pNat X → pNat Y → pNat (pAdd X Y)" pAddNat) (c #"pAdd X Y = Z → (pNat (pAdd X Y) ↔ pNat Z)" (by congr)) (by taut a c (yl_sum X Y Z))))
		(theorem F yl_times_nat ((X Y Z class)) #"yl_times X Y Z → pNat Z"
			(proof (a #"pNat X → pNat Y → pNat (pMul X Y)" pMulNat) (c #"pMul X Y = Z → (pNat (pMul X Y) ↔ pNat Z)" (by congr)) (by taut a c (yl_times X Y Z))))
		(theorem F yl_is_nat ((T N P class)) #"yl_is T N P → pNat T" (proof (by taut (yl_is T N P))))

		(theorem F yl_1_times ((D class)) #"pNat D → pMul u1 D = D" (proof (by lia)))
		(theorem F yl_minus_0 ((A Z class)) #"(pNat A ∧ pNat Z) ∧ pAdd A mz = Z → A = Z" (proof (by lia :cert ((0 1)))))

		# --Sums and multiples
		(theorem F pub yl_sum_n ((M N K class) (m #"pNat M") (n #"pNat N") (e #"pAdd M N = K")) #"yl_sum M N K" (proof (by taut m n e (yl_sum M N K))))
		(theorem F yl_two ((A B C R S U class)) #"((((pNat A ∧ pNat B) ∧ pNat C) ∧ ((pNat R ∧ pNat S) ∧ pNat U)) ∧ (C = pAdd A B ∧ pAdd R S = U)) → pAdd (pAdd A R) (pAdd B S) = pAdd C U"
			(proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F pub yl_sum_two ((J K L A R S U class) (j #"pNat J") (k #"pNat K") (e #"pAdd J K = L") (h #"yl_sum R S U")) #"yl_sum (yl_m J A R) (yl_m K A S) (yl_m L A U)"
			(proof
				(a #"pNat (yl_n A)" yl_n_nat)
				(m1 #"pNat J → pNat (yl_n A) → pNat (pMul J (yl_n A))" pMulNat)
				(m2 #"pNat K → pNat (yl_n A) → pNat (pMul K (yl_n A))" pMulNat)
				(n #"pNat J → pNat K → pNat (pAdd J K)" pAddNat)
				(m3 #"pNat (pAdd J K) → pNat (yl_n A) → pNat (pMul (pAdd J K) (yl_n A))" pMulNat)
				(c #"pAdd J K = L → pMul (pAdd J K) (yl_n A) = pMul L (yl_n A)" (by congr))
				(c1 #"pMul (pAdd J K) (yl_n A) = pMul L (yl_n A) → (pNat (pMul (pAdd J K) (yl_n A)) ↔ pNat (pMul L (yl_n A)))" (by congr))
				(d #"(pNat J ∧ pNat K) ∧ pNat (yl_n A) → pMul (pAdd J K) (yl_n A) = pAdd (pMul J (yl_n A)) (pMul K (yl_n A))" (Daddmul anll anlr anr))
				(d1 #"(pNat J ∧ pNat K) ∧ pNat (yl_n A) → pMul L (yl_n A) = pAdd (pMul J (yl_n A)) (pMul K (yl_n A))" (mEqTrd (La1i (ax_mp e (opsSym c))) d))
				(u #"yl_sum R S U → pNat U" yl_sum_nat)
				(l #"((((pNat (pMul J (yl_n A)) ∧ pNat (pMul K (yl_n A))) ∧ pNat (pMul L (yl_n A))) ∧ ((pNat R ∧ pNat S) ∧ pNat U)) ∧ (pMul L (yl_n A) = pAdd (pMul J (yl_n A)) (pMul K (yl_n A)) ∧ pAdd R S = U)) → pAdd (pAdd (pMul J (yl_n A)) R) (pAdd (pMul K (yl_n A)) S) = pAdd (pMul L (yl_n A)) U" yl_two)
				(l1 #"((((pNat (pMul J (yl_n A)) ∧ pNat (pMul K (yl_n A))) ∧ pNat (pMul L (yl_n A))) ∧ ((pNat R ∧ pNat S) ∧ pNat U)) ∧ (pMul L (yl_n A) = pAdd (pMul J (yl_n A)) (pMul K (yl_n A)) ∧ pAdd R S = U)) → pAdd (yl_m J A R) (yl_m K A S) = yl_m L A U" l)
				(n1 #"pNat J → pNat R → pNat (yl_m J A R)" yl_m_nat)
				(n2 #"pNat K → pNat S → pNat (yl_m K A S)" yl_m_nat)
				(by taut a m1 m2 n m3 c c1 d1 u l1 n1 n2 j k e h (yl_sum R S U) (yl_sum (yl_m J A R) (yl_m K A S) (yl_m L A U)))))
		(theorem F yl_one ((A R S U class)) #"((pNat A ∧ pNat R) ∧ (pNat S ∧ pNat U)) ∧ pAdd R S = U → pAdd (pAdd A R) S = pAdd A U ∧ pAdd R (pAdd A S) = pAdd A U"
			(proof (by lia :cert (((0 1)) ((0 1))))))
		(theorem F yl_sum_one ((K A R S U class)) #"pNat K ∧ yl_sum R S U → pAdd (yl_m K A R) S = yl_m K A U ∧ pAdd R (yl_m K A S) = yl_m K A U"
			(proof
				(a #"pNat (yl_n A)" yl_n_nat)
				(m #"pNat K → pNat (yl_n A) → pNat (pMul K (yl_n A))" pMulNat)
				(u #"yl_sum R S U → pNat U" yl_sum_nat)
				(l #"((pNat (pMul K (yl_n A)) ∧ pNat R) ∧ (pNat S ∧ pNat U)) ∧ pAdd R S = U → pAdd (pAdd (pMul K (yl_n A)) R) S = pAdd (pMul K (yl_n A)) U ∧ pAdd R (pAdd (pMul K (yl_n A)) S) = pAdd (pMul K (yl_n A)) U" yl_one)
				(l1 #"((pNat (pMul K (yl_n A)) ∧ pNat R) ∧ (pNat S ∧ pNat U)) ∧ pAdd R S = U → pAdd (yl_m K A R) S = yl_m K A U ∧ pAdd R (yl_m K A S) = yl_m K A U" l)
				(by taut a m u l1 (yl_sum R S U))))
		(theorem F pub yl_sum_left ((K A R S U class) (k #"pNat K") (h #"yl_sum R S U")) #"yl_sum (yl_m K A R) S (yl_m K A U)"
			(proof
				(o #"pNat K ∧ yl_sum R S U → pAdd (yl_m K A R) S = yl_m K A U ∧ pAdd R (yl_m K A S) = yl_m K A U" yl_sum_one)
				(n #"pNat K → pNat R → pNat (yl_m K A R)" yl_m_nat)
				(by taut o n k h (yl_sum R S U) (yl_sum (yl_m K A R) S (yl_m K A U)))))
		(theorem F pub yl_sum_right ((K A R S U class) (k #"pNat K") (h #"yl_sum R S U")) #"yl_sum R (yl_m K A S) (yl_m K A U)"
			(proof
				(o #"pNat K ∧ yl_sum R S U → pAdd (yl_m K A R) S = yl_m K A U ∧ pAdd R (yl_m K A S) = yl_m K A U" yl_sum_one)
				(n #"pNat K → pNat S → pNat (yl_m K A S)" yl_m_nat)
				(by taut o n k h (yl_sum R S U) (yl_sum R (yl_m K A S) (yl_m K A U)))))
		(theorem F pub yl_mul_none ((A class) (a #"pNat A")) #"pMul A mz = mz" (proof (Tmul02 a)))
		(theorem F pub yl_mul1 ((A B C D class) (a #"pNat A") (b #"pNat B") (h #"pMul A B = C") (s #"pAdd (Tb0 C) A = D")) #"pMul A (Tb1 B) = D"
			(proof
				(e #"pMul A (Tb0 B) = Tb0 C" (yk_mul0 a b h))
				(k #"pMul A (Tb1 B) = pAdd (pMul A (Tb0 B)) A" (TmulS2 a (yk_nat0 b)))
				(Teqtr k (Teqtr (ax_mp e Taddeq1) s))))
		(theorem F pub yl_times_n ((K M N class) (k #"pNat K") (m #"pNat M") (e #"pMul K M = N")) #"yl_times K M N" (proof (by taut k m e (yl_times K M N))))
		(theorem F pub yl_times_m ((K J L A R S class) (j #"pNat J") (e #"pMul K J = L") (h #"yl_times K R S")) #"yl_times K (yl_m J A R) (yl_m L A S)"
			(proof
				(a #"pNat (yl_n A)" yl_n_nat)
				(m #"pNat J → pNat (yl_n A) → pNat (pMul J (yl_n A))" pMulNat)
				(d #"(pNat K ∧ pNat (pMul J (yl_n A))) ∧ pNat R → pMul K (pAdd (pMul J (yl_n A)) R) = pAdd (pMul K (pMul J (yl_n A))) (pMul K R)" (Dmuladd anll anlr anr))
				(s #"(pNat K ∧ pNat J) ∧ pNat (yl_n A) → pMul (pMul K J) (yl_n A) = pMul K (pMul J (yl_n A))" (Dmulass anll anlr anr))
				(c0 #"pMul K J = L → pMul (pMul K J) (yl_n A) = pMul L (yl_n A)" (by congr))
				(s1 #"(pNat K ∧ pNat J) ∧ pNat (yl_n A) → pMul K (pMul J (yl_n A)) = pMul L (yl_n A)" (mEqTrd (opsSym s) (La1i (ax_mp e c0))))
				(c #"pMul K (pMul J (yl_n A)) = pMul L (yl_n A) ∧ pMul K R = S → pAdd (pMul K (pMul J (yl_n A))) (pMul K R) = pAdd (pMul L (yl_n A)) S" (Taddeqd anl anr))
				(k1 #"yl_times K R S → (pNat K ∧ pNat (pMul J (yl_n A))) ∧ pNat R" (by taut a m j (yl_times K R S)))
				(k2 #"yl_times K R S → pMul K (pMul J (yl_n A)) = pMul L (yl_n A) ∧ pMul K R = S" (by taut a s1 j (yl_times K R S)))
				(g #"yl_times K R S → pMul K (pAdd (pMul J (yl_n A)) R) = pAdd (pMul L (yl_n A)) S" (mEqTrd (Lsyl d k1) (Lsyl c k2)))
				(g1 #"yl_times K R S → pMul K (yl_m J A R) = yl_m L A S" g)
				(n #"pNat J → pNat R → pNat (yl_m J A R)" yl_m_nat)
				(by taut g1 n h j (yl_times K R S) (yl_times K (yl_m J A R) (yl_m L A S)))))

		# --Sums of facts
		(theorem F yl_add_at ((N P L R X Y class)) #"(((pNat N ∧ pNat P) ∧ (pNat L ∧ pNat R)) ∧ (pNat X ∧ pNat Y)) ∧ ((pAdd N L = X ∧ pAdd P R = Y) ∧ (¬ paLT P N ∧ ¬ paLT R L)) → ¬ paLT Y X" (proof (by lia :cert ((0 -1) (2 1) (3 1) (1 1)))))
		(theorem F pub yl_le_add ((Q wff) (N P L R X Y class) (x #"yl_sum N L X") (y #"yl_sum P R Y") (h #"Q → yl_le N P") (k #"Q → yl_le L R")) #"Q → yl_le X Y"
			(proof
				(l #"(((pNat N ∧ pNat P) ∧ (pNat L ∧ pNat R)) ∧ (pNat X ∧ pNat Y)) ∧ ((pAdd N L = X ∧ pAdd P R = Y) ∧ (¬ paLT P N ∧ ¬ paLT R L)) → ¬ paLT Y X" yl_add_at)
				(n #"yl_sum N L X → pNat X" yl_sum_nat) (m #"yl_sum P R Y → pNat Y" yl_sum_nat)
				(by taut l n m x y h k (yl_sum N L X) (yl_sum P R Y) (yl_le N P) (yl_le L R) (yl_le X Y))))
		(theorem F pub yl_le_times ((Q wff) (K N P X Y class) (x #"yl_times K N X") (y #"yl_times K P Y") (h #"Q → yl_le N P")) #"Q → yl_le X Y"
			(proof
				(a #"((pNat P ∧ pNat N) ∧ pNat K) ∧ ¬ paLT P N → ¬ paLT (pMul P K) (pMul N K)" ya_times)
				(c1 #"pNat P ∧ pNat K → pMul P K = pMul K P" (Dmulcom anl anr))
				(c2 #"pNat N ∧ pNat K → pMul N K = pMul K N" (Dmulcom anl anr))
				(e1 #"pMul P K = pMul K P ∧ pMul K P = Y → pMul P K = Y" (mEqTrd anl anr))
				(e2 #"pMul N K = pMul K N ∧ pMul K N = X → pMul N K = X" (mEqTrd anl anr))
				(g #"pMul P K = Y ∧ pMul N K = X → (paLT (pMul P K) (pMul N K) ↔ paLT Y X)" (by congr))
				(n #"yl_times K N X → pNat X" yl_times_nat) (m #"yl_times K P Y → pNat Y" yl_times_nat)
				(by taut a c1 c2 e1 e2 g n m x y h (yl_times K N X) (yl_times K P Y) (yl_le N P) (yl_le X Y))))
		(theorem F yl_to_at ((N P L R T G F class)) #"((((pNat N ∧ pNat P) ∧ (pNat L ∧ pNat R)) ∧ (pNat G ∧ pNat F)) ∧ pNat T) ∧ ((pAdd P L = F ∧ (pAdd R N = G ∧ pAdd G T = F)) ∧ ¬ paLT R L) → ¬ paLT P N"
			(proof (by lia :cert ((1 1) (2 1) (0 -1) (3 1)))))
		(theorem F pub yl_le_to ((Q wff) (N P L R T G F class) (f #"yl_sum P L F") (g #"yl_sum R N G") (t #"yl_sum G T F") (h #"Q → yl_le L R")) #"Q → yl_le N P"
			(proof
				(l #"((((pNat N ∧ pNat P) ∧ (pNat L ∧ pNat R)) ∧ (pNat G ∧ pNat F)) ∧ pNat T) ∧ ((pAdd P L = F ∧ (pAdd R N = G ∧ pAdd G T = F)) ∧ ¬ paLT R L) → ¬ paLT P N" yl_to_at)
				(n #"yl_sum P L F → pNat F" yl_sum_nat)
				(by taut l n f g t h (yl_sum P L F) (yl_sum R N G) (yl_sum G T F) (yl_le L R) (yl_le N P))))
		(theorem F yl_none_at ((N P T class)) #"((pNat N ∧ pNat P) ∧ pNat T) ∧ pAdd N T = P → ¬ paLT P N" (proof (by lia :cert ((0 1)))))
		(theorem F pub yl_le_none ((Q wff) (N P T class) (t #"yl_sum N T P")) #"Q → yl_le N P"
			(proof (l #"((pNat N ∧ pNat P) ∧ pNat T) ∧ pAdd N T = P → ¬ paLT P N" yl_none_at) (n #"yl_sum N T P → pNat P" yl_sum_nat) (by taut l n t (yl_sum N T P) (yl_le N P))))
		# E < D and P1 + E is not below N1, where these are D times P and N: else N is P + 1 or more
		(theorem F yl_div_at ((D E N1 P1 L R T G F F1 class))
			#"((((pNat D ∧ pNat E) ∧ (pNat N1 ∧ pNat P1)) ∧ ((pNat L ∧ pNat R) ∧ (pNat T ∧ pNat G))) ∧ (pNat F ∧ pNat F1)) ∧ (((pAdd P1 L = F1 ∧ pAdd F1 E = F) ∧ (pAdd R N1 = G ∧ pAdd G T = F)) ∧ (¬ paLT R L ∧ paLT E D)) → paLT N1 (pAdd P1 D)"
			(proof (by lia :cert ((0 -1) (1 -1) (2 1) (3 1) (4 1) (5 1)))))
		(theorem F yl_div_more ((D P P1 N1 class)) #"((pNat D ∧ pNat (pMul (ms P) D)) ∧ (pNat P1 ∧ pNat N1)) ∧ (pMul (ms P) D = pAdd P1 D ∧ paLT N1 (pAdd P1 D)) → paLT N1 (pMul (ms P) D)" (proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F yl_past ((P N class)) #"(pNat N ∧ pNat P) ∧ paLT P N → ¬ paLT N (ms P)" (proof (by lia :cert ((0 1)))))
		(theorem F pub yl_le_div ((Q wff) (D E N P N1 P1 L R T G F F1 class) (n #"yl_times D N N1") (p #"yl_times D P P1") (e #"paLT E D")
				(f #"yl_sum P1 L F1") (f1 #"yl_sum F1 E F") (g #"yl_sum R N1 G") (t #"yl_sum G T F") (h #"Q → yl_le L R")) #"Q → yl_le N P"
			(proof
				(l #"((((pNat D ∧ pNat E) ∧ (pNat N1 ∧ pNat P1)) ∧ ((pNat L ∧ pNat R) ∧ (pNat T ∧ pNat G))) ∧ (pNat F ∧ pNat F1)) ∧ (((pAdd P1 L = F1 ∧ pAdd F1 E = F) ∧ (pAdd R N1 = G ∧ pAdd G T = F)) ∧ (¬ paLT R L ∧ paLT E D)) → paLT N1 (pAdd P1 D)" yl_div_at)
				(s #"(pNat N ∧ pNat P) ∧ paLT P N → ¬ paLT N (ms P)" yl_past)
				(sn #"pNat P → pNat (ms P)" pSuccNat)
				(a #"((pNat N ∧ pNat (ms P)) ∧ pNat D) ∧ ¬ paLT N (ms P) → ¬ paLT (pMul N D) (pMul (ms P) D)" ya_times)
				(c1 #"pNat N ∧ pNat D → pMul N D = pMul D N" (Dmulcom anl anr))
				(e1 #"pMul N D = pMul D N ∧ pMul D N = N1 → pMul N D = N1" (mEqTrd anl anr))
				(b1 #"pMul N D = N1 → (paLT (pMul N D) (pMul (ms P) D) ↔ paLT N1 (pMul (ms P) D))" (by congr))
				(q0 #"pNat P → ms P = pAdd P u1" (la_suc Lid))
				(q1 #"ms P = pAdd P u1 → pMul (ms P) D = pMul (pAdd P u1) D" (by congr))
				(q2 #"pNat P ∧ pNat D → pMul (pAdd P u1) D = pAdd (pMul P D) (pMul u1 D)" (Daddmul anl (La1i yw_one) anr))
				(q3 #"pNat D → pMul u1 D = D" yl_1_times)
				(q4 #"pNat P ∧ pNat D → pMul P D = pMul D P" (Dmulcom anl anr))
				(q5 #"(pNat P ∧ pNat D) ∧ pMul D P = P1 → pMul (ms P) D = pAdd P1 D"
					(mEqTrd (Lsyl q1 (Lsyl q0 anll)) (mEqTrd (Lsyl q2 anl) (Taddeqd (mEqTrd (Lsyl q4 anl) anr) (Lsyl q3 anlr)))))
				(m #"((pNat D ∧ pNat (pMul (ms P) D)) ∧ (pNat P1 ∧ pNat N1)) ∧ (pMul (ms P) D = pAdd P1 D ∧ paLT N1 (pAdd P1 D)) → paLT N1 (pMul (ms P) D)" yl_div_more)
				(m1 #"pNat (ms P) → pNat D → pNat (pMul (ms P) D)" pMulNat)
				(n1 #"yl_times D N N1 → pNat N1" yl_times_nat) (n2 #"yl_times D P P1 → pNat P1" yl_times_nat)
				(n3 #"yl_sum P1 L F1 → pNat F1" yl_sum_nat) (n4 #"yl_sum F1 E F → pNat F" yl_sum_nat)
				(by taut l s sn a c1 e1 b1 q5 m m1 n1 n2 n3 n4 n p e f f1 g t h
					(yl_times D N N1) (yl_times D P P1) (yl_sum P1 L F1) (yl_sum F1 E F) (yl_sum R N1 G) (yl_sum G T F) (yl_le L R) (yl_le N P))))
		(theorem F pub yl_absurd ((Q A wff) (N P class) (l #"paLT P N") (h #"Q → yl_le N P")) #"Q → A" (proof (by taut l h (yl_le N P))))

		# --Terms as differences
		(theorem F yl_plus_0 ((M class)) #"pNat M → pAdd M mz = M" (proof (by lia)))
		(theorem F pub yl_is_num ((Q wff) (M class) (m #"pNat M")) #"Q → yl_is M mz M"
			(proof (a #"pNat M → pAdd M mz = M" yl_plus_0) (z #"pNat mz" pZeroNat) (by taut a z m (yl_is M mz M))))
		(theorem F pub yl_is_atom ((Q wff) (A class) (a #"Q → pNat A")) #"Q → yl_is A mz (yl_m u1 A mz)"
			(proof
				(e #"pNat A → yl_n A = A" (!! yl_n_is t))
				(m #"pNat (yl_n A) → pMul u1 (yl_n A) = yl_n A" yl_1_times)
				(nn #"pNat (yl_n A)" yl_n_nat)
				(m1 #"pNat A → pMul u1 (yl_n A) = A" (mEqTrd (La1i (ax_mp nn m)) e))
				(c #"pNat A → pAdd (pMul u1 (yl_n A)) mz = pAdd A mz" (Lsyl Taddeq1 m1))
				(d #"pNat A → pAdd A mz = pAdd (pMul u1 (yl_n A)) mz" (opsSym c))
				(d1 #"pNat A → pAdd A mz = yl_m u1 A mz" d)
				(n #"pNat u1 → pNat mz → pNat (yl_m u1 A mz)" yl_m_nat)
				(o #"pNat u1" yw_one)
				(z #"pNat mz" pZeroNat)
				(by taut d1 n o z a (yl_is A mz (yl_m u1 A mz)))))
		(theorem F yl_is_sum_at ((A B N P M R X Y class))
			#"(((pNat A ∧ pNat B) ∧ ((pNat N ∧ pNat P) ∧ (pNat M ∧ pNat R))) ∧ (pNat X ∧ pNat Y)) ∧ ((pAdd A N = P ∧ pAdd B M = R) ∧ (pAdd N M = X ∧ pAdd P R = Y)) → pAdd (pAdd A B) X = Y"
			(proof (by lia :cert ((3 1) (2 -1) (1 1) (0 1)))))
		(theorem F pub yl_is_sum ((Q wff) (A B N P M R X Y class) (x #"yl_sum N M X") (y #"yl_sum P R Y") (a #"Q → yl_is A N P") (b #"Q → yl_is B M R")) #"Q → yl_is (pAdd A B) X Y"
			(proof
				(l #"(((pNat A ∧ pNat B) ∧ ((pNat N ∧ pNat P) ∧ (pNat M ∧ pNat R))) ∧ (pNat X ∧ pNat Y)) ∧ ((pAdd A N = P ∧ pAdd B M = R) ∧ (pAdd N M = X ∧ pAdd P R = Y)) → pAdd (pAdd A B) X = Y" yl_is_sum_at)
				(n1 #"yl_sum N M X → pNat X" yl_sum_nat) (n2 #"yl_sum P R Y → pNat Y" yl_sum_nat)
				(n3 #"pNat A → pNat B → pNat (pAdd A B)" pAddNat)
				(by taut l n1 n2 n3 x y a b (yl_sum N M X) (yl_sum P R Y) (yl_is A N P) (yl_is B M R) (yl_is (pAdd A B) X Y))))
		(theorem F pub yl_is_times ((Q wff) (A K N P X Y class) (x #"yl_times K N X") (y #"yl_times K P Y") (a #"Q → yl_is A N P")) #"Q → yl_is (pMul A K) X Y"
			(proof
				(d #"(pNat K ∧ pNat A) ∧ pNat N → pMul K (pAdd A N) = pAdd (pMul K A) (pMul K N)" (Dmuladd anll anlr anr))
				(c #"pNat K ∧ pNat A → pMul A K = pMul K A" (Dmulcom anr anl))
				(e #"pAdd A N = P → pMul K (pAdd A N) = pMul K P" (by congr))
				(s #"pMul A K = pMul K A ∧ pMul K N = X → pAdd (pMul A K) X = pAdd (pMul K A) (pMul K N)" (Taddeqd anl (opsSym anr)))
				(t #"((pAdd (pMul A K) X = pAdd (pMul K A) (pMul K N) ∧ pMul K (pAdd A N) = pAdd (pMul K A) (pMul K N)) ∧ pMul K (pAdd A N) = pMul K P) ∧ pMul K P = Y → pAdd (pMul A K) X = Y"
					(mEqTrd (Lsyl anll anl) (mEqTrd (opsSym (Lsyl anlr anl)) (mEqTrd anlr anr))))
				(n #"pNat A → pNat K → pNat (pMul A K)" pMulNat)
				(n1 #"yl_times K N X → pNat X" yl_times_nat) (n2 #"yl_times K P Y → pNat Y" yl_times_nat)
				(by taut d c e s t n n1 n2 x y a (yl_times K N X) (yl_times K P Y) (yl_is A N P) (yl_is (pMul A K) X Y))))
		(theorem F yl_less_at ((T N P C X Y class)) #"((pNat T ∧ ((pNat N ∧ pNat P) ∧ pNat C)) ∧ (pNat X ∧ pNat Y)) ∧ ((pAdd N C = X ∧ pAdd P C = Y) ∧ pAdd T X = Y) → pAdd T N = P" (proof (by lia :cert ((1 -1) (2 1) (0 1)))))
		(theorem F pub yl_is_less ((Q wff) (T N P C X Y class) (x #"yl_sum N C X") (y #"yl_sum P C Y") (h #"Q → yl_is T X Y")) #"Q → yl_is T N P"
			(proof
				(l #"((pNat T ∧ ((pNat N ∧ pNat P) ∧ pNat C)) ∧ (pNat X ∧ pNat Y)) ∧ ((pAdd N C = X ∧ pAdd P C = Y) ∧ pAdd T X = Y) → pAdd T N = P" yl_less_at)
				(by taut l x y h (yl_sum N C X) (yl_sum P C Y) (yl_is T X Y) (yl_is T N P))))
		(theorem F pub yl_is_eq ((Q wff) (T S N P class) (e #"Q → T = S") (h #"Q → yl_is S N P")) #"Q → yl_is T N P"
			(proof (c #"T = S → (yl_is T N P ↔ yl_is S N P)" (by congr)) (by taut c e h)))
		(theorem F yl_same_at ((T S N P class)) #"((pNat T ∧ pNat S) ∧ (pNat N ∧ pNat P)) ∧ (pAdd T N = P ∧ pAdd S N = P) → T = S" (proof (by lia :cert ((1 -1) (0 1)))))
		(theorem F pub yl_is_same ((Q wff) (T S N P class) (t #"Q → yl_is T N P") (s #"Q → yl_is S N P")) #"Q → T = S"
			(proof (l #"((pNat T ∧ pNat S) ∧ (pNat N ∧ pNat P)) ∧ (pAdd T N = P ∧ pAdd S N = P) → T = S" yl_same_at) (by taut l t s (yl_is T N P) (yl_is S N P))))

		(theorem F pub yl_is_m ((Q wff) (K A R N P M S X Y V W class) (x #"yl_times K N X") (y #"yl_times K P Y") (v #"yl_sum X M V") (w #"yl_sum Y S W")
				(a #"Q → yl_is A N P") (r #"Q → yl_is R M S")) #"Q → yl_is (yl_m K A R) V W"
			(proof
				(e #"pNat A → yl_n A = A" (!! yl_n_is i))
				(c #"yl_n A = A → (yl_is (yl_n A) N P ↔ yl_is A N P)" (by congr))
				(n #"Q → yl_is (yl_n A) N P" (by taut e c a (yl_is A N P)))
				(m #"pNat K ∧ pNat (yl_n A) → pMul K (yl_n A) = pMul (yl_n A) K" (Dmulcom anl anr))
				(nn #"pNat (yl_n A)" yl_n_nat)
				(t #"Q → yl_is (pMul (yl_n A) K) X Y" (yl_is_times x y n))
				(q #"Q → pMul K (yl_n A) = pMul (yl_n A) K" (by taut m nn x (yl_times K N X)))
				(s #"Q → yl_is (pMul K (yl_n A)) X Y" (yl_is_eq q t))
				(yl_is_sum v w s r)))

		# --Comparisons
		(theorem F yl_lt_at ((A B N P M R W X Y class))
			#"(((pNat A ∧ pNat B) ∧ ((pNat N ∧ pNat P) ∧ (pNat M ∧ pNat R))) ∧ ((pNat W ∧ pNat X) ∧ pNat Y)) ∧ ((pAdd A N = P ∧ pAdd B M = R) ∧ ((pAdd P M = W ∧ pAdd W u1 = X) ∧ pAdd R N = Y)) → (paLT A B → ¬ paLT Y X) ∧ (¬ paLT Y X → paLT A B)"
			(proof
				(a #"((((pNat A ∧ pNat B) ∧ ((pNat N ∧ pNat P) ∧ (pNat M ∧ pNat R))) ∧ ((pNat W ∧ pNat X) ∧ pNat Y)) ∧ ((pAdd A N = P ∧ pAdd B M = R) ∧ ((pAdd P M = W ∧ pAdd W u1 = X) ∧ pAdd R N = Y))) ∧ paLT A B → ¬ paLT Y X" (by lia :cert ((0 -1) (1 1) (2 -1) (3 -1) (4 1) (5 1))))
				(b #"((((pNat A ∧ pNat B) ∧ ((pNat N ∧ pNat P) ∧ (pNat M ∧ pNat R))) ∧ ((pNat W ∧ pNat X) ∧ pNat Y)) ∧ ((pAdd A N = P ∧ pAdd B M = R) ∧ ((pAdd P M = W ∧ pAdd W u1 = X) ∧ pAdd R N = Y))) ∧ ¬ paLT Y X → paLT A B" (by lia :cert ((0 1) (1 -1) (2 1) (3 1) (4 -1) (5 1))))
				(by taut a b)))
		(theorem F yl_ge_at ((A B N P M R X Y class))
			#"(((pNat A ∧ pNat B) ∧ ((pNat N ∧ pNat P) ∧ (pNat M ∧ pNat R))) ∧ (pNat X ∧ pNat Y)) ∧ ((pAdd A N = P ∧ pAdd B M = R) ∧ (pAdd R N = X ∧ pAdd P M = Y)) → (¬ paLT A B → ¬ paLT Y X) ∧ (¬ paLT Y X → ¬ paLT A B)"
			(proof
				(a #"((((pNat A ∧ pNat B) ∧ ((pNat N ∧ pNat P) ∧ (pNat M ∧ pNat R))) ∧ (pNat X ∧ pNat Y)) ∧ ((pAdd A N = P ∧ pAdd B M = R) ∧ (pAdd R N = X ∧ pAdd P M = Y))) ∧ ¬ paLT A B → ¬ paLT Y X" (by lia :cert ((2 -1) (1 -1) (0 1) (3 1) (4 1))))
				(b #"((((pNat A ∧ pNat B) ∧ ((pNat N ∧ pNat P) ∧ (pNat M ∧ pNat R))) ∧ (pNat X ∧ pNat Y)) ∧ ((pAdd A N = P ∧ pAdd B M = R) ∧ (pAdd R N = X ∧ pAdd P M = Y))) ∧ ¬ paLT Y X → ¬ paLT A B" (by lia :cert ((1 1) (2 1) (4 1) (3 -1) (0 -1))))
				(by taut a b)))
		(theorem F yl_eq_at ((A B N P M R X Y class))
			#"(((pNat A ∧ pNat B) ∧ ((pNat N ∧ pNat P) ∧ (pNat M ∧ pNat R))) ∧ (pNat X ∧ pNat Y)) ∧ ((pAdd A N = P ∧ pAdd B M = R) ∧ (pAdd R N = X ∧ pAdd P M = Y)) → (A = B → ¬ paLT Y X ∧ ¬ paLT X Y) ∧ (¬ paLT Y X ∧ ¬ paLT X Y → A = B)"
			(proof
				(a #"((((pNat A ∧ pNat B) ∧ ((pNat N ∧ pNat P) ∧ (pNat M ∧ pNat R))) ∧ (pNat X ∧ pNat Y)) ∧ ((pAdd A N = P ∧ pAdd B M = R) ∧ (pAdd R N = X ∧ pAdd P M = Y))) ∧ A = B → ¬ paLT Y X ∧ ¬ paLT X Y" (by lia :cert (((2 -1) (1 -1) (0 1) (3 1) (4 -1)) ((3 -1) (0 -1) (1 1) (2 1) (4 1)))))
				(p #"(pNat X ∧ pNat Y) ∧ (¬ paLT X Y ∧ ¬ paLT Y X) → X = Y" yz_point)
				(b #"((((pNat A ∧ pNat B) ∧ ((pNat N ∧ pNat P) ∧ (pNat M ∧ pNat R))) ∧ (pNat X ∧ pNat Y)) ∧ ((pAdd A N = P ∧ pAdd B M = R) ∧ (pAdd R N = X ∧ pAdd P M = Y))) ∧ X = Y → A = B" (by lia :cert ((1 -1) (0 1) (2 -1) (3 1) (4 -1))))
				(by taut a p b)))
		(theorem F pub yl_of_lt ((Q wff) (A B N P M R W X Y class) (w #"yl_sum P M W") (x #"yl_sum W u1 X") (y #"yl_sum R N Y")
				(a #"Q → yl_is A N P") (b #"Q → yl_is B M R") (h #"Q → paLT A B")) #"Q → yl_le X Y"
			(proof
				(l #"(((pNat A ∧ pNat B) ∧ ((pNat N ∧ pNat P) ∧ (pNat M ∧ pNat R))) ∧ ((pNat W ∧ pNat X) ∧ pNat Y)) ∧ ((pAdd A N = P ∧ pAdd B M = R) ∧ ((pAdd P M = W ∧ pAdd W u1 = X) ∧ pAdd R N = Y)) → (paLT A B → ¬ paLT Y X) ∧ (¬ paLT Y X → paLT A B)" yl_lt_at)
				(n1 #"yl_sum W u1 X → pNat X" yl_sum_nat) (n2 #"yl_sum R N Y → pNat Y" yl_sum_nat)
				(by taut l n1 n2 w x y a b h (yl_sum P M W) (yl_sum W u1 X) (yl_sum R N Y) (yl_is A N P) (yl_is B M R) (yl_le X Y))))
		(theorem F pub yl_to_lt ((Q wff) (A B N P M R W X Y class) (w #"yl_sum P M W") (x #"yl_sum W u1 X") (y #"yl_sum R N Y")
				(a #"Q → yl_is A N P") (b #"Q → yl_is B M R") (h #"Q → yl_le X Y")) #"Q → paLT A B"
			(proof
				(l #"(((pNat A ∧ pNat B) ∧ ((pNat N ∧ pNat P) ∧ (pNat M ∧ pNat R))) ∧ ((pNat W ∧ pNat X) ∧ pNat Y)) ∧ ((pAdd A N = P ∧ pAdd B M = R) ∧ ((pAdd P M = W ∧ pAdd W u1 = X) ∧ pAdd R N = Y)) → (paLT A B → ¬ paLT Y X) ∧ (¬ paLT Y X → paLT A B)" yl_lt_at)
				(by taut l w x y a b h (yl_sum P M W) (yl_sum W u1 X) (yl_sum R N Y) (yl_is A N P) (yl_is B M R) (yl_le X Y))))
		(theorem F pub yl_of_ge ((Q wff) (A B N P M R X Y class) (x #"yl_sum R N X") (y #"yl_sum P M Y")
				(a #"Q → yl_is A N P") (b #"Q → yl_is B M R") (h #"Q → ¬ paLT A B")) #"Q → yl_le X Y"
			(proof
				(l #"(((pNat A ∧ pNat B) ∧ ((pNat N ∧ pNat P) ∧ (pNat M ∧ pNat R))) ∧ (pNat X ∧ pNat Y)) ∧ ((pAdd A N = P ∧ pAdd B M = R) ∧ (pAdd R N = X ∧ pAdd P M = Y)) → (¬ paLT A B → ¬ paLT Y X) ∧ (¬ paLT Y X → ¬ paLT A B)" yl_ge_at)
				(n1 #"yl_sum R N X → pNat X" yl_sum_nat) (n2 #"yl_sum P M Y → pNat Y" yl_sum_nat)
				(by taut l n1 n2 x y a b h (yl_sum R N X) (yl_sum P M Y) (yl_is A N P) (yl_is B M R) (yl_le X Y))))
		(theorem F pub yl_to_ge ((Q wff) (A B N P M R X Y class) (x #"yl_sum R N X") (y #"yl_sum P M Y")
				(a #"Q → yl_is A N P") (b #"Q → yl_is B M R") (h #"Q → yl_le X Y")) #"Q → ¬ paLT A B"
			(proof
				(l #"(((pNat A ∧ pNat B) ∧ ((pNat N ∧ pNat P) ∧ (pNat M ∧ pNat R))) ∧ (pNat X ∧ pNat Y)) ∧ ((pAdd A N = P ∧ pAdd B M = R) ∧ (pAdd R N = X ∧ pAdd P M = Y)) → (¬ paLT A B → ¬ paLT Y X) ∧ (¬ paLT Y X → ¬ paLT A B)" yl_ge_at)
				(by taut l x y a b h (yl_sum R N X) (yl_sum P M Y) (yl_is A N P) (yl_is B M R) (yl_le X Y))))
		(theorem F pub yl_to_le ((Q wff) (A B N P M R X Y class) (x #"yl_sum M P X") (y #"yl_sum R N Y")
				(a #"Q → yl_is A N P") (b #"Q → yl_is B M R") (h #"Q → yl_le X Y")) #"Q → yl_le A B"
			(proof
				(l #"(((pNat B ∧ pNat A) ∧ ((pNat M ∧ pNat R) ∧ (pNat N ∧ pNat P))) ∧ (pNat X ∧ pNat Y)) ∧ ((pAdd B M = R ∧ pAdd A N = P) ∧ (pAdd P M = X ∧ pAdd R N = Y)) → (¬ paLT B A → ¬ paLT Y X) ∧ (¬ paLT Y X → ¬ paLT B A)" yl_ge_at)
				(c #"pNat P ∧ pNat M → pAdd P M = pAdd M P" (Daddcom anl anr))
				(t #"pAdd P M = pAdd M P ∧ pAdd M P = X → pAdd P M = X" (mEqTrd anl anr))
				(by taut l c t x y a b h (yl_sum M P X) (yl_sum R N Y) (yl_is A N P) (yl_is B M R) (yl_le X Y) (yl_le A B))))
		(theorem F pub yl_of_eq ((Q wff) (A B N P M R X Y class) (x #"yl_sum R N X") (y #"yl_sum P M Y")
				(a #"Q → yl_is A N P") (b #"Q → yl_is B M R") (h #"Q → A = B")) #"Q → yl_le X Y ∧ yl_le Y X"
			(proof
				(l #"(((pNat A ∧ pNat B) ∧ ((pNat N ∧ pNat P) ∧ (pNat M ∧ pNat R))) ∧ (pNat X ∧ pNat Y)) ∧ ((pAdd A N = P ∧ pAdd B M = R) ∧ (pAdd R N = X ∧ pAdd P M = Y)) → (A = B → ¬ paLT Y X ∧ ¬ paLT X Y) ∧ (¬ paLT Y X ∧ ¬ paLT X Y → A = B)" yl_eq_at)
				(n1 #"yl_sum R N X → pNat X" yl_sum_nat) (n2 #"yl_sum P M Y → pNat Y" yl_sum_nat)
				(by taut l n1 n2 x y a b h (yl_sum R N X) (yl_sum P M Y) (yl_is A N P) (yl_is B M R) (yl_le X Y) (yl_le Y X))))
		(theorem F pub yl_to_eq ((Q wff) (A B N P M R X Y class) (x #"yl_sum R N X") (y #"yl_sum P M Y")
				(a #"Q → yl_is A N P") (b #"Q → yl_is B M R") (h #"Q → yl_le X Y") (k #"Q → yl_le Y X")) #"Q → A = B"
			(proof
				(l #"(((pNat A ∧ pNat B) ∧ ((pNat N ∧ pNat P) ∧ (pNat M ∧ pNat R))) ∧ (pNat X ∧ pNat Y)) ∧ ((pAdd A N = P ∧ pAdd B M = R) ∧ (pAdd R N = X ∧ pAdd P M = Y)) → (A = B → ¬ paLT Y X ∧ ¬ paLT X Y) ∧ (¬ paLT Y X ∧ ¬ paLT X Y → A = B)" yl_eq_at)
				(by taut l x y a b h k (yl_sum R N X) (yl_sum P M Y) (yl_is A N P) (yl_is B M R) (yl_le X Y) (yl_le Y X))))
		(theorem F pub yl_ne_lt ((Q wff) (A B class) (a #"Q → pNat A") (h #"Q → paLT A B")) #"Q → ¬ A = B" (proof (la_ltNe a h)))
		(theorem F pub yl_ne_gt ((Q wff) (A B class) (b #"Q → pNat B") (h #"Q → paLT B A")) #"Q → ¬ A = B" (proof (la_gtNe b h)))

		# --Words
		(theorem F pub yl_word_nat ((Q wff) (W A class) (a #"Q → yb_bits W A")) #"Q → pNat A" (proof (by taut a (yb_bits W A))))
		(theorem F pub yl_word_top ((Q wff) (W A U class) (u #"pNat U") (p #"pow2 W = ms U") (a #"Q → yb_bits W A")) #"Q → yl_le (yl_m u1 A mz) U"
			(proof
				(b #"(pNat A ∧ pNat U) ∧ paLT A (ms U) → ¬ paLT U A" ya_below_top)
				(c #"pow2 W = ms U → (paLT A (pow2 W) ↔ paLT A (ms U))" (by congr))
				(i #"pNat A → yl_is A mz (yl_m u1 A mz)" (yl_is_atom Lid))
				(z #"(pNat A ∧ pNat (yl_m u1 A mz)) ∧ pAdd A mz = yl_m u1 A mz → A = yl_m u1 A mz" yl_minus_0)
				(e #"A = yl_m u1 A mz → (paLT U A ↔ paLT U (yl_m u1 A mz))" (by congr))
				(by taut b c i z e u p a (yb_bits W A) (yl_is A mz (yl_m u1 A mz)) (yl_le (yl_m u1 A mz) U))))
		(theorem F yl_top_at ((S X Y Z U class)) #"((pNat S ∧ (pNat X ∧ pNat Y)) ∧ (pNat Z ∧ pNat U)) ∧ ((pAdd S X = Y ∧ pAdd X U = Z) ∧ ¬ paLT Z Y) → paLT S (ms U)" (proof (by lia :cert ((0 1) (2 1) (1 -1)))))
		(theorem F pub yl_word_bits ((Q wff) (W A N P U Z class) (u #"pNat U") (w #"pNat W ∧ (paLT mz W ∧ ¬ paLT u40 W)") (p #"pow2 W = ms U") (z #"yl_sum N U Z")
				(a #"Q → yl_is A N P") (h #"Q → yl_le P Z")) #"Q → yb_bits W A"
			(proof
				(t #"((pNat A ∧ (pNat N ∧ pNat P)) ∧ (pNat Z ∧ pNat U)) ∧ ((pAdd A N = P ∧ pAdd N U = Z) ∧ ¬ paLT Z P) → paLT A (ms U)" yl_top_at)
				(c #"pow2 W = ms U → (paLT A (pow2 W) ↔ paLT A (ms U))" (by congr))
				(by taut t c u w p z a h (yl_sum N U Z) (yl_is A N P) (yl_le P Z) (yb_bits W A))))
		(theorem F pub yl_word_add ((Q wff) (W A B U X Y Z class) (u #"pNat U") (p #"pow2 W = ms U") (z #"yl_sum X U Z")
				(a #"Q → yb_bits W A") (b #"Q → yb_bits W B") (s #"Q → yl_is (pAdd A B) X Y") (h #"Q → yl_le Y Z")) #"Q → yl_is (yw_add W A B) X Y"
			(proof
				(t #"((pNat (pAdd A B) ∧ (pNat X ∧ pNat Y)) ∧ (pNat Z ∧ pNat U)) ∧ ((pAdd (pAdd A B) X = Y ∧ pAdd X U = Z) ∧ ¬ paLT Z Y) → paLT (pAdd A B) (ms U)" yl_top_at)
				(c #"pow2 W = ms U → (paLT (pAdd A B) (pow2 W) ↔ paLT (pAdd A B) (ms U))" (by congr))
				(i #"yb_bits W A ∧ yb_bits W B → yb_bits W (yw_add W A B) ∧ yv_add W A B (yw_add W A B)" yw_add_is)
				(r #"(pNat (pow2 W) ∧ pNat (pAdd A B)) ∧ paLT (pAdd A B) (pow2 W) → paRem (pAdd A B) (pow2 W) (pAdd A B)" yw_rem_here)
				(n #"pNat (pow2 W)" word_powNat)
				(o #"pNat (pow2 W) → pNat (yw_add W A B) → pNat (pAdd A B) → paRem (pAdd A B) (pow2 W) (yw_add W A B) → paRem (pAdd A B) (pow2 W) (pAdd A B) → yw_add W A B = pAdd A B" word_remUnique)
				(e #"Q → yw_add W A B = pAdd A B" (by taut t c i r n o u p z a b s h (yl_sum X U Z) (yl_is (pAdd A B) X Y) (yl_le Y Z) (yb_bits W A) (yb_bits W B) (yb_bits W (yw_add W A B)) (yv_add W A B (yw_add W A B))))
				(yl_is_eq e s)))
		(theorem F yl_sub_at ((D A B N P M R X Y class))
			#"((((pNat D ∧ (pNat A ∧ pNat B)) ∧ ((pNat N ∧ pNat P) ∧ (pNat M ∧ pNat R))) ∧ (pNat X ∧ pNat Y)) ∧ ((pAdd A N = P ∧ pAdd B M = R) ∧ (pAdd N R = X ∧ pAdd P M = Y))) ∧ pAdd B D = A → pAdd D X = Y"
			(proof (by lia :cert ((3 1) (2 -1) (4 1) (0 1) (1 -1)))))
		(theorem F yl_sub_order ((A B N P M R X Y class))
			#"(((pNat A ∧ pNat B) ∧ ((pNat N ∧ pNat P) ∧ (pNat M ∧ pNat R))) ∧ (pNat X ∧ pNat Y)) ∧ (((pAdd A N = P ∧ pAdd B M = R) ∧ (pAdd N R = X ∧ pAdd P M = Y)) ∧ ¬ paLT Y X) → ¬ paLT A B"
			(proof (by lia :cert ((1 1) (2 1) (4 1) (3 -1) (0 -1)))))
		(theorem F yl_sub_swap ((A B d class)) #"(pNat B ∧ pNat d) ∧ pAdd B d = A → pAdd d B = A ∧ ¬ paLT A d" (proof (by lia :cert (((0 1)) ((0 1))))))
		(theorem F pub yl_word_sub ((Q wff) (W A B N P M R X Y class) (x #"yl_sum N R X") (y #"yl_sum P M Y")
				(a #"Q → yb_bits W A") (b #"Q → yb_bits W B") (i #"Q → yl_is A N P") (j #"Q → yl_is B M R") (h #"Q → yl_le X Y")) #"Q → yl_is (yw_sub W A B) X Y"
			(proof
				(o #"(((pNat A ∧ pNat B) ∧ ((pNat N ∧ pNat P) ∧ (pNat M ∧ pNat R))) ∧ (pNat X ∧ pNat Y)) ∧ (((pAdd A N = P ∧ pAdd B M = R) ∧ (pAdd N R = X ∧ pAdd P M = Y)) ∧ ¬ paLT Y X) → ¬ paLT A B" yl_sub_order)
				(k #"(pNat A ∧ pNat B) ∧ ¬ paLT A B → ∃ d (finiteNat d ∧ pAdd B d = A)" (!! ya_behind d))
				(f #"finiteNat d → pNat d" indNatCv)
				(s #"(pNat B ∧ pNat d) ∧ pAdd B d = A → pAdd d B = A ∧ ¬ paLT A d" yl_sub_swap)
				(wd #"(yb_bits W A ∧ pNat d) ∧ ¬ paLT A d → yb_bits W d" yz_less_bits)
				(v #"(yb_bits W A ∧ yb_bits W B) ∧ (yb_bits W d ∧ pAdd d B = A) → yw_sub W A B = d" yw_sub_known)
				(c #"yw_sub W A B = d → (yl_is (yw_sub W A B) X Y ↔ yl_is d X Y)" (by congr))
				(g #"((((pNat d ∧ (pNat A ∧ pNat B)) ∧ ((pNat N ∧ pNat P) ∧ (pNat M ∧ pNat R))) ∧ (pNat X ∧ pNat Y)) ∧ ((pAdd A N = P ∧ pAdd B M = R) ∧ (pAdd N R = X ∧ pAdd P M = Y))) ∧ pAdd B d = A → pAdd d X = Y" yl_sub_at)
				(e #"Q ∧ (finiteNat d ∧ pAdd B d = A) → yl_is (yw_sub W A B) X Y"
					(by taut f s wd v c g x y a b i j h (yl_sum N R X) (yl_sum P M Y) (yl_is A N P) (yl_is B M R) (yl_le X Y) (yb_bits W A) (yb_bits W B) (yl_is d X Y)))
				(e1 #"Q → (∃ d (finiteNat d ∧ pAdd B d = A)) → yl_is (yw_sub W A B) X Y" (!! opsElim d (exp e)))
				(by taut o k e1 x y a b i j h (yl_sum N R X) (yl_sum P M Y) (yl_is A N P) (yl_is B M R) (yl_le X Y) (yb_bits W A) (yb_bits W B))))
))
