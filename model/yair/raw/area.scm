(define-library (model yair raw area)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-suc bkM-lt bkM-mul)
		(prefix (only (model yair raw stored) F) model/yair/raw/stored:))
	(export F pow2-num)
	(begin
		# a proof of `pow2 N = 2^N`, closed
		(define (pow2-num n)
			(if (= n 0) `(Teqtr (ax_mp tu2 word_powZero) ,(bkM-suc 0))
				`(Teqtr
					(Teqtr (Teqtr (ax_mp (Teqcom ,(bkM-suc (- n 1))) word_powIdx) (ax_mp ,(bkM-nat (- n 1)) (ax_mp tu2 word_powSucc)))
						(Tmuleq1 ,(pow2-num (- n 1))))
					,(bkM-mul (expt 2 (- n 1)) 2))))
		(define F (unit "model/yair/raw/area"))
		(import-unit F model/yair/raw/stored:F)
		(def F ya_area ((M P N class) (dummy i b set)) wff
			#"((pNat P ∧ pNat N) ∧ paLT (pAdd P N) word_mod64) ∧ ∀ i (word_below N i → ∃ b (word_below word_mod8 b ∧ pr (pAdd P i) b ∈ M))")
		(def F ya_same_but ((M N S class) (dummy a b c set)) wff
			#"∀ a ∀ b (¬ a ∈ S → (pr a b ∈ N ↔ pr a b ∈ M)) ∧ ∀ a ∀ b (word_below word_mod8 b ∧ pr a b ∈ M → ∃ c (word_below word_mod8 c ∧ pr a c ∈ N))")
		(def F ya_off ((R P L U class)) wff
			#"((pNat R ∧ pNat P) ∧ (pNat L ∧ pNat U)) ∧ (¬ paLT R (pAdd P L) ∧ ¬ paLT (pAdd P U) R)")
		(def F ya_range ((X L U class)) wff
			#"(pNat X ∧ (pNat L ∧ pNat U)) ∧ (¬ paLT X L ∧ ¬ paLT U X)")
		(def F ya_apart ((P K Q L class)) wff
			#"((pNat P ∧ pNat K) ∧ (pNat Q ∧ pNat L)) ∧ (¬ paLT Q (pAdd P K) ∨ ¬ paLT P (pAdd Q L))")

		# --Bounds
		(theorem F ya_refl ((N class)) #"pNat N → ¬ paLT N N" (proof (by lia)))
		(theorem F pub ya_range_num ((G wff) (N class) (n #"pNat N")) #"G → ya_range N N N"
			(proof (a #"pNat N → ¬ paLT N N" ya_refl) (by taut n a (ya_range N N N))))
		(theorem F ya_below_top ((X U class)) #"(pNat X ∧ pNat U) ∧ paLT X (ms U) → ¬ paLT U X" (proof (by lia :cert ((0 1)))))
		(theorem F ya_zero_least ((X class)) #"pNat X → ¬ paLT X mz" (proof (by lia)))
		(theorem F pub ya_range_bits ((G wff) (W X U class) (n #"pNat U") (p #"pow2 W = ms U") (h #"G → yb_bits W X")) #"G → ya_range X mz U"
			(proof
				(a #"(pNat X ∧ pNat U) ∧ paLT X (ms U) → ¬ paLT U X" ya_below_top)
				(b #"pNat X → ¬ paLT X mz" ya_zero_least)
				(c #"pow2 W = ms U → (paLT X (pow2 W) ↔ paLT X (ms U))" (by congr))
				(z #"pNat mz" pZeroNat)
				(by taut n p h a b c z (yb_bits W X) (ya_range X mz U))))
		(theorem F pub ya_range_lt ((G wff) (X L U C V class) (n #"pNat V") (s #"ms V = C") (h #"G → ya_range X L U") (k #"G → paLT X C")) #"G → ya_range X L V"
			(proof
				(a #"(pNat X ∧ pNat V) ∧ paLT X (ms V) → ¬ paLT V X" ya_below_top)
				(c #"ms V = C → (paLT X (ms V) ↔ paLT X C)" (by congr))
				(by taut n s h k a c (ya_range X L U) (ya_range X L V))))
		(theorem F pub ya_range_ge ((G wff) (X L U C class) (n #"pNat C") (h #"G → ya_range X L U") (k #"G → ¬ paLT X C")) #"G → ya_range X C U"
			(proof (by taut n h k (ya_range X L U) (ya_range X C U))))
		(theorem F ya_sum_low ((X Y L A V class)) #"((pNat X ∧ pNat Y) ∧ (pNat L ∧ pNat A)) ∧ ((¬ paLT X L ∧ ¬ paLT Y A) ∧ pAdd L A = V) → ¬ paLT (pAdd X Y) V" (proof (by lia :cert ((0 -1) (1 1) (2 1)))))
		(theorem F ya_sum_high ((X Y U B W class)) #"((pNat X ∧ pNat Y) ∧ (pNat U ∧ pNat B)) ∧ ((¬ paLT U X ∧ ¬ paLT B Y) ∧ pAdd U B = W) → ¬ paLT W (pAdd X Y)" (proof (by lia :cert ((2 1) (1 1) (0 1)))))
		(theorem F ya_sum_nat ((A B C class)) #"(pNat A ∧ pNat B) ∧ pAdd A B = C → pNat C"
			(proof (a #"pNat A → pNat B → pNat (pAdd A B)" pAddNat) (c #"pAdd A B = C → (pNat (pAdd A B) ↔ pNat C)" (by congr)) (by taut a c)))
		(theorem F pub ya_range_add ((G wff) (X Y L U A B V W class) (l #"pAdd L A = V") (u #"pAdd U B = W") (h #"G → ya_range X L U") (k #"G → ya_range Y A B"))
			#"G → ya_range (pAdd X Y) V W"
			(proof
				(a #"((pNat X ∧ pNat Y) ∧ (pNat L ∧ pNat A)) ∧ ((¬ paLT X L ∧ ¬ paLT Y A) ∧ pAdd L A = V) → ¬ paLT (pAdd X Y) V" ya_sum_low)
				(b #"((pNat X ∧ pNat Y) ∧ (pNat U ∧ pNat B)) ∧ ((¬ paLT U X ∧ ¬ paLT B Y) ∧ pAdd U B = W) → ¬ paLT W (pAdd X Y)" ya_sum_high)
				(n1 #"(pNat L ∧ pNat A) ∧ pAdd L A = V → pNat V" ya_sum_nat)
				(n2 #"(pNat U ∧ pNat B) ∧ pAdd U B = W → pNat W" ya_sum_nat)
				(n3 #"pNat X → pNat Y → pNat (pAdd X Y)" pAddNat)
				(by taut l u h k a b n1 n2 n3 (ya_range X L U) (ya_range Y A B) (ya_range (pAdd X Y) V W))))
		# A smaller number times C is smaller
		(theorem F ya_times_at ((A B C class) (k set)) #"((pNat A ∧ pNat B) ∧ pNat C) ∧ (finiteNat k ∧ pAdd B k = A) → ¬ paLT (pMul A C) (pMul B C)"
			(proof
				(nk #"finiteNat k → pNat k" indNatCv)
				(a #"(pNat B ∧ pNat k) ∧ pNat C → pMul (pAdd B k) C = pAdd (pMul B C) (pMul k C)" (Daddmul anll anlr anr))
				(b #"pAdd B k = A → pMul (pAdd B k) C = pMul A C" (by congr))
				(m1 #"pNat B → pNat C → pNat (pMul B C)" pMulNat)
				(m2 #"pNat k → pNat C → pNat (pMul k C)" pMulNat)
				(m3 #"pNat A → pNat C → pNat (pMul A C)" pMulNat)
				(l #"((pNat (pMul B C) ∧ pNat (pMul k C)) ∧ (pNat (pMul A C) ∧ pNat (pMul (pAdd B k) C))) ∧ (pMul (pAdd B k) C = pAdd (pMul B C) (pMul k C) ∧ pMul (pAdd B k) C = pMul A C) → ¬ paLT (pMul A C) (pMul B C)" (by lia :cert ((0 -1) (1 1))))
				(n4 #"pNat (pAdd B k) → pNat C → pNat (pMul (pAdd B k) C)" pMulNat)
				(n5 #"pNat B → pNat k → pNat (pAdd B k)" pAddNat)
				(by taut nk a b m1 m2 m3 n4 n5 l)))
		(theorem F ya_behind ((A B class) (bound k set)) #"(pNat A ∧ pNat B) ∧ ¬ paLT A B → ∃ k (finiteNat k ∧ pAdd B k = A)"
			(proof (a #"(pNat A ∧ pNat B) ∧ ¬ paLT A B → word_le B A" (la_nltLe anll anlr anr)) a))
		(theorem F ya_times ((A B C class)) #"((pNat A ∧ pNat B) ∧ pNat C) ∧ ¬ paLT A B → ¬ paLT (pMul A C) (pMul B C)"
			(proof
				(a #"(pNat A ∧ pNat B) ∧ ¬ paLT A B → ∃ k (finiteNat k ∧ pAdd B k = A)" (!! ya_behind k))
				(b #"((pNat A ∧ pNat B) ∧ pNat C) ∧ (finiteNat k ∧ pAdd B k = A) → ¬ paLT (pMul A C) (pMul B C)" ya_times_at)
				(c #"finiteNat k ∧ pAdd B k = A → (pNat A ∧ pNat B) ∧ pNat C → ¬ paLT (pMul A C) (pMul B C)" (by taut b))
				(d #"(∃ k (finiteNat k ∧ pAdd B k = A)) → (pNat A ∧ pNat B) ∧ pNat C → ¬ paLT (pMul A C) (pMul B C)" (!! eex k c))
				(by taut a d)))
		(theorem F pub ya_range_mul ((G wff) (X L U C V W class) (n #"pNat C") (l #"pMul L C = V") (u #"pMul U C = W") (h #"G → ya_range X L U"))
			#"G → ya_range (pMul X C) V W"
			(proof
				(a #"((pNat X ∧ pNat L) ∧ pNat C) ∧ ¬ paLT X L → ¬ paLT (pMul X C) (pMul L C)" ya_times)
				(b #"((pNat U ∧ pNat X) ∧ pNat C) ∧ ¬ paLT U X → ¬ paLT (pMul U C) (pMul X C)" ya_times)
				(c1 #"pMul L C = V → (paLT (pMul X C) (pMul L C) ↔ paLT (pMul X C) V)" (by congr))
				(c2 #"pMul U C = W → (paLT (pMul U C) (pMul X C) ↔ paLT W (pMul X C))" (by congr))
				(n1 #"pNat L → pNat C → pNat (pMul L C)" pMulNat)
				(n2 #"pNat U → pNat C → pNat (pMul U C)" pMulNat)
				(n3 #"pNat X → pNat C → pNat (pMul X C)" pMulNat)
				(c3 #"pMul L C = V → (pNat (pMul L C) ↔ pNat V)" (by congr))
				(c4 #"pMul U C = W → (pNat (pMul U C) ↔ pNat W)" (by congr))
				(by taut n l u h a b c1 c2 c3 c4 n1 n2 n3 (ya_range X L U) (ya_range (pMul X C) V W))))
		(theorem F ya_le_lt ((X U P class)) #"((pNat X ∧ pNat U) ∧ pNat P) ∧ (¬ paLT U X ∧ paLT U P) → paLT X P" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F pub ya_range_word ((G wff) (W X L U class) (b #"yb_bits W U") (h #"G → ya_range X L U")) #"G → yb_bits W X"
			(proof
				(a #"((pNat X ∧ pNat U) ∧ pNat (pow2 W)) ∧ (¬ paLT U X ∧ paLT U (pow2 W)) → paLT X (pow2 W)" ya_le_lt)
				(p #"pNat (pow2 W)" word_powNat)
				(by taut b h a p (ya_range X L U) (yb_bits W U) (yb_bits W X))))

		# --Distances
		(theorem F ya_plus_zero ((P class)) #"pNat P → ¬ paLT P (pAdd P mz) ∧ ¬ paLT (pAdd P mz) P" (proof (by lia)))
		(theorem F pub ya_off_here ((G wff) (P class) (h #"G → pNat P")) #"G → ya_off P P mz mz"
			(proof (a #"pNat P → ¬ paLT P (pAdd P mz) ∧ ¬ paLT (pAdd P mz) P" ya_plus_zero) (z #"pNat mz" pZeroNat) (by taut h a z (ya_off P P mz mz))))
		(theorem F ya_off_low ((R P X L A V class)) #"((pNat R ∧ pNat P) ∧ (pNat X ∧ (pNat L ∧ pNat A))) ∧ ((¬ paLT R (pAdd P L) ∧ ¬ paLT X A) ∧ pAdd L A = V) → ¬ paLT (pAdd R X) (pAdd P V)" (proof (by lia :cert ((0 -1) (1 1) (2 1)))))
		(theorem F ya_off_high ((R P X U B W class)) #"((pNat R ∧ pNat P) ∧ (pNat X ∧ (pNat U ∧ pNat B))) ∧ ((¬ paLT (pAdd P U) R ∧ ¬ paLT B X) ∧ pAdd U B = W) → ¬ paLT (pAdd P W) (pAdd R X)" (proof (by lia :cert ((2 1) (1 1) (0 1)))))
		(theorem F pub ya_off_add ((G wff) (R P X L U A B V W class) (l #"pAdd L A = V") (u #"pAdd U B = W") (h #"G → ya_off R P L U") (k #"G → ya_range X A B"))
			#"G → ya_off (pAdd R X) P V W"
			(proof
				(a #"((pNat R ∧ pNat P) ∧ (pNat X ∧ (pNat L ∧ pNat A))) ∧ ((¬ paLT R (pAdd P L) ∧ ¬ paLT X A) ∧ pAdd L A = V) → ¬ paLT (pAdd R X) (pAdd P V)" ya_off_low)
				(b #"((pNat R ∧ pNat P) ∧ (pNat X ∧ (pNat U ∧ pNat B))) ∧ ((¬ paLT (pAdd P U) R ∧ ¬ paLT B X) ∧ pAdd U B = W) → ¬ paLT (pAdd P W) (pAdd R X)" ya_off_high)
				(n1 #"(pNat L ∧ pNat A) ∧ pAdd L A = V → pNat V" ya_sum_nat)
				(n2 #"(pNat U ∧ pNat B) ∧ pAdd U B = W → pNat W" ya_sum_nat)
				(n3 #"pNat R → pNat X → pNat (pAdd R X)" pAddNat)
				(by taut l u h k a b n1 n2 n3 (ya_off R P L U) (ya_range X A B) (ya_off (pAdd R X) P V W))))
		(theorem F ya_base_low ((R A B L V class)) #"((pNat R ∧ pNat A) ∧ (pNat B ∧ pNat V)) ∧ (¬ paLT R (pAdd A L) ∧ pAdd B V = L) → ¬ paLT R (pAdd (pAdd A B) V)" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F ya_base_high ((R A B U W class)) #"((pNat R ∧ pNat A) ∧ (pNat B ∧ pNat W)) ∧ (¬ paLT (pAdd A U) R ∧ pAdd B W = U) → ¬ paLT (pAdd (pAdd A B) W) R" (proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F pub ya_off_base ((G wff) (R A B L U V W class) (n #"pNat B ∧ (pNat V ∧ pNat W)") (l #"pAdd B V = L") (u #"pAdd B W = U") (h #"G → ya_off R A L U"))
			#"G → ya_off R (pAdd A B) V W"
			(proof
				(a #"((pNat R ∧ pNat A) ∧ (pNat B ∧ pNat V)) ∧ (¬ paLT R (pAdd A L) ∧ pAdd B V = L) → ¬ paLT R (pAdd (pAdd A B) V)" ya_base_low)
				(b #"((pNat R ∧ pNat A) ∧ (pNat B ∧ pNat W)) ∧ (¬ paLT (pAdd A U) R ∧ pAdd B W = U) → ¬ paLT (pAdd (pAdd A B) W) R" ya_base_high)
				(n3 #"pNat A → pNat B → pNat (pAdd A B)" pAddNat)
				(by taut n l u h a b n3 (ya_off R A L U) (ya_off R (pAdd A B) V W))))

		# --Windows that are apart
		(theorem F ya_apart_gap ((P Q R B C K E class)) #"(((pNat P ∧ pNat Q) ∧ pNat R) ∧ ((pNat B ∧ pNat C) ∧ pNat K)) ∧ ((¬ paLT (pAdd R B) P ∧ ¬ paLT Q (pAdd R C)) ∧ (pAdd B K = E ∧ ¬ paLT C E)) → ¬ paLT Q (pAdd P K)" (proof (by lia :cert ((1 1) (0 1) (2 1) (3 1)))))
		(theorem F pub ya_apart_off ((G wff) (P K Q L R A B C D E class) (n #"pNat K ∧ pNat L") (u #"pAdd B K = E") (c #"¬ paLT C E") (h #"G → ya_off P R A B") (k #"G → ya_off Q R C D"))
			#"G → ya_apart P K Q L"
			(proof
				(a #"(((pNat P ∧ pNat Q) ∧ pNat R) ∧ ((pNat B ∧ pNat C) ∧ pNat K)) ∧ ((¬ paLT (pAdd R B) P ∧ ¬ paLT Q (pAdd R C)) ∧ (pAdd B K = E ∧ ¬ paLT C E)) → ¬ paLT Q (pAdd P K)" ya_apart_gap)
				(by taut n u c h k a (ya_off P R A B) (ya_off Q R C D) (ya_apart P K Q L))))
		(theorem F pub ya_apart_swap ((G wff) (P K Q L class) (h #"G → ya_apart P K Q L")) #"G → ya_apart Q L P K"
			(proof (by taut h (ya_apart P K Q L) (ya_apart Q L P K))))
		(theorem F ya_part_low ((P K Q R I S B C E class)) #"((((pNat P ∧ pNat K) ∧ (pNat Q ∧ pNat R)) ∧ ((pNat I ∧ pNat S) ∧ (pNat B ∧ pNat C)))) ∧ ((¬ paLT Q (pAdd P K) ∧ ¬ paLT (pAdd P B) R) ∧ (¬ paLT S (pAdd Q C) ∧ (pAdd B I = E ∧ ¬ paLT K E))) → ¬ paLT S (pAdd R I)" (proof (by lia :cert ((2 1) (0 1) (1 1) (4 1) (3 1)))))
		(theorem F pub ya_apart_in ((G wff) (P K Q L R I S J A B C D E F class) (n #"pNat I ∧ pNat J") (e #"pAdd B I = E") (f #"pAdd D J = F") (k #"¬ paLT K E") (l #"¬ paLT L F")
				(h #"G → ya_apart P K Q L") (r #"G → ya_off R P A B") (s #"G → ya_off S Q C D"))
			#"G → ya_apart R I S J"
			(proof
				(a #"((((pNat P ∧ pNat K) ∧ (pNat Q ∧ pNat R)) ∧ ((pNat I ∧ pNat S) ∧ (pNat B ∧ pNat C)))) ∧ ((¬ paLT Q (pAdd P K) ∧ ¬ paLT (pAdd P B) R) ∧ (¬ paLT S (pAdd Q C) ∧ (pAdd B I = E ∧ ¬ paLT K E))) → ¬ paLT S (pAdd R I)" ya_part_low)
				(b #"((((pNat Q ∧ pNat L) ∧ (pNat P ∧ pNat S)) ∧ ((pNat J ∧ pNat R) ∧ (pNat D ∧ pNat A)))) ∧ ((¬ paLT P (pAdd Q L) ∧ ¬ paLT (pAdd Q D) S) ∧ (¬ paLT R (pAdd P A) ∧ (pAdd D J = F ∧ ¬ paLT L F))) → ¬ paLT R (pAdd S J)" ya_part_low)
				(by taut n e f k l h r s a b (ya_apart P K Q L) (ya_off R P A B) (ya_off S Q C D) (ya_apart R I S J))))

		# --Areas
		(theorem F ya_area_parts ((M P N class) (j set) (bound b set)) #"ya_area M P N → word_below N j → ∃ b (word_below word_mod8 b ∧ pr (pAdd P j) b ∈ M)"
			(proof
				(a #"ya_area M P N → ((pNat P ∧ pNat N) ∧ paLT (pAdd P N) word_mod64) ∧ ∀ i (word_below N i → ∃ b (word_below word_mod8 b ∧ pr (pAdd P i) b ∈ M))" Lid)
				(b1 #"ya_area M P N → ∀ i (word_below N i → ∃ b (word_below word_mod8 b ∧ pr (pAdd P i) b ∈ M))" (by taut a))
				(by inst b1 j)))
		(theorem F ya_area_size ((M P N class)) #"ya_area M P N → (pNat P ∧ pNat N) ∧ paLT (pAdd P N) word_mod64"
			(proof
				(a #"ya_area M P N → ((pNat P ∧ pNat N) ∧ paLT (pAdd P N) word_mod64) ∧ ∀ i (word_below N i → ∃ b (word_below word_mod8 b ∧ pr (pAdd P i) b ∈ M))" Lid)
				(by taut a)))
		(theorem F ya_area_of ((G wff) (M P N class) (bound i b set) (s #"G → (pNat P ∧ pNat N) ∧ paLT (pAdd P N) word_mod64") (h #"G → word_below N i → ∃ b (word_below word_mod8 b ∧ pr (pAdd P i) b ∈ M)")) #"G → ya_area M P N"
			(proof
				(a #"G → ∀ i (word_below N i → ∃ b (word_below word_mod8 b ∧ pr (pAdd P i) b ∈ M))" (!! iald i h))
				(b1 #"G → ((pNat P ∧ pNat N) ∧ paLT (pAdd P N) word_mod64) ∧ ∀ i (word_below N i → ∃ b (word_below word_mod8 b ∧ pr (pAdd P i) b ∈ M))" (iand s a))
				b1))
		(theorem F ya_index_first ((P R U class) (k set)) #"((pNat P ∧ pNat R) ∧ (pNat U ∧ pNat k)) ∧ (¬ paLT (pAdd P U) R ∧ pAdd P k = R) → ¬ paLT U k" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F ya_index_sum ((N U K E class) (k i set)) #"((pNat N ∧ pNat U) ∧ (pNat K ∧ (pNat k ∧ pNat i))) ∧ ((¬ paLT U k ∧ pAdd U K = E) ∧ (¬ paLT N E ∧ paLT i K)) → paLT (pAdd k i) N" (proof (by lia :cert ((1 1) (3 1) (0 1) (2 1)))))
		(theorem F ya_index_low ((P N R U K E class) (k i j set))
			#"(((pNat P ∧ pNat N) ∧ (pNat R ∧ pNat U)) ∧ (pNat K ∧ (pNat k ∧ pNat i))) ∧ (((¬ paLT (pAdd P U) R ∧ pAdd U K = E) ∧ (¬ paLT N E ∧ paLT i K)) ∧ (pAdd P k = R ∧ j = pAdd k i)) → paLT j N"
			(proof
				(a #"((pNat P ∧ pNat R) ∧ (pNat U ∧ pNat k)) ∧ (¬ paLT (pAdd P U) R ∧ pAdd P k = R) → ¬ paLT U k" ya_index_first)
				(b #"((pNat N ∧ pNat U) ∧ (pNat K ∧ (pNat k ∧ pNat i))) ∧ ((¬ paLT U k ∧ pAdd U K = E) ∧ (¬ paLT N E ∧ paLT i K)) → paLT (pAdd k i) N" ya_index_sum)
				(c #"j = pAdd k i → (paLT j N ↔ paLT (pAdd k i) N)" (by congr))
				(by taut a b c)))
		(theorem F ya_index_is ((P R class) (k i j set)) #"((pNat P ∧ pNat R) ∧ (pNat k ∧ pNat i)) ∧ (pAdd P k = R ∧ j = pAdd k i) → pAdd P j = pAdd R i" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F ya_index_in ((P N R U K E class) (k i j set))
			#"(((pNat P ∧ pNat N) ∧ (pNat R ∧ pNat U)) ∧ (pNat K ∧ (pNat k ∧ pNat i))) ∧ (((¬ paLT (pAdd P U) R ∧ pAdd U K = E) ∧ (¬ paLT N E ∧ paLT i K)) ∧ (pAdd P k = R ∧ j = pAdd k i)) → paLT j N ∧ pAdd P j = pAdd R i"
			(proof
				(a #"(((pNat P ∧ pNat N) ∧ (pNat R ∧ pNat U)) ∧ (pNat K ∧ (pNat k ∧ pNat i))) ∧ (((¬ paLT (pAdd P U) R ∧ pAdd U K = E) ∧ (¬ paLT N E ∧ paLT i K)) ∧ (pAdd P k = R ∧ j = pAdd k i)) → paLT j N" ya_index_low)
				(b #"((pNat P ∧ pNat R) ∧ (pNat k ∧ pNat i)) ∧ (pAdd P k = R ∧ j = pAdd k i) → pAdd P j = pAdd R i" ya_index_is)
				(by taut a b)))
		(theorem F ya_area_top ((P N R U K E class))
			#"(((pNat P ∧ pNat N) ∧ (pNat R ∧ pNat U)) ∧ pNat K) ∧ (((¬ paLT (pAdd P U) R ∧ pAdd U K = E) ∧ ¬ paLT N E) ∧ paLT (pAdd P N) word_mod64) → paLT (pAdd R K) word_mod64"
			(proof (by lia :cert ((1 1) (0 1) (3 1) (2 1)))))
		(theorem F ya_off_least ((R P L class)) #"((pNat R ∧ pNat P) ∧ pNat L) ∧ ¬ paLT R (pAdd P L) → ¬ paLT R P" (proof (by lia :cert ((0 1)))))
		(theorem F ya_area_part ((M P N R L U K E class) (i set) (bound k j b set))
			#"((ya_area M P N ∧ ya_off R P L U) ∧ (pNat K ∧ (pAdd U K = E ∧ ¬ paLT N E))) ∧ word_below K i → ∃ b (word_below word_mod8 b ∧ pr (pAdd R i) b ∈ M)"
			(proof
				(s #"ya_area M P N → (pNat P ∧ pNat N) ∧ paLT (pAdd P N) word_mod64" ya_area_size)
				(p #"ya_area M P N → word_below N j → ∃ b (word_below word_mod8 b ∧ pr (pAdd P j) b ∈ M)" (!! ya_area_parts b))
				(l #"((pNat R ∧ pNat P) ∧ pNat L) ∧ ¬ paLT R (pAdd P L) → ¬ paLT R P" ya_off_least)
				(x #"(((pNat P ∧ pNat N) ∧ (pNat R ∧ pNat U)) ∧ (pNat K ∧ (pNat k ∧ pNat i))) ∧ (((¬ paLT (pAdd P U) R ∧ pAdd U K = E) ∧ (¬ paLT N E ∧ paLT i K)) ∧ (pAdd P k = R ∧ j = pAdd k i)) → paLT j N ∧ pAdd P j = pAdd R i" ya_index_in)
				(b1 #"word_below N j ↔ finiteNat j ∧ paLT j N" Lbiid)
				(b2 #"word_below K i ↔ finiteNat i ∧ paLT i K" Lbiid)
				(nk #"finiteNat k → pNat k" indNatCv)
				(ni #"finiteNat i → pNat i" indNatCv)
				(c #"pAdd P j = pAdd R i → ((∃ b (word_below word_mod8 b ∧ pr (pAdd P j) b ∈ M)) ↔ (∃ b (word_below word_mod8 b ∧ pr (pAdd R i) b ∈ M)))" (by congr))
				(n #"pNat k → pNat i → pNat (pAdd k i)" pAddNat)
				(t #"((((ya_area M P N ∧ ya_off R P L U) ∧ (pNat K ∧ (pAdd U K = E ∧ ¬ paLT N E))) ∧ word_below K i) ∧ (finiteNat k ∧ pAdd P k = R)) ∧ (finiteNat j ∧ j = pAdd k i) → ∃ b (word_below word_mod8 b ∧ pr (pAdd R i) b ∈ M)"
					(by taut s p x b1 b2 nk ni c (ya_off R P L U)))
				(g #"(((ya_area M P N ∧ ya_off R P L U) ∧ (pNat K ∧ (pAdd U K = E ∧ ¬ paLT N E))) ∧ word_below K i) ∧ (finiteNat k ∧ pAdd P k = R) → pNat (pAdd k i)" (by taut b2 nk ni n))
				(t1 #"(((ya_area M P N ∧ ya_off R P L U) ∧ (pNat K ∧ (pAdd U K = E ∧ ¬ paLT N E))) ∧ word_below K i) ∧ (finiteNat k ∧ pAdd P k = R) → ∃ b (word_below word_mod8 b ∧ pr (pAdd R i) b ∈ M)" (!! opsUseNat j g t))
				(t2 #"finiteNat k ∧ pAdd P k = R → ((ya_area M P N ∧ ya_off R P L U) ∧ (pNat K ∧ (pAdd U K = E ∧ ¬ paLT N E))) ∧ word_below K i → ∃ b (word_below word_mod8 b ∧ pr (pAdd R i) b ∈ M)" (by taut t1))
				(t3 #"(∃ k (finiteNat k ∧ pAdd P k = R)) → ((ya_area M P N ∧ ya_off R P L U) ∧ (pNat K ∧ (pAdd U K = E ∧ ¬ paLT N E))) ∧ word_below K i → ∃ b (word_below word_mod8 b ∧ pr (pAdd R i) b ∈ M)" (!! eex k t2))
				(w #"(pNat R ∧ pNat P) ∧ ¬ paLT R P → ∃ k (finiteNat k ∧ pAdd P k = R)" (!! ya_behind k))
				(by taut t3 w l s (ya_off R P L U))))
		(theorem F pub ya_area_in ((G wff) (M P N R L U K E class) (n #"pNat K") (e #"pAdd U K = E") (l #"¬ paLT N E") (h #"G → ya_area M P N") (r #"G → ya_off R P L U")) #"G → ya_area M R K"
			(proof
				(s #"ya_area M P N → (pNat P ∧ pNat N) ∧ paLT (pAdd P N) word_mod64" ya_area_size)
				(t #"(((pNat P ∧ pNat N) ∧ (pNat R ∧ pNat U)) ∧ pNat K) ∧ (((¬ paLT (pAdd P U) R ∧ pAdd U K = E) ∧ ¬ paLT N E) ∧ paLT (pAdd P N) word_mod64) → paLT (pAdd R K) word_mod64" ya_area_top)
				(a #"(ya_area M P N ∧ ya_off R P L U) ∧ (pNat K ∧ (pAdd U K = E ∧ ¬ paLT N E)) → (pNat R ∧ pNat K) ∧ paLT (pAdd R K) word_mod64" (by taut s t (ya_off R P L U)))
				(p #"((ya_area M P N ∧ ya_off R P L U) ∧ (pNat K ∧ (pAdd U K = E ∧ ¬ paLT N E))) ∧ word_below K i → ∃ b (word_below word_mod8 b ∧ pr (pAdd R i) b ∈ M)" (!! ya_area_part k j b))
				(q #"(ya_area M P N ∧ ya_off R P L U) ∧ (pNat K ∧ (pAdd U K = E ∧ ¬ paLT N E)) → ya_area M R K" (!! ya_area_of i b a (exp p)))
				(by taut n e l h r q)))
		(theorem F ya_top_ok ((P K class)) #"(pNat P ∧ pNat K) ∧ paLT (pAdd P K) word_mod64 → ¬ paLT word_mod64 (pAdd P K)" (proof (by lia :cert ((0 1)))))
		(theorem F pub ya_area_access ((M P K class)) #"ym_size K → ya_area M P K → ym_access P K u1 ord_na"
			(proof
				(s #"ya_area M P K → (pNat P ∧ pNat K) ∧ paLT (pAdd P K) word_mod64" ya_area_size)
				(t #"(pNat P ∧ pNat K) ∧ paLT (pAdd P K) word_mod64 → ¬ paLT word_mod64 (pAdd P K)" ya_top_ok)
				(a #"ym_size K → pNat P → ¬ paLT word_mod64 (pAdd P K) → ym_access P K u1 ord_na" yf_access)
				(by taut s t a)))
		(theorem F ya_defined ((M A class) (b set)) #"yi_memory M ∧ pNat A → pr A b ∈ M → value_defined M A"
			(proof
				(e #"yi_memory M → yi_pairs M ∧ yi_env M" Lid)
				(d #"yi_env M → bytes_at M c b → value_defined M c" yi_defined)
				(x #"bytes_at M c b ↔ pr c b ∈ M" xEdge)
				(c1 #"c = A → (pr c b ∈ M ↔ pr A b ∈ M)" (by congr))
				(c2 #"c = A → (value_defined M c ↔ value_defined M A)" (by congr))
				(k #"(yi_memory M ∧ pNat A) ∧ (finiteNat c ∧ c = A) → pr A b ∈ M → value_defined M A" (by taut e d x c1 c2))
				(!! opsUseNat c anr k)))
		(theorem F pub ya_area_mapped ((M P K class)) #"yi_memory M → ya_area M P K → ym_mapped M P K"
			(proof
				(s #"ya_area M P K → (pNat P ∧ pNat K) ∧ paLT (pAdd P K) word_mod64" ya_area_size)
				(p #"ya_area M P K → word_below K i → ∃ b (word_below word_mod8 b ∧ pr (pAdd P i) b ∈ M)" (!! ya_area_parts b))
				(d #"yi_memory M ∧ pNat (pAdd P i) → pr (pAdd P i) b ∈ M → value_defined M (pAdd P i)" ya_defined)
				(n1 #"word_below K i → pNat i" (word_belowNat Lid))
				(n2 #"pNat P → pNat i → pNat (pAdd P i)" pAddNat)
				(k1 #"word_below word_mod8 b ∧ pr (pAdd P i) b ∈ M → yi_memory M ∧ pNat (pAdd P i) → value_defined M (pAdd P i)" (by taut d))
				(k2 #"(∃ b (word_below word_mod8 b ∧ pr (pAdd P i) b ∈ M)) → yi_memory M ∧ pNat (pAdd P i) → value_defined M (pAdd P i)" (!! eex b k1))
				(k3 #"yi_memory M ∧ ya_area M P K → word_below K i → value_defined M (pAdd P i)" (by taut s p n1 n2 k2))
				(k4 #"yi_memory M ∧ ya_area M P K → ∀ i (word_below K i → value_defined M (pAdd P i))" (!! iald i k3))
				(k5 #"yi_memory M ∧ ya_area M P K → ym_mapped M P K" k4)
				(exp k5)))
		(theorem F ya_address_lt ((P N R U class)) #"((pNat P ∧ pNat N) ∧ (pNat R ∧ pNat U)) ∧ ((¬ paLT (pAdd P U) R ∧ ¬ paLT N U) ∧ paLT (pAdd P N) word_mod64) → paLT R word_mod64" (proof (by lia :cert ((0 1) (1 1) (2 1)))))
		(theorem F ya_pow64 () #"pow2 u40 = word_mod64" (pow2-num 64))
		(theorem F ya_width64 () #"(pNat u40 ∧ paLT mz u40) ∧ ¬ paLT u40 u40" `(iani (iani ,(bkM-nat 64) ,(bkM-lt 0 64)) (ordIrrefl ,(bkM-nat 64))))
		(theorem F pub ya_area_address ((G wff) (M P N R L U class) (k #"¬ paLT N U") (h #"G → ya_area M P N") (r #"G → ya_off R P L U")) #"G → yb_bits u40 R"
			(proof
				(s #"ya_area M P N → (pNat P ∧ pNat N) ∧ paLT (pAdd P N) word_mod64" ya_area_size)
				(t #"((pNat P ∧ pNat N) ∧ (pNat R ∧ pNat U)) ∧ ((¬ paLT (pAdd P U) R ∧ ¬ paLT N U) ∧ paLT (pAdd P N) word_mod64) → paLT R word_mod64" ya_address_lt)
				(p #"pow2 u40 = word_mod64" ya_pow64)
				(c #"pow2 u40 = word_mod64 → (paLT R (pow2 u40) ↔ paLT R word_mod64)" (by congr))
				(w #"(pNat u40 ∧ paLT mz u40) ∧ ¬ paLT u40 u40" ya_width64)
				(by taut k h r s t p c w (ya_off R P L U) (yb_bits u40 R))))

		# --Changes
		(theorem F ya_same_at ((M N S class) (a b set)) #"ya_same_but M N S → ¬ a ∈ S → (pr a b ∈ N ↔ pr a b ∈ M)"
			(proof
				(d #"ya_same_but M N S → ∀ a1 ∀ b1 (¬ a1 ∈ S → (pr a1 b1 ∈ N ↔ pr a1 b1 ∈ M)) ∧ ∀ a1 ∀ b1 (word_below word_mod8 b1 ∧ pr a1 b1 ∈ M → ∃ c (word_below word_mod8 c ∧ pr a1 c ∈ N))" Lid)
				(e #"ya_same_but M N S → ∀ a1 ∀ b1 (¬ a1 ∈ S → (pr a1 b1 ∈ N ↔ pr a1 b1 ∈ M))" (by taut d))
				(by inst e a b)))
		(theorem F ya_same_octet ((M N S class) (a b set) (bound c set)) #"ya_same_but M N S → word_below word_mod8 b ∧ pr a b ∈ M → ∃ c (word_below word_mod8 c ∧ pr a c ∈ N)"
			(proof
				(d #"ya_same_but M N S → ∀ a1 ∀ b1 (¬ a1 ∈ S → (pr a1 b1 ∈ N ↔ pr a1 b1 ∈ M)) ∧ ∀ a1 ∀ b1 (word_below word_mod8 b1 ∧ pr a1 b1 ∈ M → ∃ c (word_below word_mod8 c ∧ pr a1 c ∈ N))" Lid)
				(e #"ya_same_but M N S → ∀ a1 ∀ b1 (word_below word_mod8 b1 ∧ pr a1 b1 ∈ M → ∃ c (word_below word_mod8 c ∧ pr a1 c ∈ N))" (by taut d))
				(by inst e a b)))
		(theorem F ya_same_of ((G wff) (M N S class) (bound a b c set) (h #"G → ¬ a ∈ S → (pr a b ∈ N ↔ pr a b ∈ M)") (k #"G → word_below word_mod8 b ∧ pr a b ∈ M → ∃ c (word_below word_mod8 c ∧ pr a c ∈ N)"))
			#"G → ya_same_but M N S"
			(proof
				(e #"G → ∀ a ∀ b (¬ a ∈ S → (pr a b ∈ N ↔ pr a b ∈ M))" (!! iald a (!! iald b h)))
				(f #"G → ∀ a ∀ b (word_below word_mod8 b ∧ pr a b ∈ M → ∃ c (word_below word_mod8 c ∧ pr a c ∈ N))" (!! iald a (!! iald b k)))
				(d #"G → ∀ a ∀ b (¬ a ∈ S → (pr a b ∈ N ↔ pr a b ∈ M)) ∧ ∀ a ∀ b (word_below word_mod8 b ∧ pr a b ∈ M → ∃ c (word_below word_mod8 c ∧ pr a c ∈ N))" (iand e f))
				d))
		(theorem F ya_area_same_at ((M N S P class) (i set) (bound a b c set)) #"ya_same_but M N S ∧ pNat (pAdd P i) → (∃ b (word_below word_mod8 b ∧ pr (pAdd P i) b ∈ M)) → ∃ c (word_below word_mod8 c ∧ pr (pAdd P i) c ∈ N)"
			(proof
				(o #"ya_same_but M N S → word_below word_mod8 b ∧ pr a b ∈ M → ∃ c (word_below word_mod8 c ∧ pr a c ∈ N)" (!! ya_same_octet c))
				(c1 #"a = pAdd P i → (pr a b ∈ M ↔ pr (pAdd P i) b ∈ M)" (by congr))
				(c2 #"a = pAdd P i → ((∃ c (word_below word_mod8 c ∧ pr a c ∈ N)) ↔ (∃ c (word_below word_mod8 c ∧ pr (pAdd P i) c ∈ N)))" (by congr))
				(k1 #"(ya_same_but M N S ∧ pNat (pAdd P i)) ∧ (finiteNat a ∧ a = pAdd P i) → word_below word_mod8 b ∧ pr (pAdd P i) b ∈ M → ∃ c (word_below word_mod8 c ∧ pr (pAdd P i) c ∈ N)" (by taut o c1 c2))
				(k2 #"ya_same_but M N S ∧ pNat (pAdd P i) → word_below word_mod8 b ∧ pr (pAdd P i) b ∈ M → ∃ c (word_below word_mod8 c ∧ pr (pAdd P i) c ∈ N)" (!! opsUseNat a anr k1))
				(!! opsElim b k2)))
		(theorem F pub ya_area_same ((G wff) (M N S P K class) (h #"G → ya_same_but M N S") (r #"G → ya_area M P K")) #"G → ya_area N P K"
			(proof
				(s #"ya_area M P K → (pNat P ∧ pNat K) ∧ paLT (pAdd P K) word_mod64" ya_area_size)
				(p #"ya_area M P K → word_below K i → ∃ b (word_below word_mod8 b ∧ pr (pAdd P i) b ∈ M)" (!! ya_area_parts b))
				(q #"ya_same_but M N S ∧ pNat (pAdd P i) → (∃ b (word_below word_mod8 b ∧ pr (pAdd P i) b ∈ M)) → ∃ c (word_below word_mod8 c ∧ pr (pAdd P i) c ∈ N)" (!! ya_area_same_at a b c))
				(n1 #"word_below K i → pNat i" (word_belowNat Lid))
				(n2 #"pNat P → pNat i → pNat (pAdd P i)" pAddNat)
				(k #"G → word_below K i → ∃ c (word_below word_mod8 c ∧ pr (pAdd P i) c ∈ N)" (by taut h r s p q n1 n2))
				(z #"G → (pNat P ∧ pNat K) ∧ paLT (pAdd P K) word_mod64" (by taut r s))
				(!! ya_area_of i c z k)))
		(theorem F pub ya_same_here ((G wff) (M class)) #"G → ya_same_but M M empty_class"
			(proof
				(e #"G → ¬ a ∈ empty_class → (pr a b ∈ M ↔ pr a b ∈ M)" (by taut))
				(b0 #"word_below word_mod8 b ∧ pr a b ∈ M → word_below word_mod8 b ∧ pr a b ∈ M" Lid)
				(b1 #"word_below word_mod8 b ∧ pr a b ∈ M → ∃ c (word_below word_mod8 c ∧ pr a c ∈ M)" (by exi b0 b))
				(b2 #"G → word_below word_mod8 b ∧ pr a b ∈ M → ∃ c (word_below word_mod8 c ∧ pr a c ∈ M)" (by taut b1))
				(!! ya_same_of a b c e b2)))))
