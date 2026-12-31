# What a walk needs of the state at the start of a block: parts of memory, the words in them and what stores leave of these, and words as sums
(define-library (backend baseline proof state)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-suc)
		(only (model yair raw area) pow2-num)
		(only (core form) assert-text)
		(only (backend baseline proof number-proofs) num)
		(only (backend baseline proof walk) term->text)
		(prefix (only (backend baseline proof linear) F) backend/baseline/proof/linear:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/state"))
		(import-unit F backend/baseline/proof/linear:F)

		# --Parts of memory
		(def F yv_piece ((M X Y class) (dummy n set)) wff #"∃ n (ya_area M X n ∧ pAdd X n = Y)")
		(theorem F yv_piece_whole_at ((bound k j set) (Q wff) (M X N Y class) (n #"pNat N") (h #"Q → ya_area M X N") (e #"Q → pAdd X N = Y")) #"Q → yv_piece M X Y"
			(proof
				(c #"k = N → (ya_area M X k ∧ pAdd X k = Y ↔ ya_area M X N ∧ pAdd X N = Y)" (by congr))
				(t #"Q ∧ (finiteNat k ∧ k = N) → ya_area M X k ∧ pAdd X k = Y" (by taut h e c))
				(t1 #"Q ∧ (finiteNat k ∧ k = N) → ∃ j (ya_area M X j ∧ pAdd X j = Y)" (by exi t k))
				(t2 #"Q → ∃ j (ya_area M X j ∧ pAdd X j = Y)" (!! opsUseNat k (La1i n) t1))
				t2))
		(theorem F pub yv_piece_whole ((Q wff) (M X N Y class) (n #"pNat N") (h #"Q → ya_area M X N") (e #"Q → pAdd X N = Y")) #"Q → yv_piece M X Y"
			(proof (!! yv_piece_whole_at i j n h e)))
		(theorem F yv_piece_in_at ((X R Y K class) (n k set))
			#"(((pNat X ∧ pNat n) ∧ (pNat R ∧ pNat K)) ∧ pNat k) ∧ ((pAdd X n = Y ∧ pAdd X k = R) ∧ ¬ paLT Y (pAdd R K)) → (¬ paLT R (pAdd X k) ∧ ¬ paLT (pAdd X k) R) ∧ ¬ paLT n (pAdd k K)"
			(proof (by lia :cert ((((1 1)) ((1 -1))) ((2 1) (1 1) (0 -1))))))
		(theorem F yv_area_in ((M P N R K class) (k set)) #"(ya_area M P N ∧ ya_off R P k k) ∧ (pNat K ∧ ¬ paLT N (pAdd k K)) → ya_area M R K"
			(proof
				(e #"pAdd k K = pAdd k K" mEqId)
				(s #"ya_area M P N → (pNat P ∧ pNat N) ∧ paLT (pAdd P N) word_mod64" ya_area_size)
				(t #"(((pNat P ∧ pNat N) ∧ (pNat R ∧ pNat k)) ∧ pNat K) ∧ (((¬ paLT (pAdd P k) R ∧ pAdd k K = pAdd k K) ∧ ¬ paLT N (pAdd k K)) ∧ paLT (pAdd P N) word_mod64) → paLT (pAdd R K) word_mod64" ya_area_top)
				(a #"(ya_area M P N ∧ ya_off R P k k) ∧ (pNat K ∧ ¬ paLT N (pAdd k K)) → (pNat R ∧ pNat K) ∧ paLT (pAdd R K) word_mod64" (by taut e s t (ya_off R P k k)))
				(p #"((ya_area M P N ∧ ya_off R P k k) ∧ (pNat K ∧ (pAdd k K = pAdd k K ∧ ¬ paLT N (pAdd k K)))) ∧ word_below K i → ∃ b (word_below word_mod8 b ∧ pr (pAdd R i) b ∈ M)" (!! ya_area_part l j b))
				(q #"(ya_area M P N ∧ ya_off R P k k) ∧ (pNat K ∧ ¬ paLT N (pAdd k K)) → word_below K i → ∃ b (word_below word_mod8 b ∧ pr (pAdd R i) b ∈ M)" (by taut e p))
				(!! ya_area_of i b a q)))
		(theorem F pub yv_piece_by ((Q wff) (M X Y R K class) (c #"Q → pNat K") (h #"Q → yv_piece M X Y") (r #"Q → pNat R") (l #"Q → ¬ paLT R X") (u #"Q → ¬ paLT Y (pAdd R K)")) #"Q → ya_area M R K"
			(proof
				(s #"ya_area M X n → (pNat X ∧ pNat n) ∧ paLT (pAdd X n) word_mod64" ya_area_size)
				(w #"(pNat R ∧ pNat X) ∧ ¬ paLT R X → ∃ k (finiteNat k ∧ pAdd X k = R)" (!! ya_behind k))
				(f #"finiteNat k → pNat k" indNatCv)
				(o #"(((pNat X ∧ pNat n) ∧ (pNat R ∧ pNat K)) ∧ pNat k) ∧ ((pAdd X n = Y ∧ pAdd X k = R) ∧ ¬ paLT Y (pAdd R K)) → (¬ paLT R (pAdd X k) ∧ ¬ paLT (pAdd X k) R) ∧ ¬ paLT n (pAdd k K)" yv_piece_in_at)
				(a #"(ya_area M X n ∧ ya_off R X k k) ∧ (pNat K ∧ ¬ paLT n (pAdd k K)) → ya_area M R K" yv_area_in)
				(k1 #"(Q ∧ (ya_area M X n ∧ pAdd X n = Y)) ∧ (finiteNat k ∧ pAdd X k = R) → ya_area M R K" (by taut c r u s f o a (ya_off R X k k)))
				(k2 #"Q ∧ (ya_area M X n ∧ pAdd X n = Y) → (∃ k (finiteNat k ∧ pAdd X k = R)) → ya_area M R K" (!! opsElim k (exp k1)))
				(k3 #"Q ∧ (ya_area M X n ∧ pAdd X n = Y) → ya_area M R K" (by taut k2 w s r l))
				(k4 #"Q → (∃ n (ya_area M X n ∧ pAdd X n = Y)) → ya_area M R K" (!! opsElim n (exp k3)))
				(h1 #"Q → ∃ n (ya_area M X n ∧ pAdd X n = Y)" h)
				(by taut k4 h1)))
		(theorem F pub yv_piece_in ((Q wff) (M X Y R K class) (c #"pNat K") (h #"Q → yv_piece M X Y") (r #"Q → pNat R") (l #"Q → ¬ paLT R X") (u #"Q → ¬ paLT Y (pAdd R K)")) #"Q → ya_area M R K"
			(proof (yv_piece_by (La1i c) h r l u)))
		(theorem F pub yv_piece_same ((Q wff) (M N S X Y class) (s #"Q → ya_same_but M N S") (h #"Q → yv_piece M X Y")) #"Q → yv_piece N X Y"
			(proof
				(a #"ya_same_but M N S ∧ ya_area M X n → ya_area N X n" (ya_area_same anl anr))
				(b #"ya_same_but M N S → ya_area M X n ∧ pAdd X n = Y → ya_area N X n ∧ pAdd X n = Y" (by taut a))
				(c #"ya_same_but M N S → (∃ n (ya_area M X n ∧ pAdd X n = Y)) → ∃ n (ya_area N X n ∧ pAdd X n = Y)" (!! eximd n b))
				(h1 #"Q → ∃ n (ya_area M X n ∧ pAdd X n = Y)" h)
				(r #"Q → ∃ n (ya_area N X n ∧ pAdd X n = Y)" (by taut c s h1))
				r))
		(theorem F pub yv_apart_below ((Q wff) (P K R L class) (k #"pNat K") (l #"pNat L") (p #"Q → pNat P") (r #"Q → pNat R") (h #"Q → ¬ paLT R (pAdd P K)")) #"Q → ya_apart P K R L"
			(proof (by taut k l p r h (ya_apart P K R L))))
		(theorem F pub yv_apart_above ((Q wff) (P K R L class) (k #"pNat K") (l #"pNat L") (p #"Q → pNat P") (r #"Q → pNat R") (h #"Q → ¬ paLT P (pAdd R L)")) #"Q → ya_apart P K R L"
			(proof (by taut k l p r h (ya_apart P K R L))))

		# --Words of memory
		(theorem F yv_word_one ((M R V W class)) #"ya_word M R u8 V ∧ ya_word M R u8 W → V = W"
			(proof
				(n #"pNat u8" yz_nat8)
				(j #"pNat u8 → yb_bits (pMul u8 u8) V → yb_bits (pMul u8 u8) W → mem_raw_le u8 V = mem_raw_le u8 W → V = W" yo_leInj)
				(t #"bytes_slice M R u8 = mem_raw_le u8 V ∧ bytes_slice M R u8 = mem_raw_le u8 W → mem_raw_le u8 V = mem_raw_le u8 W" (mEqTrd (opsSym anl) anr))
				(by taut n j t (ya_word M R u8 V) (ya_word M R u8 W))))
		(theorem F pub yv_get_word ((Q wff) (M R V class) (m #"Q → yi_memory M") (a #"Q → ya_area M R u8") (w #"Q → ya_word M R u8 V")) #"Q → yw_get M R = V"
			(proof (g #"Q → ya_word M R u8 (yw_get M R)" (yz_get m a)) (o #"ya_word M R u8 (yw_get M R) ∧ ya_word M R u8 V → yw_get M R = V" yv_word_one) (by taut g o w)))
		(theorem F pub yv_get_same ((Q wff) (M N S R class) (m #"Q → yi_memory M") (n #"Q → yi_memory N") (s #"Q → ya_same_but M N S") (a #"Q → ya_area M R u8") (o #"Q → ya_out S R u8")) #"Q → yw_get N R = yw_get M R"
			(proof (yv_get_word n (ya_area_same s a) (ya_word_same s o (yz_get m a)))))
		(theorem F pub yv_word_is ((Q wff) (M R V W class) (e #"Q → V = W") (h #"Q → ya_word M R u8 V")) #"Q → ya_word M R u8 W"
			(proof (c #"V = W → (ya_word M R u8 V ↔ ya_word M R u8 W)" (by congr)) (by taut c e h)))

		# --Words of 64 bits as sums
		(theorem F yv_top () #"pow2 u40 = ms (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			(list 'Teqtr (pow2-num 64) (list 'Teqcom (bkM-suc (- (expt 2 64) 1)))))
		# yv_pow_K: 2 to the K
		(define F
			(fold
				(λ (F k)
					(let ((name (string->symbol (string-append "yv_pow_" (number->string k)))) (n (λ (n) (term->text (num n)))))
						(put F 'decls (cons (list 'theorem name 'local (assert-text "theorem" name '() (string-append "pow2 (" (n k) ") = " (n (expt 2 k)))) (cons (pow2-num k) '())) (get F 'decls '())))))
				F (append (iota 1 1 13) '(16 32 60))))
		(theorem F pub yv_off ((Q wff) (R P L U class) (r #"Q → pNat R") (p #"Q → pNat P") (l #"pNat L") (u #"pNat U") (h #"Q → ¬ paLT R (pAdd P L)") (k #"Q → ¬ paLT (pAdd P U) R")) #"Q → ya_off R P L U"
			(proof (by taut r p l u h k (ya_off R P L U))))
		(theorem F pub yv_width () #"pNat u40 ∧ (paLT mz u40 ∧ ¬ paLT u40 u40)" (proof (w #"(pNat u40 ∧ paLT mz u40) ∧ ¬ paLT u40 u40" ya_width64) (by taut w)))
		(theorem F pub yv_word_shl ((Q wff) (W K C A U X Y Z class) (u #"pNat U") (p #"pow2 W = ms U") (k #"pNat K") (c #"pow2 K = C") (z #"yl_sum X U Z")
				(a #"Q → yb_bits W A") (s #"Q → yl_is (pMul A C) X Y") (h #"Q → yl_le Y Z")) #"Q → yl_is (yw_shl W K A) X Y"
			(proof
				(t #"((pNat (pMul A C) ∧ (pNat X ∧ pNat Y)) ∧ (pNat Z ∧ pNat U)) ∧ ((pAdd (pMul A C) X = Y ∧ pAdd X U = Z) ∧ ¬ paLT Z Y) → paLT (pMul A C) (ms U)" yl_top_at)
				(b #"pow2 W = ms U → (paLT (pMul A C) (pow2 W) ↔ paLT (pMul A C) (ms U))" (by congr))
				(i #"yb_bits W A ∧ pNat K → yb_bits W (yw_shl W K A) ∧ yv_shl W K A (yw_shl W K A)" yw_shl_is)
				(d #"pow2 K = C → (paRem (pMul A (pow2 K)) (pow2 W) (yw_shl W K A) ↔ paRem (pMul A C) (pow2 W) (yw_shl W K A))" (by congr))
				(r #"(pNat (pow2 W) ∧ pNat (pMul A C)) ∧ paLT (pMul A C) (pow2 W) → paRem (pMul A C) (pow2 W) (pMul A C)" yw_rem_here)
				(n #"pNat (pow2 W)" word_powNat)
				(o #"pNat (pow2 W) → pNat (yw_shl W K A) → pNat (pMul A C) → paRem (pMul A C) (pow2 W) (yw_shl W K A) → paRem (pMul A C) (pow2 W) (pMul A C) → yw_shl W K A = pMul A C" word_remUnique)
				(e #"Q → yw_shl W K A = pMul A C"
					(by taut t b i d r n o u p k c z a s h (yl_sum X U Z) (yl_is (pMul A C) X Y) (yl_le Y Z) (yb_bits W A) (yb_bits W (yw_shl W K A)) (yv_shl W K A (yw_shl W K A))))
				(yl_is_eq e s)))
		(theorem F pub yv_above ((Q wff) (A B class) (a #"Q → pNat A") (b #"Q → pNat B") (n #"Q → ¬ A = B") (h #"Q → ¬ paLT A B")) #"Q → paLT B A"
			(proof (p #"(pNat A ∧ pNat B) ∧ (¬ paLT A B ∧ ¬ paLT B A) → A = B" yz_point) (by taut p a b n h)))
		(theorem F pub yv_is_here ((Q wff) (R S class) (r #"Q → yl_is R mz S")) #"Q → R = S"
			(proof (z #"(pNat R ∧ pNat S) ∧ pAdd R mz = S → R = S" yl_minus_0) (by taut z r (yl_is R mz S))))
		(theorem F pub yv_get_at ((Q wff) (M R S class) (r #"Q → yl_is R mz S")) #"Q → yw_get M R = yw_get M S"
			(proof (e #"Q → R = S" (yv_is_here r)) (c #"R = S → yw_get M R = yw_get M S" (by congr)) (Lsyl c e)))
		(def F yl_div ((K N P class) (dummy k set)) wff #"∃ k (finiteNat k ∧ pAdd N (pMul k K) = P)")
		(theorem F pub yv_div_is ((Q wff) (K A B N P class) (a #"Q → yl_is A mz N") (b #"Q → yl_is B mz P") (h #"Q → yl_div K N P")) #"Q → yl_div K A B"
			(proof
				(e #"Q → A = N" (yv_is_here a)) (f #"Q → B = P" (yv_is_here b))
				(c #"A = N → (yl_div K A B ↔ yl_div K N B)" (by congr)) (d #"B = P → (yl_div K N B ↔ yl_div K N P)" (by congr))
				(by taut e f c d h)))
		(theorem F pub yv_is_get ((Q wff) (M R S class) (r #"Q → yl_is R mz S") (b #"Q → yb_bits u40 (yw_get M R)")) #"Q → yl_is (yw_get M R) mz (yl_m u1 (yw_get M S) mz)"
			(proof
				(e #"Q → R = S" (yv_is_here r))
				(c #"R = S → yw_get M R = yw_get M S" (by congr))
				(e1 #"Q → yw_get M R = yw_get M S" (Lsyl c e))
				(d #"yw_get M R = yw_get M S → (pNat (yw_get M R) ↔ pNat (yw_get M S))" (by congr))
				(n #"Q → pNat (yw_get M S)" (by taut e1 d b (yb_bits u40 (yw_get M R))))
				(yl_is_eq e1 (yl_is_atom n))))
))
