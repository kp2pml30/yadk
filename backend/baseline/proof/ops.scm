# What a proof on a block says of ops whose value is no sum
(define-library (backend baseline proof ops)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) assert-text)
		(only (model amd64 mem sem) bkM-suc)
		(only (model yair raw area) pow2-num)
		(only (model yair raw tests raw) word-bits)
		(only (backend baseline proof number-proofs) num number-proof)
		(only (backend baseline proof certificates) start-proofs all-lets)
		(only (backend baseline proof walk) term->text)
		(prefix (only (backend baseline proof state) F) backend/baseline/proof/state:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/ops"))
		(import-unit F backend/baseline/proof/state:F)

		# yv_top_K: 2 to the K is behind the largest number of K bits. yv_zero_K and yv_below_K: K is a width, and at most 64
		(define (fact F prefix k statement p)
			(let ((name (string->symbol (string-append prefix (number->string k)))))
				(put F 'decls (cons (list 'theorem name 'local (assert-text "theorem" name '() (term->text statement)) (cons p '())) (get F 'decls '())))))
		(define (proved kind . xs) (lets ((name seen (number-proof kind xs start-proofs))) (list ':exact '() (all-lets seen name))))
		(define F
			(fold
				(λ (F k)
					(lets
						((U (- (expt 2 k) 1)) (F (fact F "yv_top_" k (list 'wceq (list 'pow2 (num k)) (list 'ms (num U))) (list 'Teqtr (pow2-num k) (list 'Teqcom (bkM-suc U)))))
							(F (fact F "yv_zero_" k (list 'yb_bits (num k) '(mz)) (word-bits k 0))))
						(fact F "yv_below_" k (list 'wn (list 'paLT '(u40) (num k))) (proved 'ge 64 k))))
				F (append (iota 1 1 13) '(16 32))))

		(theorem F pub yv_not_same ((Q wff) (A B class) (h #"Q → ¬ A = B")) #"Q → ¬ B = A" (proof (s #"B = A → A = B" (opsSym Lid)) (by taut h s)))
		(theorem F pub yv_cases ((Q A B C wff) (h #"Q → A ∨ B") (a #"Q ∧ A → C") (b #"Q ∧ B → C")) #"Q → C" (proof (by taut h a b)))
		# --Differences
		(def F yx_less ((N P class) (dummy t x set)) class #"{x | ∃ t ((finiteNat t ∧ pAdd t N = P) ∧ x ∈ t)}")
		(theorem F yx_one ((S T N P class)) #"((pNat S ∧ pNat T) ∧ pNat N) ∧ (pAdd S N = P ∧ pAdd T N = P) → S = T" (proof (by lia :cert ((1 -1) (0 1)))))
		(theorem F yx_less_at ((N P class) (bound t s x set)) #"(finiteNat t ∧ pNat N) ∧ pAdd t N = P → yx_less N P = t"
			(proof
				(a #"finiteNat t → pNat t" indNatCv)
				(b #"finiteNat s → pNat s" indNatCv)
				(u #"((pNat s ∧ pNat t) ∧ pNat N) ∧ (pAdd s N = P ∧ pAdd t N = P) → s = t" yx_one)
				(m #"s = t → (x ∈ s ↔ x ∈ t)" (by congr))
				(k1 #"((finiteNat t ∧ pNat N) ∧ pAdd t N = P) ∧ ((finiteNat s ∧ pAdd s N = P) ∧ x ∈ s) → x ∈ t" (by taut a b u m))
				(k2 #"(finiteNat t ∧ pNat N) ∧ pAdd t N = P → (∃ s ((finiteNat s ∧ pAdd s N = P) ∧ x ∈ s)) → x ∈ t" (!! opsElim s (exp k1)))
				(j0 #"((finiteNat t ∧ pNat N) ∧ pAdd t N = P) ∧ x ∈ t → (finiteNat t ∧ pAdd t N = P) ∧ x ∈ t" (by taut))
				(j1 #"((finiteNat t ∧ pNat N) ∧ pAdd t N = P) ∧ x ∈ t → ∃ s ((finiteNat s ∧ pAdd s N = P) ∧ x ∈ s)" (by exi j0 t))
				(e #"x ∈ yx_less N P ↔ ∃ s ((finiteNat s ∧ pAdd s N = P) ∧ x ∈ s)" (by member))
				(s1 #"x ∈ yx_less N P ↔ x ∈_class yx_less N P" set_mem)
				(s2 #"x ∈ t ↔ x ∈_class t" set_mem)
				(r #"(finiteNat t ∧ pNat N) ∧ pAdd t N = P → (x ∈_class yx_less N P ↔ x ∈_class t)" (by taut k2 j1 e s1 s2))
				(!! iald x r)))
		(theorem F pub yx_less_is ((Q wff) (N P class) (h #"Q → yl_le N P")) #"Q → yl_is (yx_less N P) N P"
			(proof
				(w #"(pNat P ∧ pNat N) ∧ ¬ paLT P N → ∃ k (finiteNat k ∧ pAdd N k = P)" (!! ya_behind k))
				(e #"(finiteNat k ∧ pNat N) ∧ pAdd k N = P → yx_less N P = k" (!! yx_less_at k s x))
				(f #"finiteNat k → pNat k" indNatCv)
				(m #"pNat N ∧ pNat k → pAdd N k = pAdd k N" (by lia))
				(t #"pAdd N k = pAdd k N → (pAdd N k = P ↔ pAdd k N = P)" (by congr))
				(c #"yx_less N P = k → (yl_is (yx_less N P) N P ↔ yl_is k N P)" (by congr))
				(k1 #"(pNat P ∧ pNat N) ∧ (finiteNat k ∧ pAdd N k = P) → yl_is (yx_less N P) N P" (by taut e f m t c (yl_is k N P)))
				(k2 #"pNat P ∧ pNat N → (∃ k (finiteNat k ∧ pAdd N k = P)) → yl_is (yx_less N P) N P" (!! opsElim k (exp k1)))
				(by taut h w k2 (yl_le N P))))
		(theorem F yx_less_by ((T A B N P M R X Y class))
			#"(((pNat T ∧ (pNat A ∧ pNat B)) ∧ ((pNat N ∧ pNat P) ∧ (pNat M ∧ pNat R))) ∧ (pNat X ∧ pNat Y)) ∧ ((pAdd T A = B ∧ (pAdd A N = P ∧ pAdd B M = R)) ∧ (pAdd M P = X ∧ pAdd R N = Y)) → pAdd T X = Y"
			(proof (by lia :cert ((4 1) (3 -1) (0 1) (2 1) (1 -1)))))
		(theorem F pub yx_less_of ((Q wff) (A B N P M R X Y class) (x #"yl_sum M P X") (y #"yl_sum R N Y") (a #"Q → yl_is A N P") (b #"Q → yl_is B M R") (h #"Q → yl_le X Y")) #"Q → yl_is (yx_less A B) X Y"
			(proof
				(l #"Q → yl_le A B" (yl_to_le x y a b h))
				(t #"Q → yl_is (yx_less A B) A B" (yx_less_is l))
				(s #"(((pNat (yx_less A B) ∧ (pNat A ∧ pNat B)) ∧ ((pNat N ∧ pNat P) ∧ (pNat M ∧ pNat R))) ∧ (pNat X ∧ pNat Y)) ∧ ((pAdd (yx_less A B) A = B ∧ (pAdd A N = P ∧ pAdd B M = R)) ∧ (pAdd M P = X ∧ pAdd R N = Y)) → pAdd (yx_less A B) X = Y" yx_less_by)
				(by taut x y a b h t s (yl_sum M P X) (yl_sum R N Y) (yl_is A N P) (yl_is B M R) (yl_le X Y) (yl_is (yx_less A B) A B) (yl_is (yx_less A B) X Y))))
		(theorem F pub yx_sum_nat ((K A R class) (k #"pNat K") (r #"pNat R")) #"pNat (yl_m K A R)" (proof (m #"pNat K → pNat R → pNat (yl_m K A R)" yl_m_nat) (by taut m k r)))

		# --The same words by other names
		(theorem F pub yx_bits_at ((Q wff) (W A B class) (e #"Q → A = B") (h #"Q → yb_bits W A")) #"Q → yb_bits W B"
			(proof (c #"A = B → (yb_bits W A ↔ yb_bits W B)" (by congr)) (by taut c e h)))
		(theorem F yx_below ((A V U class)) #"((pNat A ∧ pNat V) ∧ pNat U) ∧ (paLT A (ms V) ∧ ¬ paLT U V) → paLT A (ms U)" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F pub yx_bits_in ((Q wff) (W V U A class) (v #"pNat V") (u #"pNat U") (p #"pow2 W = ms V") (t #"pow2 u40 = ms U") (l #"¬ paLT U V") (h #"Q → yb_bits W A")) #"Q → yb_bits u40 A"
			(proof
				(w #"pNat u40 ∧ (paLT mz u40 ∧ ¬ paLT u40 u40)" yv_width)
				(c #"pow2 W = ms V → (paLT A (pow2 W) ↔ paLT A (ms V))" (by congr)) (d #"pow2 u40 = ms U → (paLT A (pow2 u40) ↔ paLT A (ms U))" (by congr))
				(b #"((pNat A ∧ pNat V) ∧ pNat U) ∧ (paLT A (ms V) ∧ ¬ paLT U V) → paLT A (ms U)" yx_below)
				(by taut v u p t l h w c d b (yb_bits W A) (yb_bits u40 A))))
		(theorem F pub yx_is_at ((Q wff) (T S class) (e #"Q → T = S") (n #"Q → pNat T")) #"Q → yl_is T mz (yl_m u1 S mz)"
			(proof (c #"T = S → (pNat T ↔ pNat S)" (by congr)) (n1 #"Q → pNat S" (by taut c e n)) (yl_is_eq e (yl_is_atom n1))))
		# a difference of words that is at most C didn't wrap
		(theorem F yx_near_top ((S B C U class)) #"((pNat S ∧ pNat B) ∧ (pNat C ∧ pNat U)) ∧ (¬ paLT C S ∧ ¬ paLT U (pAdd B C)) → paLT (pAdd S B) (ms U)" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F yx_near_low ((S A B class)) #"((pNat S ∧ pNat A) ∧ pNat B) ∧ A = pAdd S B → ¬ paLT A B" (proof (by lia :cert ((0 -1)))))
		(theorem F yx_near_high ((S A B C class)) #"((pNat S ∧ pNat A) ∧ (pNat B ∧ pNat C)) ∧ (A = pAdd S B ∧ ¬ paLT C S) → ¬ paLT (pAdd B C) A" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F pub yx_sub_near ((Q wff) (W A B C U class) (u #"pNat U") (p #"pow2 W = ms U") (n #"pNat C") (l #"Q → ¬ paLT U (pAdd B C)")
				(a #"Q → yb_bits W A") (b #"Q → yb_bits W B") (h #"Q → ¬ paLT C (yw_sub W A B)")) #"Q → ¬ paLT A B ∧ ¬ paLT (pAdd B C) A"
			(proof
				(i #"yb_bits W A ∧ yb_bits W B → yb_bits W (yw_sub W A B) ∧ yv_sub W A B (yw_sub W A B)" yw_sub_is)
				(t #"((pNat (yw_sub W A B) ∧ pNat B) ∧ (pNat C ∧ pNat U)) ∧ (¬ paLT C (yw_sub W A B) ∧ ¬ paLT U (pAdd B C)) → paLT (pAdd (yw_sub W A B) B) (ms U)" yx_near_top)
				(c #"pow2 W = ms U → (paLT (pAdd (yw_sub W A B) B) (pow2 W) ↔ paLT (pAdd (yw_sub W A B) B) (ms U))" (by congr))
				(s #"pNat (yw_sub W A B) ∧ pNat B → pNat (pAdd (yw_sub W A B) B)" (by lia))
				(m #"pNat (pow2 W)" word_powNat)
				(r #"(pNat (pow2 W) ∧ pNat (pAdd (yw_sub W A B) B)) ∧ paLT (pAdd (yw_sub W A B) B) (pow2 W) → paRem (pAdd (yw_sub W A B) B) (pow2 W) (pAdd (yw_sub W A B) B)" yw_rem_here)
				(o #"pNat (pow2 W) → pNat A → pNat (pAdd (yw_sub W A B) B) → paRem (pAdd (yw_sub W A B) B) (pow2 W) A → paRem (pAdd (yw_sub W A B) B) (pow2 W) (pAdd (yw_sub W A B) B) → A = pAdd (yw_sub W A B) B" word_remUnique)
				(e #"Q → A = pAdd (yw_sub W A B) B" (by taut i t c s m r o u p n l a b h (yb_bits W A) (yb_bits W B) (yb_bits W (yw_sub W A B)) (yv_sub W A B (yw_sub W A B))))
				(f #"((pNat (yw_sub W A B) ∧ pNat A) ∧ pNat B) ∧ A = pAdd (yw_sub W A B) B → ¬ paLT A B" yx_near_low)
				(g #"((pNat (yw_sub W A B) ∧ pNat A) ∧ (pNat B ∧ pNat C)) ∧ (A = pAdd (yw_sub W A B) B ∧ ¬ paLT C (yw_sub W A B)) → ¬ paLT (pAdd B C) A" yx_near_high)
				(by taut e f g i n a b h (yb_bits W A) (yb_bits W B) (yb_bits W (yw_sub W A B)))))
		(theorem F pub yx_get_at ((Q wff) (M R S class) (e #"Q → R = S")) #"Q → yw_get M R = yw_get M S" (proof (c #"R = S → yw_get M R = yw_get M S" (by congr)) (Lsyl c e)))
		(theorem F pub yx_add_at ((Q wff) (W A B C D class) (a #"Q → A = C") (b #"Q → B = D")) #"Q → yw_add W A B = yw_add W C D"
			(proof (c #"A = C ∧ B = D → yw_add W A B = yw_add W C D" (by congr)) (by taut a b c)))
		(theorem F pub yx_sub_at ((Q wff) (W A B C D class) (a #"Q → A = C") (b #"Q → B = D")) #"Q → yw_sub W A B = yw_sub W C D"
			(proof (c #"A = C ∧ B = D → yw_sub W A B = yw_sub W C D" (by congr)) (by taut a b c)))
		(theorem F yx_same ((A B C class)) #"A = C → B = C → A = B" (proof (t #"A = C ∧ B = C → A = B" (mEqTrd anl (opsSym anr))) (by taut t)))
		(theorem F yx_two ((A class)) #"A = u1 → A = mz → u1 = mz" (proof (t #"A = u1 ∧ A = mz → u1 = mz" (mEqTrd (opsSym anl) anr)) (by taut t)))
		(theorem F pub yx_ltu_yes ((Q wff) (W A B class) (h #"Q → paLT A B")) #"Q → yw_ltu W A B = u1"
			(proof (i #"yb_bits u1 (yw_ltu W A B) ∧ yv_ltu W A B (yw_ltu W A B)" yw_ltu_is) (by taut i h (yv_ltu W A B (yw_ltu W A B)))))
		(theorem F pub yx_ltu_no ((Q wff) (W A B class) (h #"Q → ¬ paLT A B")) #"Q → yw_ltu W A B = mz"
			(proof (i #"yb_bits u1 (yw_ltu W A B) ∧ yv_ltu W A B (yw_ltu W A B)" yw_ltu_is) (by taut i h (yv_ltu W A B (yw_ltu W A B)))))
		(theorem F pub yx_eq_yes ((Q wff) (W A B class) (h #"Q → A = B")) #"Q → yw_eq W A B = u1"
			(proof (i #"yb_bits u1 (yw_eq W A B) ∧ yv_eq W A B (yw_eq W A B)" yw_eq_is) (by taut i h (yv_eq W A B (yw_eq W A B)))))
		(theorem F pub yx_eq_no ((Q wff) (W A B class) (h #"Q → ¬ A = B")) #"Q → yw_eq W A B = mz"
			(proof (i #"yb_bits u1 (yw_eq W A B) ∧ yv_eq W A B (yw_eq W A B)" yw_eq_is) (by taut i h (yv_eq W A B (yw_eq W A B)))))
		(theorem F yx_eq_width ((W A B class)) #"yw_eq W A B = yw_eq u40 A B"
			(proof
				(a #"A = B → yw_eq W A B = u1" (yx_eq_yes Lid)) (b #"A = B → yw_eq u40 A B = u1" (yx_eq_yes Lid)) (c #"¬ A = B → yw_eq W A B = mz" (yx_eq_no Lid)) (d #"¬ A = B → yw_eq u40 A B = mz" (yx_eq_no Lid))
				(s #"yw_eq W A B = u1 → yw_eq u40 A B = u1 → yw_eq W A B = yw_eq u40 A B" yx_same) (t #"yw_eq W A B = mz → yw_eq u40 A B = mz → yw_eq W A B = yw_eq u40 A B" yx_same)
				(by taut a b c d s t)))
		(theorem F yx_ltu_width ((W A B class)) #"yw_ltu W A B = yw_ltu u40 A B"
			(proof
				(a #"paLT A B → yw_ltu W A B = u1" (yx_ltu_yes Lid)) (b #"paLT A B → yw_ltu u40 A B = u1" (yx_ltu_yes Lid)) (c #"¬ paLT A B → yw_ltu W A B = mz" (yx_ltu_no Lid)) (d #"¬ paLT A B → yw_ltu u40 A B = mz" (yx_ltu_no Lid))
				(s #"yw_ltu W A B = u1 → yw_ltu u40 A B = u1 → yw_ltu W A B = yw_ltu u40 A B" yx_same) (t #"yw_ltu W A B = mz → yw_ltu u40 A B = mz → yw_ltu W A B = yw_ltu u40 A B" yx_same)
				(by taut a b c d s t)))
		(theorem F pub yx_eq_at ((Q wff) (W A B C D class) (a #"Q → A = C") (b #"Q → B = D")) #"Q → yw_eq W A B = yw_eq u40 C D"
			(proof (w #"yw_eq W A B = yw_eq u40 A B" yx_eq_width) (c #"A = C ∧ B = D → yw_eq u40 A B = yw_eq u40 C D" (by congr)) (mEqTrd (La1i w) (Lsyl c (iand a b)))))
		(theorem F pub yx_ltu_at ((Q wff) (W A B C D class) (a #"Q → A = C") (b #"Q → B = D")) #"Q → yw_ltu W A B = yw_ltu u40 C D"
			(proof (w #"yw_ltu W A B = yw_ltu u40 A B" yx_ltu_width) (c #"A = C ∧ B = D → yw_ltu u40 A B = yw_ltu u40 C D" (by congr)) (mEqTrd (La1i w) (Lsyl c (iand a b)))))
		(theorem F pub yx_shl_at ((Q wff) (W K A C class) (a #"Q → A = C")) #"Q → yw_shl W K A = yw_shl W K C" (proof (c #"A = C → yw_shl W K A = yw_shl W K C" (by congr)) (Lsyl c a)))
		(theorem F pub yx_lshr_at ((Q wff) (W K A C class) (a #"Q → A = C")) #"Q → yw_lshr W K A = yw_lshr W K C" (proof (c #"A = C → yw_lshr W K A = yw_lshr W K C" (by congr)) (Lsyl c a)))
		(theorem F pub yx_trunc_at ((Q wff) (W K A C class) (a #"Q → A = C")) #"Q → yw_trunc W K A = yw_trunc W K C" (proof (c #"A = C → yw_trunc W K A = yw_trunc W K C" (by congr)) (Lsyl c a)))

		# --Bits
		(theorem F pub yx_add_bits ((Q wff) (W A B class) (a #"Q → yb_bits W A") (b #"Q → yb_bits W B")) #"Q → yb_bits W (yw_add W A B)"
			(proof (i #"yb_bits W A ∧ yb_bits W B → yb_bits W (yw_add W A B) ∧ yv_add W A B (yw_add W A B)" yw_add_is) (by taut i a b)))
		(theorem F pub yx_sub_bits ((Q wff) (W A B class) (a #"Q → yb_bits W A") (b #"Q → yb_bits W B")) #"Q → yb_bits W (yw_sub W A B)"
			(proof (i #"yb_bits W A ∧ yb_bits W B → yb_bits W (yw_sub W A B) ∧ yv_sub W A B (yw_sub W A B)" yw_sub_is) (by taut i a b)))
		(theorem F pub yx_eq_bits ((Q wff) (W A B class)) #"Q → yb_bits u1 (yw_eq W A B)" (proof (i #"yb_bits u1 (yw_eq W A B) ∧ yv_eq W A B (yw_eq W A B)" yw_eq_is) (by taut i)))
		(theorem F pub yx_ltu_bits ((Q wff) (W A B class)) #"Q → yb_bits u1 (yw_ltu W A B)" (proof (i #"yb_bits u1 (yw_ltu W A B) ∧ yv_ltu W A B (yw_ltu W A B)" yw_ltu_is) (by taut i)))
		(theorem F pub yx_shl_bits ((Q wff) (W K A class) (k #"pNat K") (a #"Q → yb_bits W A")) #"Q → yb_bits W (yw_shl W K A)"
			(proof (i #"yb_bits W A ∧ pNat K → yb_bits W (yw_shl W K A) ∧ yv_shl W K A (yw_shl W K A)" yw_shl_is) (by taut i k a)))
		(theorem F yx_lshr_is ((Q wff) (W K A C class) (k #"pNat K") (c #"pow2 K = C") (z #"paLT mz C") (a #"Q → yb_bits W A")) #"Q → yb_bits W (yw_lshr W K A) ∧ word_div A C (yw_lshr W K A)"
			(proof
				(i #"yb_bits W A ∧ (pNat K ∧ paLT mz (pow2 K)) → yb_bits W (yw_lshr W K A) ∧ yv_lshr W K A (yw_lshr W K A)" yw_lshr_is)
				(e #"pow2 K = C → (paLT mz (pow2 K) ↔ paLT mz C)" (by congr))
				(d #"pow2 K = C → (word_div A (pow2 K) (yw_lshr W K A) ↔ word_div A C (yw_lshr W K A))" (by congr))
				(by taut i e d k c z a (yv_lshr W K A (yw_lshr W K A)))))
		(theorem F pub yx_lshr_bits ((Q wff) (W K A C class) (k #"pNat K") (c #"pow2 K = C") (z #"paLT mz C") (a #"Q → yb_bits W A")) #"Q → yb_bits W (yw_lshr W K A)"
			(proof (i #"Q → yb_bits W (yw_lshr W K A) ∧ word_div A C (yw_lshr W K A)" (yx_lshr_is k c z a)) (by taut i)))
		(theorem F yx_trunc_is ((Q wff) (W K A class) (k #"yb_bits K mz") (l #"¬ paLT W K") (a #"Q → yb_bits W A")) #"Q → yb_bits K (yw_trunc W K A) ∧ paRem A (pow2 K) (yw_trunc W K A)"
			(proof (i #"(yb_bits W A ∧ yb_bits K mz) ∧ ¬ paLT W K → yb_bits K (yw_trunc W K A) ∧ yv_trunc W K A (yw_trunc W K A)" yw_trunc_is) (by taut i k l a (yv_trunc W K A (yw_trunc W K A)))))
		(theorem F pub yx_trunc_bits ((Q wff) (W K A class) (k #"yb_bits K mz") (l #"¬ paLT W K") (a #"Q → yb_bits W A")) #"Q → yb_bits K (yw_trunc W K A)"
			(proof (i #"Q → yb_bits K (yw_trunc W K A) ∧ paRem A (pow2 K) (yw_trunc W K A)" (yx_trunc_is k l a)) (by taut i)))

		# --Comparisons as words
		(theorem F yx_not_same () #"¬ u1 = mz" (proof (by lia)))
		(theorem F pub yx_ltu_on ((Q wff) (W A B class) (h #"Q → ¬ yw_ltu W A B = mz")) #"Q → paLT A B"
			(proof (i #"yb_bits u1 (yw_ltu W A B) ∧ yv_ltu W A B (yw_ltu W A B)" yw_ltu_is) (by taut i h (yv_ltu W A B (yw_ltu W A B)))))
		(theorem F pub yx_ltu_off ((Q wff) (W A B class) (h #"Q → yw_ltu W A B = mz")) #"Q → ¬ paLT A B"
			(proof (i #"yb_bits u1 (yw_ltu W A B) ∧ yv_ltu W A B (yw_ltu W A B)" yw_ltu_is) (t #"yw_ltu W A B = u1 → yw_ltu W A B = mz → u1 = mz" yx_two) (o #"¬ u1 = mz" yx_not_same)
				(by taut i t o h (yv_ltu W A B (yw_ltu W A B)))))
		(theorem F pub yx_eq_on ((Q wff) (W A B class) (h #"Q → ¬ yw_eq W A B = mz")) #"Q → A = B"
			(proof (i #"yb_bits u1 (yw_eq W A B) ∧ yv_eq W A B (yw_eq W A B)" yw_eq_is) (by taut i h (yv_eq W A B (yw_eq W A B)))))
		(theorem F pub yx_eq_off ((Q wff) (W A B class) (h #"Q → yw_eq W A B = mz")) #"Q → ¬ A = B"
			(proof (i #"yb_bits u1 (yw_eq W A B) ∧ yv_eq W A B (yw_eq W A B)" yw_eq_is) (t #"yw_eq W A B = u1 → yw_eq W A B = mz → u1 = mz" yx_two) (o #"¬ u1 = mz" yx_not_same)
				(by taut i t o h (yv_eq W A B (yw_eq W A B)))))
		(theorem F pub yx_ne_self ((Q wff) (A B class) (h #"Q → ¬ A = B") (e #"Q → A = B")) #"Q → yl_le u1 mz" (proof (by taut h e)))

		# --Shifts
		(theorem F yx_part ((M R X class)) #"(pNat M ∧ pNat R) ∧ pAdd M R = X → ¬ paLT X M ∧ ¬ paLT X R" (proof (by lia :cert (((0 1)) ((0 1))))))
		(theorem F yx_rest ((M R U X class)) #"((pNat M ∧ pNat R) ∧ pNat U) ∧ (pAdd M R = X ∧ paLT R (ms U)) → ¬ paLT (pAdd M U) X" (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F yx_mul ((A B class)) #"pNat A ∧ pNat B → pNat (pMul A B)" (proof (m #"pNat A → pNat B → pNat (pMul A B)" pMulNat) (by taut m)))
		(theorem F pub yx_lshr_low ((Q wff) (W K A C class) (k #"pNat K") (c #"pow2 K = C") (z #"paLT mz C") (a #"Q → yb_bits W A")) #"Q → ¬ paLT A (pMul (yw_lshr W K A) C)"
			(proof
				(i #"Q → yb_bits W (yw_lshr W K A) ∧ word_div A C (yw_lshr W K A)" (yx_lshr_is k c z a))
				(p #"pNat (pow2 K)" word_powNat) (p1 #"pow2 K = C → (pNat (pow2 K) ↔ pNat C)" (by congr))
				(m #"pNat (yw_lshr W K A) ∧ pNat C → pNat (pMul (yw_lshr W K A) C)" yx_mul)
				(f #"finiteNat r → pNat r" indNatCv)
				(l #"(pNat (pMul (yw_lshr W K A) C) ∧ pNat r) ∧ pAdd (pMul (yw_lshr W K A) C) r = A → ¬ paLT A (pMul (yw_lshr W K A) C) ∧ ¬ paLT A r" yx_part)
				(k1 #"(pNat (yw_lshr W K A) ∧ pNat C) ∧ (finiteNat r ∧ paLT r C ∧ pAdd (pMul (yw_lshr W K A) C) r = A) → ¬ paLT A (pMul (yw_lshr W K A) C)" (by taut m f l))
				(k2 #"pNat (yw_lshr W K A) ∧ pNat C → (∃ r (finiteNat r ∧ paLT r C ∧ pAdd (pMul (yw_lshr W K A) C) r = A)) → ¬ paLT A (pMul (yw_lshr W K A) C)" (!! opsElim r (exp k1)))
				(i1 #"Q → ∃ r (finiteNat r ∧ paLT r C ∧ pAdd (pMul (yw_lshr W K A) C) r = A)" (anrd i))
				(by taut i i1 p p1 c k2 (yb_bits W (yw_lshr W K A)))))
		(theorem F pub yx_lshr_high ((Q wff) (W K A C U class) (k #"pNat K") (c #"pow2 K = C") (z #"paLT mz C") (n #"pNat U") (u #"pow2 K = ms U") (a #"Q → yb_bits W A"))
			#"Q → ¬ paLT (pAdd (pMul (yw_lshr W K A) C) U) A"
			(proof
				(i #"Q → yb_bits W (yw_lshr W K A) ∧ word_div A C (yw_lshr W K A)" (yx_lshr_is k c z a))
				(p #"pNat (pow2 K)" word_powNat) (p1 #"pow2 K = C → (pNat (pow2 K) ↔ pNat C)" (by congr))
				(e #"C = ms U" (Teqtr (Teqcom c) u)) (e1 #"C = ms U → (paLT r C ↔ paLT r (ms U))" (by congr))
				(m #"pNat (yw_lshr W K A) ∧ pNat C → pNat (pMul (yw_lshr W K A) C)" yx_mul)
				(f #"finiteNat r → pNat r" indNatCv)
				(l #"((pNat (pMul (yw_lshr W K A) C) ∧ pNat r) ∧ pNat U) ∧ (pAdd (pMul (yw_lshr W K A) C) r = A ∧ paLT r (ms U)) → ¬ paLT (pAdd (pMul (yw_lshr W K A) C) U) A" yx_rest)
				(k1 #"(pNat (yw_lshr W K A) ∧ pNat C) ∧ (finiteNat r ∧ paLT r C ∧ pAdd (pMul (yw_lshr W K A) C) r = A) → ¬ paLT (pAdd (pMul (yw_lshr W K A) C) U) A" (by taut m f l n e e1))
				(k2 #"pNat (yw_lshr W K A) ∧ pNat C → (∃ r (finiteNat r ∧ paLT r C ∧ pAdd (pMul (yw_lshr W K A) C) r = A)) → ¬ paLT (pAdd (pMul (yw_lshr W K A) C) U) A" (!! opsElim r (exp k1)))
				(i1 #"Q → ∃ r (finiteNat r ∧ paLT r C ∧ pAdd (pMul (yw_lshr W K A) C) r = A)" (anrd i))
				(by taut i i1 p p1 c k2 (yb_bits W (yw_lshr W K A)))))
		(theorem F pub yx_trunc_low ((Q wff) (W K A class) (k #"yb_bits K mz") (l #"¬ paLT W K") (a #"Q → yb_bits W A")) #"Q → ¬ paLT A (yw_trunc W K A)"
			(proof
				(i #"Q → yb_bits K (yw_trunc W K A) ∧ paRem A (pow2 K) (yw_trunc W K A)" (yx_trunc_is k l a))
				(p #"pNat (pow2 K)" word_powNat) (f #"finiteNat q → pNat q" indNatCv)
				(m #"pNat q ∧ pNat (pow2 K) → pNat (pMul q (pow2 K))" yx_mul)
				(o #"(pNat (pMul q (pow2 K)) ∧ pNat (yw_trunc W K A)) ∧ pAdd (pMul q (pow2 K)) (yw_trunc W K A) = A → ¬ paLT A (pMul q (pow2 K)) ∧ ¬ paLT A (yw_trunc W K A)" yx_part)
				(k1 #"pNat (yw_trunc W K A) ∧ (finiteNat q ∧ pAdd (pMul q (pow2 K)) (yw_trunc W K A) = A) → ¬ paLT A (yw_trunc W K A)" (by taut p f m o))
				(k2 #"pNat (yw_trunc W K A) → (∃ q (finiteNat q ∧ pAdd (pMul q (pow2 K)) (yw_trunc W K A) = A)) → ¬ paLT A (yw_trunc W K A)" (!! opsElim q (exp k1)))
				(i1 #"Q → ∃ q (finiteNat q ∧ pAdd (pMul q (pow2 K)) (yw_trunc W K A) = A)" (anrd (anrd i)))
				(by taut i i1 k2 (yb_bits K (yw_trunc W K A)))))
		(theorem F pub yx_trunc_none ((Q wff) (W K A C class) (k #"yb_bits K mz") (l #"¬ paLT W K") (c #"pow2 K = C") (a #"Q → yb_bits W A") (h #"Q → paLT A C")) #"Q → yw_trunc W K A = A"
			(proof
				(i #"Q → yb_bits K (yw_trunc W K A) ∧ paRem A (pow2 K) (yw_trunc W K A)" (yx_trunc_is k l a))
				(p #"pNat (pow2 K)" word_powNat) (e #"pow2 K = C → (paLT A (pow2 K) ↔ paLT A C)" (by congr))
				(r #"(pNat (pow2 K) ∧ pNat A) ∧ paLT A (pow2 K) → paRem A (pow2 K) A" yw_rem_here)
				(o #"pNat (pow2 K) → pNat (yw_trunc W K A) → pNat A → paRem A (pow2 K) (yw_trunc W K A) → paRem A (pow2 K) A → yw_trunc W K A = A" word_remUnique)
				(by taut i p e r o c a h (yb_bits K (yw_trunc W K A)) (yb_bits W A))))
))
