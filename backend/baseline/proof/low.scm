# Numbers with the same lowest 8 bits: what an op that carries over keeps of them
(define-library (backend baseline proof low)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) assert-text)
		(only (model amd64 mem sem) bkM-nat)
		(only (model yair raw area) pow2-num)
		(only (backend baseline proof number-proofs) num)
		(only (backend baseline proof walk) term->text)
		(prefix (only (logic word polynomial) F) logic/word/polynomial:)
		(prefix (only (backend baseline proof tables) F) backend/baseline/proof/tables:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/low"))
		(import-unit F backend/baseline/proof/tables:F)
		(import-unit F logic/word/polynomial:F)

		(theorem F yx_nat_256 () #"pNat u100" (bkM-nat 256))
		(def F yx_low ((A B class) (dummy i j set)) wff #"∃ i ∃ j ((finiteNat i ∧ finiteNat j) ∧ pAdd A (pMul i u100) = pAdd B (pMul j u100))")
		(theorem F yx_low_by0 ((Q wff) (A B T U class) (bound i j k l set) (t #"Q → pNat T") (u #"Q → pNat U") (e #"Q → pAdd A (pMul T u100) = pAdd B (pMul U u100)")) #"Q → yx_low A B"
			(proof
				(c #"i = T ∧ j = U → (pAdd A (pMul i u100) = pAdd B (pMul j u100) ↔ pAdd A (pMul T u100) = pAdd B (pMul U u100))" (by congr))
				(t0 #"(Q ∧ (finiteNat i ∧ i = T)) ∧ (finiteNat j ∧ j = U) → (finiteNat i ∧ finiteNat j) ∧ pAdd A (pMul i u100) = pAdd B (pMul j u100)" (by taut c e))
				(t1 #"(Q ∧ (finiteNat i ∧ i = T)) ∧ (finiteNat j ∧ j = U) → ∃ l ((finiteNat i ∧ finiteNat l) ∧ pAdd A (pMul i u100) = pAdd B (pMul l u100))" (by exi t0 j))
				(t2 #"(Q ∧ (finiteNat i ∧ i = T)) ∧ (finiteNat j ∧ j = U) → ∃ k ∃ l ((finiteNat k ∧ finiteNat l) ∧ pAdd A (pMul k u100) = pAdd B (pMul l u100))" (by exi t1 i))
				(u1 #"Q ∧ (finiteNat i ∧ i = T) → pNat U" (by taut u))
				(t3 #"Q ∧ (finiteNat i ∧ i = T) → ∃ k ∃ l ((finiteNat k ∧ finiteNat l) ∧ pAdd A (pMul k u100) = pAdd B (pMul l u100))" (!! opsUseNat j u1 t2))
				(t4 #"Q → ∃ k ∃ l ((finiteNat k ∧ finiteNat l) ∧ pAdd A (pMul k u100) = pAdd B (pMul l u100))" (!! opsUseNat i t t3))
				t4))
		(theorem F pub yx_low_by ((Q wff) (A B T U class) (t #"Q → pNat T") (u #"Q → pNat U") (e #"Q → pAdd A (pMul T u100) = pAdd B (pMul U u100)")) #"Q → yx_low A B" (proof (!! yx_low_by0 i j k l t u e)))
		(theorem F pub yx_low_same ((Q wff) (A class)) #"Q → yx_low A A"
			(proof (z #"Q → pNat mz" (La1i yv_nat_0)) (e #"Q → pAdd A (pMul mz u100) = pAdd A (pMul mz u100)" (La1i mEqId)) (yx_low_by z z e)))
		(theorem F yx_low_then_at ((A B D class) (i j k l set)) #"((pNat A ∧ (pNat B ∧ pNat D)) ∧ ((finiteNat i ∧ finiteNat j) ∧ pAdd A (pMul i u100) = pAdd B (pMul j u100))) ∧ ((finiteNat k ∧ finiteNat l) ∧ pAdd B (pMul k u100) = pAdd D (pMul l u100)) → yx_low A D"
			(proof
				(f1 #"finiteNat i → pNat i" indNatCv) (f2 #"finiteNat j → pNat j" indNatCv) (f3 #"finiteNat k → pNat k" indNatCv) (f4 #"finiteNat l → pNat l" indNatCv)
				(n1 #"pNat i → pNat k → pNat (pAdd i k)" pAddNat) (n2 #"pNat j → pNat l → pNat (pAdd j l)" pAddNat)
				(x #"((pNat A ∧ (pNat B ∧ pNat D)) ∧ ((pNat i ∧ pNat j) ∧ (pNat k ∧ pNat l))) ∧ (pAdd A (pMul i u100) = pAdd B (pMul j u100) ∧ pAdd B (pMul k u100) = pAdd D (pMul l u100)) → pAdd A (pMul (pAdd i k) u100) = pAdd D (pMul (pAdd j l) u100)" (by lia :cert ((1 1) (0 1))))
				(t #"((pNat A ∧ (pNat B ∧ pNat D)) ∧ ((finiteNat i ∧ finiteNat j) ∧ pAdd A (pMul i u100) = pAdd B (pMul j u100))) ∧ ((finiteNat k ∧ finiteNat l) ∧ pAdd B (pMul k u100) = pAdd D (pMul l u100)) → pNat (pAdd i k)" (by taut f1 f3 n1))
				(u #"((pNat A ∧ (pNat B ∧ pNat D)) ∧ ((finiteNat i ∧ finiteNat j) ∧ pAdd A (pMul i u100) = pAdd B (pMul j u100))) ∧ ((finiteNat k ∧ finiteNat l) ∧ pAdd B (pMul k u100) = pAdd D (pMul l u100)) → pNat (pAdd j l)" (by taut f2 f4 n2))
				(e #"((pNat A ∧ (pNat B ∧ pNat D)) ∧ ((finiteNat i ∧ finiteNat j) ∧ pAdd A (pMul i u100) = pAdd B (pMul j u100))) ∧ ((finiteNat k ∧ finiteNat l) ∧ pAdd B (pMul k u100) = pAdd D (pMul l u100)) → pAdd A (pMul (pAdd i k) u100) = pAdd D (pMul (pAdd j l) u100)" (by taut f1 f2 f3 f4 x))
				(yx_low_by t u e)))
		(theorem F yx_low_then0 ((A B D class) (bound i j k l set)) #"pNat A ∧ (pNat B ∧ pNat D) → yx_low A B → yx_low B D → yx_low A D"
			(proof
				(a #"(pNat A ∧ (pNat B ∧ pNat D)) ∧ ((finiteNat i ∧ finiteNat j) ∧ pAdd A (pMul i u100) = pAdd B (pMul j u100)) → (finiteNat k ∧ finiteNat l) ∧ pAdd B (pMul k u100) = pAdd D (pMul l u100) → yx_low A D" (exp yx_low_then_at))
				(b #"(∃ k ∃ l ((finiteNat k ∧ finiteNat l) ∧ pAdd B (pMul k u100) = pAdd D (pMul l u100))) → (pNat A ∧ (pNat B ∧ pNat D)) ∧ ((finiteNat i ∧ finiteNat j) ∧ pAdd A (pMul i u100) = pAdd B (pMul j u100)) → yx_low A D" (!! eex k (!! eex l (Lcom12 a))))
				(c #"((finiteNat i ∧ finiteNat j) ∧ pAdd A (pMul i u100) = pAdd B (pMul j u100)) → pNat A ∧ (pNat B ∧ pNat D) → (∃ k ∃ l ((finiteNat k ∧ finiteNat l) ∧ pAdd B (pMul k u100) = pAdd D (pMul l u100))) → yx_low A D" (by taut b))
				(d #"(∃ i ∃ j ((finiteNat i ∧ finiteNat j) ∧ pAdd A (pMul i u100) = pAdd B (pMul j u100))) → pNat A ∧ (pNat B ∧ pNat D) → (∃ k ∃ l ((finiteNat k ∧ finiteNat l) ∧ pAdd B (pMul k u100) = pAdd D (pMul l u100))) → yx_low A D" (!! eex i (!! eex j c)))
				(Lcom12 d)))
		(theorem F pub yx_low_then ((Q wff) (A B D class) (a #"Q → pNat A") (b #"Q → pNat B") (d #"Q → pNat D") (h #"Q → yx_low A B") (k #"Q → yx_low B D")) #"Q → yx_low A D"
			(proof (t #"pNat A ∧ (pNat B ∧ pNat D) → yx_low A B → yx_low B D → yx_low A D" (!! yx_low_then0 i j l q)) (by taut t a b d h k)))
		(theorem F yx_low_sum_at ((A B C D class) (i j k l set))
			#"(((pNat A ∧ pNat B) ∧ (pNat C ∧ pNat D)) ∧ ((finiteNat i ∧ finiteNat j) ∧ pAdd A (pMul i u100) = pAdd B (pMul j u100))) ∧ ((finiteNat k ∧ finiteNat l) ∧ pAdd C (pMul k u100) = pAdd D (pMul l u100)) → yx_low (pAdd A C) (pAdd B D)"
			(proof
				(f1 #"finiteNat i → pNat i" indNatCv) (f2 #"finiteNat j → pNat j" indNatCv) (f3 #"finiteNat k → pNat k" indNatCv) (f4 #"finiteNat l → pNat l" indNatCv)
				(n1 #"pNat i → pNat k → pNat (pAdd i k)" pAddNat) (n2 #"pNat j → pNat l → pNat (pAdd j l)" pAddNat)
				(x #"(((pNat A ∧ pNat B) ∧ (pNat C ∧ pNat D)) ∧ ((pNat i ∧ pNat j) ∧ (pNat k ∧ pNat l))) ∧ (pAdd A (pMul i u100) = pAdd B (pMul j u100) ∧ pAdd C (pMul k u100) = pAdd D (pMul l u100)) → pAdd (pAdd A C) (pMul (pAdd i k) u100) = pAdd (pAdd B D) (pMul (pAdd j l) u100)" (by lia :cert ((1 1) (0 1))))
				(t #"(((pNat A ∧ pNat B) ∧ (pNat C ∧ pNat D)) ∧ ((finiteNat i ∧ finiteNat j) ∧ pAdd A (pMul i u100) = pAdd B (pMul j u100))) ∧ ((finiteNat k ∧ finiteNat l) ∧ pAdd C (pMul k u100) = pAdd D (pMul l u100)) → pNat (pAdd i k)" (by taut f1 f3 n1))
				(u #"(((pNat A ∧ pNat B) ∧ (pNat C ∧ pNat D)) ∧ ((finiteNat i ∧ finiteNat j) ∧ pAdd A (pMul i u100) = pAdd B (pMul j u100))) ∧ ((finiteNat k ∧ finiteNat l) ∧ pAdd C (pMul k u100) = pAdd D (pMul l u100)) → pNat (pAdd j l)" (by taut f2 f4 n2))
				(e #"(((pNat A ∧ pNat B) ∧ (pNat C ∧ pNat D)) ∧ ((finiteNat i ∧ finiteNat j) ∧ pAdd A (pMul i u100) = pAdd B (pMul j u100))) ∧ ((finiteNat k ∧ finiteNat l) ∧ pAdd C (pMul k u100) = pAdd D (pMul l u100)) → pAdd (pAdd A C) (pMul (pAdd i k) u100) = pAdd (pAdd B D) (pMul (pAdd j l) u100)" (by taut f1 f2 f3 f4 x))
				(yx_low_by t u e)))
		(theorem F yx_low_sum0 ((A B C D class) (bound i j k l set)) #"(pNat A ∧ pNat B) ∧ (pNat C ∧ pNat D) → yx_low A B → yx_low C D → yx_low (pAdd A C) (pAdd B D)"
			(proof
				(a #"((pNat A ∧ pNat B) ∧ (pNat C ∧ pNat D)) ∧ ((finiteNat i ∧ finiteNat j) ∧ pAdd A (pMul i u100) = pAdd B (pMul j u100)) → (finiteNat k ∧ finiteNat l) ∧ pAdd C (pMul k u100) = pAdd D (pMul l u100) → yx_low (pAdd A C) (pAdd B D)" (exp yx_low_sum_at))
				(b #"(∃ k ∃ l ((finiteNat k ∧ finiteNat l) ∧ pAdd C (pMul k u100) = pAdd D (pMul l u100))) → ((pNat A ∧ pNat B) ∧ (pNat C ∧ pNat D)) ∧ ((finiteNat i ∧ finiteNat j) ∧ pAdd A (pMul i u100) = pAdd B (pMul j u100)) → yx_low (pAdd A C) (pAdd B D)" (!! eex k (!! eex l (Lcom12 a))))
				(c #"((finiteNat i ∧ finiteNat j) ∧ pAdd A (pMul i u100) = pAdd B (pMul j u100)) → (pNat A ∧ pNat B) ∧ (pNat C ∧ pNat D) → (∃ k ∃ l ((finiteNat k ∧ finiteNat l) ∧ pAdd C (pMul k u100) = pAdd D (pMul l u100))) → yx_low (pAdd A C) (pAdd B D)" (by taut b))
				(d #"(∃ i ∃ j ((finiteNat i ∧ finiteNat j) ∧ pAdd A (pMul i u100) = pAdd B (pMul j u100))) → (pNat A ∧ pNat B) ∧ (pNat C ∧ pNat D) → (∃ k ∃ l ((finiteNat k ∧ finiteNat l) ∧ pAdd C (pMul k u100) = pAdd D (pMul l u100))) → yx_low (pAdd A C) (pAdd B D)" (!! eex i (!! eex j c)))
				(Lcom12 d)))
		(theorem F pub yx_low_sum ((Q wff) (A B C D class) (a #"Q → pNat A") (b #"Q → pNat B") (c #"Q → pNat C") (d #"Q → pNat D") (h #"Q → yx_low A B") (k #"Q → yx_low C D")) #"Q → yx_low (pAdd A C) (pAdd B D)"
			(proof (t #"(pNat A ∧ pNat B) ∧ (pNat C ∧ pNat D) → yx_low A B → yx_low C D → yx_low (pAdd A C) (pAdd B D)" (!! yx_low_sum0 i j l q)) (by taut t a b c d h k)))

		# yx_low_pow_K: 2 to the K is a multiple of 256
		(define F
			(fold
				(λ (F k)
					(define (name s) (string->symbol (string-append s (number->string k))))
					(define (n x) (string-append "(" (term->text (num x)) ")"))
					(define product (string-append "pMul " (n (expt 2 (- k 8))) " u100"))
					(define (theorem name statement steps) (list 'theorem name 'local (assert-text "theorem" name '() statement) (cons (cons ':steps steps) '())))
					(put F 'decls
						(ilist (theorem (name "yx_low_pow_") (string-append "pow2 " (n k) " = " product) (list (list 'p (string-append "pow2 " (n k) " = " (n (expt 2 k))) (pow2-num k)) (list 'Teqtr 'p (name "yx_low_times_"))))
							(theorem (name "yx_low_times_") (string-append (n (expt 2 k)) " = " product) (list '(by lia))) (get F 'decls '()))))
				F '(8 16 32 64)))

		# yx_shifted_K: T is at most U, if that times 2 to the K is below U + 1
		(define F
			(fold
				(λ (F k)
					(define name (string->symbol (string-append "yx_shifted_" (number->string k))))
					(define c (term->text (num (expt 2 k))))
					(define binders (list '(Q wff) '(T U class) (list 'n "Q → pNat T") (list 'm "pNat U") (list 'h (string-append "Q → paLT (pMul T " c ") (pMul (pAdd U u1) " c ")"))))
					(put F 'decls
						(cons
							(list 'theorem name 'pub (assert-text "theorem" name binders "Q → ¬ paLT U T")
								(cons
									(list ':steps
										(list 'l (string-append "(pNat T ∧ pNat U) ∧ paLT U T → ¬ paLT (pMul T " c ") (pMul (pAdd U u1) " c ")") (list 'by 'lia ':cert (list (list 0 (expt 2 k)))))
										'(by taut n m h l))
									binders))
							(get F 'decls '()))))
				F '(1 4 8 11 12 16 20 32 56)))

		# --Ops, where 2 to their width is D times 256
		(theorem F yx_low_rem_at ((X P Z D class) (q set)) #"((pNat X ∧ pNat Z) ∧ pNat D) ∧ (P = pMul D u100 ∧ (finiteNat q ∧ pAdd (pMul q P) Z = X)) → yx_low Z X"
			(proof
				(f #"finiteNat q → pNat q" indNatCv) (m #"pNat q ∧ pNat D → pNat (pMul q D)" yx_mul) (h #"pNat u100" yx_nat_256)
				(p #"(pNat q ∧ pNat D) ∧ pNat u100 → pMul q (pMul D u100) = pMul (pMul q D) u100" (by poly))
				(c #"P = pMul D u100 → pMul q P = pMul q (pMul D u100)" (by congr))
				(c1 #"pMul q P = pMul q (pMul D u100) → (pAdd (pMul q P) Z = X ↔ pAdd (pMul q (pMul D u100)) Z = X)" (by congr))
				(c2 #"pMul q (pMul D u100) = pMul (pMul q D) u100 → (pAdd (pMul q (pMul D u100)) Z = X ↔ pAdd (pMul (pMul q D) u100) Z = X)" (by congr))
				(l #"((pNat X ∧ pNat Z) ∧ pNat (pMul q D)) ∧ pAdd (pMul (pMul q D) u100) Z = X → pAdd Z (pMul (pMul q D) u100) = pAdd X (pMul mz u100)" (by lia :cert ((0 1))))
				(t #"((pNat X ∧ pNat Z) ∧ pNat D) ∧ (P = pMul D u100 ∧ (finiteNat q ∧ pAdd (pMul q P) Z = X)) → pNat (pMul q D)" (by taut f m))
				(u #"((pNat X ∧ pNat Z) ∧ pNat D) ∧ (P = pMul D u100 ∧ (finiteNat q ∧ pAdd (pMul q P) Z = X)) → pNat mz" (La1i yv_nat_0))
				(e #"((pNat X ∧ pNat Z) ∧ pNat D) ∧ (P = pMul D u100 ∧ (finiteNat q ∧ pAdd (pMul q P) Z = X)) → pAdd Z (pMul (pMul q D) u100) = pAdd X (pMul mz u100)" (by taut f m h p c c1 c2 l))
				(yx_low_by t u e)))
		(theorem F yx_low_rem ((X P Z D class) (bound q set)) #"((pNat X ∧ pNat Z) ∧ pNat D) ∧ P = pMul D u100 → paRem X P Z → yx_low Z X"
			(proof
				(a #"((pNat X ∧ pNat Z) ∧ pNat D) ∧ (P = pMul D u100 ∧ (finiteNat q ∧ pAdd (pMul q P) Z = X)) → yx_low Z X" yx_low_rem_at)
				(b #"((pNat X ∧ pNat Z) ∧ pNat D) ∧ P = pMul D u100 → finiteNat q ∧ pAdd (pMul q P) Z = X → yx_low Z X" (by taut a))
				(c #"((pNat X ∧ pNat Z) ∧ pNat D) ∧ P = pMul D u100 → (∃ q (finiteNat q ∧ pAdd (pMul q P) Z = X)) → yx_low Z X" (!! opsElim q b))
				(d #"paRem X P Z → ∃ q (finiteNat q ∧ pAdd (pMul q P) Z = X)" anr)
				(by taut c d)))
		(theorem F pub yx_low_trunc ((Q wff) (W K A D class) (k #"yb_bits K mz") (l #"¬ paLT W K") (n #"pNat D") (d #"pow2 K = pMul D u100") (a #"Q → yb_bits W A")) #"Q → yx_low (yw_trunc W K A) A"
			(proof
				(i #"Q → yb_bits K (yw_trunc W K A) ∧ paRem A (pow2 K) (yw_trunc W K A)" (yx_trunc_is k l a))
				(r #"((pNat A ∧ pNat (yw_trunc W K A)) ∧ pNat D) ∧ pow2 K = pMul D u100 → paRem A (pow2 K) (yw_trunc W K A) → yx_low (yw_trunc W K A) A" (!! yx_low_rem q))
				(by taut i r a n d (yb_bits W A) (yb_bits K (yw_trunc W K A)))))
		(theorem F pub yx_low_add ((Q wff) (W A B D class) (n #"pNat D") (d #"pow2 W = pMul D u100") (a #"Q → yb_bits W A") (b #"Q → yb_bits W B")) #"Q → yx_low (yw_add W A B) (pAdd A B)"
			(proof
				(i #"yb_bits W A ∧ yb_bits W B → yb_bits W (yw_add W A B) ∧ yv_add W A B (yw_add W A B)" yw_add_is) (s #"pNat A → pNat B → pNat (pAdd A B)" pAddNat)
				(r #"((pNat (pAdd A B) ∧ pNat (yw_add W A B)) ∧ pNat D) ∧ pow2 W = pMul D u100 → paRem (pAdd A B) (pow2 W) (yw_add W A B) → yx_low (yw_add W A B) (pAdd A B)" (!! yx_low_rem q))
				(by taut i s r n d a b (yb_bits W A) (yb_bits W B) (yb_bits W (yw_add W A B)) (yv_add W A B (yw_add W A B)))))
		(theorem F pub yx_low_shl ((Q wff) (W K A D E class) (k #"pNat K") (n #"pNat D") (d #"pow2 W = pMul D u100") (m #"pNat E") (e #"pow2 K = pMul E u100") (a #"Q → yb_bits W A")) #"Q → yx_low (yw_shl W K A) mz"
			(proof
				(i #"yb_bits W A ∧ pNat K → yb_bits W (yw_shl W K A) ∧ yv_shl W K A (yw_shl W K A)" yw_shl_is) (p #"pNat (pow2 K)" word_powNat) (s #"pNat A ∧ pNat (pow2 K) → pNat (pMul A (pow2 K))" yx_mul)
				(r #"((pNat (pMul A (pow2 K)) ∧ pNat (yw_shl W K A)) ∧ pNat D) ∧ pow2 W = pMul D u100 → paRem (pMul A (pow2 K)) (pow2 W) (yw_shl W K A) → yx_low (yw_shl W K A) (pMul A (pow2 K))" (!! yx_low_rem j))
				(h #"Q → yx_low (yw_shl W K A) (pMul A (pow2 K))" (by taut i p s r k n d a (yb_bits W A) (yb_bits W (yw_shl W K A)) (yv_shl W K A (yw_shl W K A))))
				(na #"Q → pNat A" (by taut a (yb_bits W A))) (ns #"Q → pNat (yw_shl W K A)" (by taut i k a (yb_bits W A) (yb_bits W (yw_shl W K A)))) (np #"Q → pNat (pMul A (pow2 K))" (by taut na p s))
				(z #"Q → pNat mz" (La1i yv_nat_0)) (o #"pNat u100" yx_nat_256) (t #"pNat A ∧ pNat E → pNat (pMul A E)" yx_mul) (ne #"Q → pNat (pMul A E)" (by taut t na m))
				(x #"(pNat A ∧ pNat E) ∧ pNat u100 → pMul A (pMul E u100) = pMul (pMul A E) u100" (by poly)) (c #"pow2 K = pMul E u100 → pMul A (pow2 K) = pMul A (pMul E u100)" (by congr))
				(l #"(pNat (pMul A (pow2 K)) ∧ pNat (pMul A E)) ∧ pMul A (pow2 K) = pMul (pMul A E) u100 → pAdd (pMul A (pow2 K)) (pMul mz u100) = pAdd mz (pMul (pMul A E) u100)" (by lia :cert ((0 1))))
				(q #"pMul A (pow2 K) = pMul A (pMul E u100) ∧ pMul A (pMul E u100) = pMul (pMul A E) u100 → pMul A (pow2 K) = pMul (pMul A E) u100" (mEqTrd anl anr))
				(f #"Q → pAdd (pMul A (pow2 K)) (pMul mz u100) = pAdd mz (pMul (pMul A E) u100)" (by taut na m o x c e q l np ne))
				(yx_low_then ns np z h (yx_low_by z ne f))))
		# the lowest 8 bits are the same
		(theorem F yx_low_end_at ((A R S T class) (i j k l set))
			#"((((pNat A ∧ pNat R) ∧ (pNat S ∧ pNat T)) ∧ ((finiteNat i ∧ finiteNat j) ∧ (finiteNat k ∧ finiteNat l))) ∧ (paLT S u100 ∧ paLT T u100)) ∧ (pAdd A (pMul i u100) = pAdd R (pMul j u100) ∧ (pAdd (pMul k u100) S = A ∧ pAdd (pMul l u100) T = R)) → S = T"
			(proof
				(f1 #"finiteNat i → pNat i" indNatCv) (f2 #"finiteNat j → pNat j" indNatCv) (f3 #"finiteNat k → pNat k" indNatCv) (f4 #"finiteNat l → pNat l" indNatCv)
				(n1 #"pNat i → pNat k → pNat (pAdd i k)" pAddNat) (n2 #"pNat j → pNat l → pNat (pAdd j l)" pAddNat)
				(a #"((((pNat A ∧ pNat R) ∧ (pNat S ∧ pNat T)) ∧ ((pNat i ∧ pNat j) ∧ (pNat k ∧ pNat l))) ∧ (pAdd A (pMul i u100) = pAdd R (pMul j u100) ∧ (pAdd (pMul k u100) S = A ∧ pAdd (pMul l u100) T = R))) ∧ paLT (pAdd i k) (pAdd j l) → ¬ paLT S u100" (by lia :cert ((3 256) (2 1) (0 -1) (1 -1))))
				(b #"((((pNat A ∧ pNat R) ∧ (pNat S ∧ pNat T)) ∧ ((pNat i ∧ pNat j) ∧ (pNat k ∧ pNat l))) ∧ (pAdd A (pMul i u100) = pAdd R (pMul j u100) ∧ (pAdd (pMul k u100) S = A ∧ pAdd (pMul l u100) T = R))) ∧ paLT (pAdd j l) (pAdd i k) → ¬ paLT T u100" (by lia :cert ((3 256) (1 1) (0 1) (2 -1))))
				(c #"(pNat (pAdd i k) ∧ pNat (pAdd j l)) ∧ (¬ paLT (pAdd i k) (pAdd j l) ∧ ¬ paLT (pAdd j l) (pAdd i k)) → pAdd i k = pAdd j l" yz_point)
				(d #"((((pNat A ∧ pNat R) ∧ (pNat S ∧ pNat T)) ∧ ((pNat i ∧ pNat j) ∧ (pNat k ∧ pNat l))) ∧ (pAdd A (pMul i u100) = pAdd R (pMul j u100) ∧ (pAdd (pMul k u100) S = A ∧ pAdd (pMul l u100) T = R))) ∧ pAdd i k = pAdd j l → S = T" (by lia :cert ((2 -1) (1 1) (0 1) (3 -256))))
				(by taut f1 f2 f3 f4 n1 n2 a b c d)))
		(theorem F yx_low_end0 ((A R S T class) (bound i j k l set)) #"(pNat A ∧ pNat R) ∧ (pNat S ∧ pNat T) → yx_low A R → paRem A u100 S → paRem R u100 T → S = T"
			(proof
				(a #"((((pNat A ∧ pNat R) ∧ (pNat S ∧ pNat T)) ∧ ((finiteNat i ∧ finiteNat j) ∧ (finiteNat k ∧ finiteNat l))) ∧ (paLT S u100 ∧ paLT T u100)) ∧ (pAdd A (pMul i u100) = pAdd R (pMul j u100) ∧ (pAdd (pMul k u100) S = A ∧ pAdd (pMul l u100) T = R)) → S = T" yx_low_end_at)
				(b #"finiteNat l ∧ pAdd (pMul l u100) T = R → finiteNat k ∧ pAdd (pMul k u100) S = A → (finiteNat i ∧ finiteNat j) ∧ pAdd A (pMul i u100) = pAdd R (pMul j u100) → ((pNat A ∧ pNat R) ∧ (pNat S ∧ pNat T)) ∧ (paLT S u100 ∧ paLT T u100) → S = T" (by taut a))
				(c #"finiteNat k ∧ pAdd (pMul k u100) S = A → (∃ l (finiteNat l ∧ pAdd (pMul l u100) T = R)) → (finiteNat i ∧ finiteNat j) ∧ pAdd A (pMul i u100) = pAdd R (pMul j u100) → ((pNat A ∧ pNat R) ∧ (pNat S ∧ pNat T)) ∧ (paLT S u100 ∧ paLT T u100) → S = T" (Lcom12 (!! eex l b)))
				(c1 #"(∃ k (finiteNat k ∧ pAdd (pMul k u100) S = A)) → (∃ l (finiteNat l ∧ pAdd (pMul l u100) T = R)) → (finiteNat i ∧ finiteNat j) ∧ pAdd A (pMul i u100) = pAdd R (pMul j u100) → ((pNat A ∧ pNat R) ∧ (pNat S ∧ pNat T)) ∧ (paLT S u100 ∧ paLT T u100) → S = T" (!! eex k c))
				(d #"(finiteNat i ∧ finiteNat j) ∧ pAdd A (pMul i u100) = pAdd R (pMul j u100) → (∃ k (finiteNat k ∧ pAdd (pMul k u100) S = A)) → (∃ l (finiteNat l ∧ pAdd (pMul l u100) T = R)) → ((pNat A ∧ pNat R) ∧ (pNat S ∧ pNat T)) ∧ (paLT S u100 ∧ paLT T u100) → S = T"
					(by taut c1))
				(e#"(∃ i ∃ j ((finiteNat i ∧ finiteNat j) ∧ pAdd A (pMul i u100) = pAdd R (pMul j u100))) → (∃ k (finiteNat k ∧ pAdd (pMul k u100) S = A)) → (∃ l (finiteNat l ∧ pAdd (pMul l u100) T = R)) → ((pNat A ∧ pNat R) ∧ (pNat S ∧ pNat T)) ∧ (paLT S u100 ∧ paLT T u100) → S = T"
					(!! eex i (!! eex j d)))
				(g #"yx_low A R → ∃ i ∃ j ((finiteNat i ∧ finiteNat j) ∧ pAdd A (pMul i u100) = pAdd R (pMul j u100))" Lid)
				(r1 #"paRem A u100 S → paLT S u100 ∧ ∃ k (finiteNat k ∧ pAdd (pMul k u100) S = A)" Lid) (r2 #"paRem R u100 T → paLT T u100 ∧ ∃ l (finiteNat l ∧ pAdd (pMul l u100) T = R)" Lid)
				(by taut e g r1 r2)))
		(theorem F pub yx_low_end ((Q wff) (W A R class) (k #"yb_bits u8 mz") (l #"¬ paLT W u8") (p #"pow2 u8 = u100") (a #"Q → yb_bits W A") (r #"Q → yb_bits W R") (h #"Q → yx_low A R")) #"Q → yw_trunc W u8 A = yw_trunc W u8 R"
			(proof
				(i #"Q → yb_bits u8 (yw_trunc W u8 A) ∧ paRem A (pow2 u8) (yw_trunc W u8 A)" (yx_trunc_is k l a)) (j #"Q → yb_bits u8 (yw_trunc W u8 R) ∧ paRem R (pow2 u8) (yw_trunc W u8 R)" (yx_trunc_is k l r))
				(c1 #"pow2 u8 = u100 → (paRem A (pow2 u8) (yw_trunc W u8 A) ↔ paRem A u100 (yw_trunc W u8 A))" (by congr)) (c2 #"pow2 u8 = u100 → (paRem R (pow2 u8) (yw_trunc W u8 R) ↔ paRem R u100 (yw_trunc W u8 R))" (by congr))
				(t #"(pNat A ∧ pNat R) ∧ (pNat (yw_trunc W u8 A) ∧ pNat (yw_trunc W u8 R)) → yx_low A R → paRem A u100 (yw_trunc W u8 A) → paRem R u100 (yw_trunc W u8 R) → yw_trunc W u8 A = yw_trunc W u8 R" (!! yx_low_end0 q u v w))
				(by taut i j c1 c2 p t a r h (yb_bits W A) (yb_bits W R) (yb_bits u8 (yw_trunc W u8 A)) (yb_bits u8 (yw_trunc W u8 R)))))
))
