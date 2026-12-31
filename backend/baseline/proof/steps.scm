# The steps of a walk through a body. No theorem but `yz_name` has a bound variable, so that a check of 1 does not look into its terms
(define-library (backend baseline proof steps)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-ne bkM-mul)
		(only (model yair raw bodies) stated)
		(only (model yair raw area) pow2-num)
		(prefix (only (backend baseline proof words) F) backend/baseline/proof/words:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/steps"))
		(import-unit F backend/baseline/proof/words:F)
		(define cat string-append)
		(define (sym . parts) (string->symbol (foldr string-append "" parts)))

		(def F yz_is ((G X W R class)) wff #"yb_at G X (yb_bv W) R ∧ yb_bits W R")
		(def F yz_code ((G X S W class)) wff #"yb_at G X (yb_code S) W ∧ yb_bits u40 W")

		# --Facts in a longer context, and parts of them
		(theorem F pub yz_always ((A B wff) (h #"B")) #"A → B" (proof (by taut h)))
		(theorem F pub yz_lift ((A B C wff) (h #"A → C")) #"A ∧ B → C" (proof (by taut h)))
		(theorem F pub yz_last ((A B wff)) #"A ∧ B → B" (proof (by taut)))
		(theorem F pub yz_left ((A B C wff) (h #"A → B ∧ C")) #"A → B" (proof (by taut h)))
		(theorem F pub yz_right ((A B C wff) (h #"A → B ∧ C")) #"A → C" (proof (by taut h)))
		(theorem F pub yz_both ((A B C wff) (h #"A → B") (k #"A → C")) #"A → B ∧ C" (proof (by taut h k)))
		(theorem F pub yz_apply ((A B C wff) (h #"B → C") (k #"A → B")) #"A → C" (proof (by taut h k)))
		(theorem F yz_nat1 () #"pNat u1" (bkM-nat 1))
		(theorem F yz_nat8 () #"pNat u8" (bkM-nat 8))
		(theorem F yz_nat64 () #"pNat u40" (bkM-nat 64))
		(theorem F yz_eight () #"pMul u8 u8 = u40" (bkM-mul 8 8))
		(theorem F yz_one_zero () #"¬ u1 = mz" (bkM-ne 1 0))
		(theorem F pub yz_nat ((Q wff) (W R class) (b #"Q → yb_bits W R")) #"Q → pNat R" (proof (by taut b (yb_bits W R))))
		(theorem F yz_sets ((W R class)) #"yb_bits W R → (is_set W ∧ is_set R) ∧ (pNat W ∧ pNat R)"
			(proof
				(a #"pNat W → is_set W" yn_number)
				(b #"pNat R → is_set R" yn_number)
				(by taut a b (yb_bits W R))))

		# --Bodies are sets
		(theorem F pub yz_set_let ((X O J class)) #"is_set (yb_let X O J)" (proof ym_pair_set))
		(theorem F pub yz_set_do ((O J class)) #"is_set (yb_do O J)" (proof ym_pair_set))
		(theorem F pub yz_set_branch ((X J K class)) #"is_set (yb_branch X J K)" (proof ym_pair_set))
		(theorem F pub yz_set_jump ((B A class)) #"is_set (yb_jump B A)" (proof ym_pair_set))
		(theorem F pub yz_set_exit ((X class)) #"is_set (linux_amd64_exit X)" (proof ym_pair_set))

		# --Names
		(theorem F pub yz_env ((Q wff) (G X V class) (e #"Q → yi_env G")) #"Q → yi_env (yb_set G X V)"
			(proof (a #"yi_env G → yi_env (yb_set G X V)" yi_set_env) (by taut e a)))
		(theorem F pub yz_new ((Q wff) (G X W R class) (hx #"is_set X") (b #"Q → yb_bits W R")) #"Q → yz_is (yb_set G X (pr (yb_bv W) R)) X W R"
			(proof
				(e #"yb_set G X (pr (yb_bv W) R) = yb_set G X (pr (yb_bv W) R)" mEqId)
				(a #"yb_set G X (pr (yb_bv W) R) = yb_set G X (pr (yb_bv W) R) → yb_at (yb_set G X (pr (yb_bv W) R)) X (yb_bv W) R" (yn_here hx))
				(by taut b e a (yz_is (yb_set G X (pr (yb_bv W) R)) X W R))))
		(theorem F pub yz_keep ((Q wff) (G X V A W R class) (ha #"is_set A") (n #"¬ A = X") (h #"Q → yz_is G A W R")) #"Q → yz_is (yb_set G X V) A W R"
			(proof
				(e #"yb_set G X V = yb_set G X V" mEqId)
				(a #"¬ A = X → yb_set G X V = yb_set G X V → yb_at G A (yb_bv W) R → yb_at (yb_set G X V) A (yb_bv W) R" (yn_keep ha))
				(by taut n h e a (yz_is G A W R) (yz_is (yb_set G X V) A W R))))
		(theorem F pub yz_new_code ((Q wff) (G X S R class) (hx #"is_set X") (b #"Q → yb_bits u40 R")) #"Q → yz_code (yb_set G X (pr (yb_code S) R)) X S R"
			(proof
				(e #"yb_set G X (pr (yb_code S) R) = yb_set G X (pr (yb_code S) R)" mEqId)
				(a #"yb_set G X (pr (yb_code S) R) = yb_set G X (pr (yb_code S) R) → yb_at (yb_set G X (pr (yb_code S) R)) X (yb_code S) R" (yn_here hx))
				(by taut b e a (yz_code (yb_set G X (pr (yb_code S) R)) X S R))))
		(theorem F pub yz_keep_code ((Q wff) (G X V A S R class) (ha #"is_set A") (n #"¬ A = X") (h #"Q → yz_code G A S R")) #"Q → yz_code (yb_set G X V) A S R"
			(proof
				(e #"yb_set G X V = yb_set G X V" mEqId)
				(a #"¬ A = X → yb_set G X V = yb_set G X V → yb_at G A (yb_code S) R → yb_at (yb_set G X V) A (yb_code S) R" (yn_keep ha))
				(by taut n h e a (yz_code G A S R) (yz_code (yb_set G X V) A S R))))
		# the values of the names below L in G are those in J
		(def F yz_old ((L G J class) (dummy a t r set)) wff #"∀ a ∀ t ∀ r (pNat a ∧ paLT a L → yb_at G a t r → yb_at J a t r)")
		(theorem F yz_old_at ((L G J class) (a t r set)) #"yz_old L G J → pNat a ∧ paLT a L → yb_at G a t r → yb_at J a t r"
			(proof (h #"yz_old L G J → ∀ a1 ∀ t1 ∀ r1 (pNat a1 ∧ paLT a1 L → yb_at G a1 t1 r1 → yb_at J a1 t1 r1)" Lid) (by inst h a t r)))
		(theorem F yz_old_of ((Q wff) (L G J class) (bound a t r set) (h #"Q → pNat a ∧ paLT a L → yb_at G a t r → yb_at J a t r")) #"Q → yz_old L G J"
			(proof (k #"Q → ∀ a ∀ t ∀ r (pNat a ∧ paLT a L → yb_at G a t r → yb_at J a t r)" (!! iald a (!! iald t (!! iald r h)))) k))
		(theorem F yz_old_classes ((L G J A T R class) (ha #"is_set A") (ht #"is_set T")) #"is_set R → yz_old L G J → pNat A ∧ paLT A L → yb_at G A T R → yb_at J A T R"
			(proof
				(o #"yz_old L G J → pNat a ∧ paLT a L → yb_at G a t r → yb_at J a t r" yz_old_at)
				(c1 #"a = A → (pNat a ∧ paLT a L ↔ pNat A ∧ paLT A L)" (by congr))
				(c2 #"(a = A ∧ t = T) ∧ r = R → (yb_at G a t r ↔ yb_at G A T R)" (by congr))
				(c3 #"(a = A ∧ t = T) ∧ r = R → (yb_at J a t r ↔ yb_at J A T R)" (by congr))
				(k1 #"r = R → a = A ∧ t = T → yz_old L G J → pNat A ∧ paLT A L → yb_at G A T R → yb_at J A T R" (by taut o c1 c2 c3))
				(k2 #"is_set R → a = A ∧ t = T → yz_old L G J → pNat A ∧ paLT A L → yb_at G A T R → yb_at J A T R" (!! yi_val0 r k1))
				(k3 #"t = T → a = A → is_set R → yz_old L G J → pNat A ∧ paLT A L → yb_at G A T R → yb_at J A T R" (by taut k2))
				(k4 #"a = A → is_set R → yz_old L G J → pNat A ∧ paLT A L → yb_at G A T R → yb_at J A T R" (ax_mp ht (!! yi_val0 t k3)))
				(ax_mp ha (!! yi_val0 a k4))))
		(theorem F pub yz_old_set ((Q wff) (G X V class) (x #"pNat X")) #"Q → yz_old X G (yb_set G X V)"
			(proof
				(i #"pNat X → ¬ paLT X X" ordIrrefl)
				(c #"a = X → (paLT a X ↔ paLT X X)" (by congr))
				(e #"yb_set G X V = yb_set G X V" mEqId)
				(s #"¬ a = X → yb_set G X V = yb_set G X V → yb_at G a t r → yb_at (yb_set G X V) a t r" (yn_keep set_is_set))
				(q #"Q → pNat a ∧ paLT a X → yb_at G a t r → yb_at (yb_set G X V) a t r" (by taut x i c e s))
				(!! yz_old_of a t r q)))
		(theorem F yz_old_below ((A L K class)) #"(pNat A ∧ pNat L) ∧ pNat K → paLT A L → ¬ paLT K L → paLT A K" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F pub yz_old_then ((Q wff) (L K G J N class) (l #"pNat L") (k #"pNat K") (o #"¬ paLT K L") (g #"Q → yz_old L G J") (j #"Q → yz_old K J N")) #"Q → yz_old L G N"
			(proof
				(b #"(pNat a ∧ pNat L) ∧ pNat K → paLT a L → ¬ paLT K L → paLT a K" yz_old_below)
				(o1 #"yz_old L G J → pNat a ∧ paLT a L → yb_at G a t r → yb_at J a t r" yz_old_at)
				(o2 #"yz_old K J N → pNat a ∧ paLT a K → yb_at J a t r → yb_at N a t r" yz_old_at)
				(q #"Q → pNat a ∧ paLT a L → yb_at G a t r → yb_at N a t r" (by taut l k o g j b o1 o2))
				(!! yz_old_of a t r q)))
		(theorem F pub yz_old_is ((Q wff) (L G J A W R class) (a #"pNat A") (l #"paLT A L") (g #"Q → yz_old L G J") (h #"Q → yz_is G A W R")) #"Q → yz_is J A W R"
			(proof
				(o #"is_set R → yz_old L G J → pNat A ∧ paLT A L → yb_at G A (yb_bv W) R → yb_at J A (yb_bv W) R" (yz_old_classes (ax_mp a yn_number) ym_pair_set))
				(s #"yb_bits W R → (is_set W ∧ is_set R) ∧ (pNat W ∧ pNat R)" yz_sets)
				(by taut a l g h o s (yz_is G A W R) (yz_is J A W R))))
		(theorem F pub yz_old_code ((Q wff) (L G J A S R class) (a #"pNat A") (l #"paLT A L") (g #"Q → yz_old L G J") (h #"Q → yz_code G A S R")) #"Q → yz_code J A S R"
			(proof
				(o #"is_set R → yz_old L G J → pNat A ∧ paLT A L → yb_at G A (yb_code S) R → yb_at J A (yb_code S) R" (yz_old_classes (ax_mp a yn_number) ym_pair_set))
				(s #"yb_bits u40 R → (is_set u40 ∧ is_set R) ∧ (pNat u40 ∧ pNat R)" yz_sets)
				(by taut a l g h o s (yz_code G A S R) (yz_code J A S R))))
		(theorem F pub yz_bits ((Q wff) (G X W R class) (h #"Q → yz_is G X W R")) #"Q → yb_bits W R" (proof (by taut h (yz_is G X W R))))

		# --Numbers and sums
		(theorem F pub yz_same ((Q wff) (X class)) #"Q → X = X" (proof (La1i mEqId)))
		(theorem F pub yz_assoc ((Q wff) (B M N K class) (m #"pNat M") (n #"pNat N") (e #"pAdd M N = K") (b #"Q → pNat B")) #"Q → pAdd (pAdd B M) N = pAdd B K"
			(proof
				(a #"Q → pAdd (pAdd B M) N = pAdd B (pAdd M N)" (Daddass b (La1i m) (La1i n)))
				(c #"pAdd M N = K → pAdd B (pAdd M N) = pAdd B K" (by congr))
				(d #"Q → pAdd B (pAdd M N) = pAdd B K" (La1i (ax_mp e c)))
				(mEqTrd a d)))
		(theorem F pub yz_swap ((Q wff) (R S Z class) (r #"Q → pNat R") (s #"Q → pNat S") (h #"Q → pAdd S R = Z")) #"Q → pAdd R S = Z"
			(proof (c #"Q → pAdd R S = pAdd S R" (Daddcom r s)) (mEqTrd c h)))

		# --What ops give
		(theorem F yz_rem_here ((T M class)) #"(pNat M ∧ pNat T) ∧ paLT T M → paRem T M T" (proof (a #"pNat M → pNat T → paLT T M → paRem T M T" word_remSmall) (by taut a)))
		(theorem F yz_rem_of ((W T Z class)) #"T = Z ∧ yb_bits W Z → paRem T (pow2 W) Z"
			(proof
				(p #"pNat (pow2 W)" word_powNat)
				(r #"(pNat (pow2 W) ∧ pNat Z) ∧ paLT Z (pow2 W) → paRem Z (pow2 W) Z" yz_rem_here)
				(c #"T = Z → (paRem T (pow2 W) Z ↔ paRem Z (pow2 W) Z)" (by congr))
				(by taut p r c (yb_bits W Z))))
		(theorem F pub yz_add_is ((Q wff) (W R S Z class) (e #"Q → pAdd R S = Z") (b #"Q → yb_bits W Z")) #"Q → yb_bits W Z ∧ yv_add W R S Z"
			(proof
				(r #"pAdd R S = Z ∧ yb_bits W Z → paRem (pAdd R S) (pow2 W) Z" yz_rem_of)
				(s #"pAdd R S = Z ∧ yb_bits W Z → yv_add W R S Z" r)
				(by taut e b s)))
		(theorem F pub yz_sub_is ((Q wff) (W R S Z class) (e #"Q → pAdd Z S = R") (r #"Q → yb_bits W R") (b #"Q → yb_bits W Z")) #"Q → yb_bits W Z ∧ yv_sub W R S Z"
			(proof
				(a #"pAdd Z S = R ∧ yb_bits W R → paRem (pAdd Z S) (pow2 W) R" yz_rem_of)
				(s #"pAdd Z S = R ∧ yb_bits W R → yv_sub W R S Z" a)
				(by taut e r b s)))
		(theorem F pub yz_shl_is ((Q wff) (W K R C Z class) (p #"pow2 K = C") (e #"Q → pMul R C = Z") (b #"Q → yb_bits W Z")) #"Q → yb_bits W Z ∧ yv_shl W K R Z"
			(proof
				(c #"pow2 K = C → pMul R (pow2 K) = pMul R C" (by congr))
				(e1 #"Q → pMul R (pow2 K) = Z" (mEqTrd (La1i (ax_mp p c)) e))
				(a #"pMul R (pow2 K) = Z ∧ yb_bits W Z → paRem (pMul R (pow2 K)) (pow2 W) Z" yz_rem_of)
				(s #"pMul R (pow2 K) = Z ∧ yb_bits W Z → yv_shl W K R Z" a)
				(by taut e1 b s)))
		(theorem F pub yz_zext_is ((Q wff) (W K R class) (l #"¬ paLT K W") (b #"Q → yb_bits K R")) #"Q → yb_bits K R ∧ yv_zext W K R R"
			(proof (e #"R = R" mEqId) (by taut l b e (yv_zext W K R R))))
		(theorem F pub yz_add_any ((Q wff) (W R S class) (r #"Q → yb_bits W R") (s #"Q → yb_bits W S")) #"Q → yb_bits W (yw_add W R S) ∧ yv_add W R S (yw_add W R S)"
			(proof (a #"yb_bits W R ∧ yb_bits W S → yb_bits W (yw_add W R S) ∧ yv_add W R S (yw_add W R S)" yw_add_is) (by taut a r s)))
		(theorem F pub yz_sub_any ((Q wff) (W R S class) (r #"Q → yb_bits W R") (s #"Q → yb_bits W S")) #"Q → yb_bits W (yw_sub W R S) ∧ yv_sub W R S (yw_sub W R S)"
			(proof (a #"yb_bits W R ∧ yb_bits W S → yb_bits W (yw_sub W R S) ∧ yv_sub W R S (yw_sub W R S)" yw_sub_is) (by taut a r s)))
		(theorem F pub yz_shl_any ((Q wff) (W K R class) (k #"pNat K") (r #"Q → yb_bits W R")) #"Q → yb_bits W (yw_shl W K R) ∧ yv_shl W K R (yw_shl W K R)"
			(proof (a #"yb_bits W R ∧ pNat K → yb_bits W (yw_shl W K R) ∧ yv_shl W K R (yw_shl W K R)" yw_shl_is) (by taut a k r)))
		(theorem F pub yz_lshr_any ((Q wff) (W K R class) (k #"pNat K") (l #"paLT mz (pow2 K)") (r #"Q → yb_bits W R")) #"Q → yb_bits W (yw_lshr W K R) ∧ yv_lshr W K R (yw_lshr W K R)"
			(proof (a #"yb_bits W R ∧ (pNat K ∧ paLT mz (pow2 K)) → yb_bits W (yw_lshr W K R) ∧ yv_lshr W K R (yw_lshr W K R)" yw_lshr_is) (by taut a k l r)))
		(theorem F pub yz_trunc_any ((Q wff) (W K R class) (z #"yb_bits K mz") (l #"¬ paLT W K") (r #"Q → yb_bits W R")) #"Q → yb_bits K (yw_trunc W K R) ∧ yv_trunc W K R (yw_trunc W K R)"
			(proof (a #"(yb_bits W R ∧ yb_bits K mz) ∧ ¬ paLT W K → yb_bits K (yw_trunc W K R) ∧ yv_trunc W K R (yw_trunc W K R)" yw_trunc_is) (by taut a z l r)))
		(theorem F pub yz_eq_any ((Q wff) (W R S class)) #"Q → yb_bits u1 (yw_eq W R S) ∧ yv_eq W R S (yw_eq W R S)" (proof (La1i yw_eq_is)))
		(theorem F pub yz_ltu_any ((Q wff) (W R S class)) #"Q → yb_bits u1 (yw_ltu W R S) ∧ yv_ltu W R S (yw_ltu W R S)" (proof (La1i yw_ltu_is)))
		(define F
			(fold
				(λ (F t)
					(define op (car t))
					(define rel (cadr t))
					(define (one F tag cond bit fact)
						(stated F 'pub (sym "yz_" op "_" tag) (list '(Q wff) '(W R S class) (list 'e cond)) (cat "Q → yb_bits u1 " bit " ∧ yv_" op " W R S " bit)
							(list (list 'b (cat "yb_bits u1 " bit) fact) (list 'r (cat bit " = " bit) 'mEqId) `(by taut e b r (,(sym "yv_" op) W R S ,(if (equal? bit "u1") 'u1 'mz))))))
					(one (one F "yes" (cat "Q → " rel) "u1" 'yw_bit1) "no" (cat "Q → ¬ " rel) "mz" 'yw_bit0))
				F '(("eq" "R = S") ("ltu" "paLT R S"))))

		# --Ops
		(theorem F pub yz_const ((Q wff) (P L I F X J G M H K W class) (hx #"is_set X") (hj #"is_set J") (b #"yb_bits K W")
				(h #"Q → yi_body P L I F (yb_set G X (pr (yb_bv K) W)) J M H"))
			#"Q → yi_body P L I F G (yb_let X (yb_const K W) J) M H"
			(proof
				(r #"is_set K ∧ is_set W → yb_bits K W → yi_body P L I F (yb_set G X (pr (yb_bv K) W)) J M H → yi_body P L I F G (yb_let X (yb_const K W) J) M H" (yi_const hx hj))
				(s #"yb_bits K W → (is_set K ∧ is_set W) ∧ (pNat K ∧ pNat W)" yz_sets)
				(by taut r s b h)))
		(define (after width) (cat "yi_body P L I F (yb_set G X (pr (yb_bv " width ") Z)) J M H"))
		(define F
			(fold
				(λ (F t)
					(define op (car t))
					(define width (cadr t))
					(define goal (cat "yi_body P L I F G (yb_let X (yb_" op " A B) J) M H"))
					(stated F 'pub (sym "yz_" op)
						(list '(Q wff) '(P L I F X J A B G M H W R S Z class) '(hx #"is_set X") '(hj #"is_set J") '(ha #"is_set A") '(hb #"is_set B")
							'(a #"Q → yz_is G A W R") '(b #"Q → yz_is G B W S") (list 'z (cat "Q → yb_bits " width " Z ∧ yv_" op " W R S Z")) (list 'h (cat "Q → " (after width))))
						(cat "Q → " goal)
						(list
							(list 'r
								(cat "((is_set W ∧ is_set R) ∧ is_set S) ∧ is_set Z → ((yb_at G A (yb_bv W) R ∧ yb_at G B (yb_bv W) S) ∧ (pNat R ∧ pNat S) → yb_bits " width " Z ∧ yv_" op " W R S Z → " (after width) " → " goal ")")
								(list (sym "yi_" op "_is") 'hx 'hj 'ha 'hb))
							'(s1 #"yb_bits W R → (is_set W ∧ is_set R) ∧ (pNat W ∧ pNat R)" yz_sets)
							'(s2 #"yb_bits W S → (is_set W ∧ is_set S) ∧ (pNat W ∧ pNat S)" yz_sets)
							(list 's3 (cat "yb_bits " width " Z → (is_set " width " ∧ is_set Z) ∧ (pNat " width " ∧ pNat Z)") 'yz_sets)
							'(by taut r s1 s2 s3 a b z h (yz_is G A W R) (yz_is G B W S)))))
				F '(("add" "W") ("sub" "W") ("eq" "u1") ("ltu" "u1"))))
		(define F
			(fold
				(λ (F t)
					(define op (car t))
					(define width (cadr t))
					(define goal (cat "yi_body P L I F G (yb_let X (yb_" op " K A) J) M H"))
					(stated F 'pub (sym "yz_" op)
						(list '(Q wff) '(P L I F X J K A G M H W R Z class) '(hx #"is_set X") '(hj #"is_set J") '(hk #"is_set K") '(ha #"is_set A")
							'(a #"Q → yz_is G A W R") (list 'z (cat "Q → yb_bits " width " Z ∧ yv_" op " W K R Z")) (list 'h (cat "Q → " (after width))))
						(cat "Q → " goal)
						(list
							(list 'r
								(cat "(is_set W ∧ is_set R) ∧ is_set Z → (yb_at G A (yb_bv W) R ∧ pNat R → yb_bits " width " Z ∧ yv_" op " W K R Z → " (after width) " → " goal ")")
								(list (sym "yi_" op "_is") 'hx 'hj 'hk 'ha))
							'(s1 #"yb_bits W R → (is_set W ∧ is_set R) ∧ (pNat W ∧ pNat R)" yz_sets)
							(list 's3 (cat "yb_bits " width " Z → (is_set " width " ∧ is_set Z) ∧ (pNat " width " ∧ pNat Z)") 'yz_sets)
							'(by taut r s1 s3 a z h (yz_is G A W R)))))
				F '(("zext" "K") ("trunc" "K") ("shl" "W") ("lshr" "W"))))

		# --Memory: loads and stores of 8 octets
		(theorem F yz_size () #"ym_size u8" (proof (e #"u8 = u8" mEqId) (by taut e (ym_size u8))))
		(theorem F yz_wide ((R class)) #"yb_bits (pMul u8 u8) R ↔ yb_bits u40 R"
			(proof (c #"pMul u8 u8 = u40 → (yb_bits (pMul u8 u8) R ↔ yb_bits u40 R)" (by congr)) (ax_mp yz_eight c)))
		(theorem F yz_wide_of ((Q wff) (R class) (b #"Q → yb_bits u40 R")) #"Q → yb_bits (pMul u8 u8) R" (proof (w #"yb_bits (pMul u8 u8) R ↔ yb_bits u40 R" yz_wide) (by taut b w)))
		(theorem F pub yz_get ((Q wff) (M R class) (m #"Q → yi_memory M") (a #"Q → ya_area M R u8")) #"Q → ya_word M R u8 (yw_get M R)"
			(proof (g #"yi_memory M ∧ ya_area M R u8 → ya_word M R u8 (yw_get M R)" yw_get_is) (by taut g m a)))
		(theorem F pub yz_word_bits ((Q wff) (M R W class) (w #"Q → ya_word M R u8 W")) #"Q → yb_bits u40 W"
			(proof (c #"yb_bits (pMul u8 u8) W ↔ yb_bits u40 W" yz_wide) (by taut w c (ya_word M R u8 W))))
		(theorem F pub yz_load ((Q wff) (P L I F X J A G M H R W class) (hx #"is_set X") (hj #"is_set J") (ha #"is_set A") (a #"Q → yz_is G A u40 R")
				(m #"Q → yi_memory M") (r #"Q → ya_area M R u8") (w #"Q → ya_word M R u8 W") (h #"Q → yi_body P L I F (yb_set G X (pr (yb_bv u40) W)) J M H"))
			#"Q → yi_body P L I F G (yb_let X (ym_load A u8 u1 ord_na) J) M H"
			(proof
				(l #"((is_set u8 ∧ is_set u1) ∧ is_set R) ∧ is_set W → (((yb_at G A (yb_bv u40) R ∧ ym_access R u8 u1 ord_na) ∧ (ym_mapped M R u8 ∧ pNat R)) ∧ (yb_bits (pMul u8 u8) W ∧ bytes_slice M R u8 = mem_raw_le u8 W) → yi_body P L I F (yb_set G X (pr (yb_bv (pMul u8 u8)) W)) J M H → yi_body P L I F G (yb_let X (ym_load A u8 u1 ord_na) J) M H)"
					(yi_load hx hj ha))
				(c #"pMul u8 u8 = u40 → (yi_body P L I F (yb_set G X (pr (yb_bv (pMul u8 u8)) W)) J M H ↔ yi_body P L I F (yb_set G X (pr (yb_bv u40) W)) J M H)" (by congr))
				(s8 #"is_set u8" (ax_mp yz_nat8 yn_number))
				(s1 #"is_set u1" (ax_mp yz_nat1 yn_number))
				(sr #"yb_bits u40 R → (is_set u40 ∧ is_set R) ∧ (pNat u40 ∧ pNat R)" yz_sets)
				(sw #"yb_bits (pMul u8 u8) W → (is_set (pMul u8 u8) ∧ is_set W) ∧ (pNat (pMul u8 u8) ∧ pNat W)" yz_sets)
				(e1 #"ym_size u8 → ya_area M R u8 → ym_access R u8 u1 ord_na" ya_area_access)
				(e2 #"yi_memory M → ya_area M R u8 → ym_mapped M R u8" ya_area_mapped)
				(e8 #"pMul u8 u8 = u40" yz_eight)
				(z8 #"ym_size u8" yz_size)
				(by taut l c e8 z8 s8 s1 sr sw e1 e2 a m r w h (yz_is G A u40 R) (ya_word M R u8 W))))
		(theorem F pub yz_store ((Q wff) (P L I F J A B G M H R W class) (hj #"is_set J") (ha #"is_set A") (hb #"is_set B") (a #"Q → yz_is G A u40 R") (b #"Q → yz_is G B u40 W")
				(m #"Q → yi_memory M") (r #"Q → ya_area M R u8") (h #"Q → yi_body P L I F G J (ya_put M R u8 W) H"))
			#"Q → yi_body P L I F G (yb_do (ym_store A u8 u1 B ord_na) J) M H"
			(proof
				(l #"((is_set u8 ∧ is_set u1) ∧ is_set R) ∧ is_set W → (((yb_at G A (yb_bv u40) R ∧ yb_at G B (yb_bv (pMul u8 u8)) W) ∧ (ym_access R u8 u1 ord_na ∧ ym_mapped M R u8)) ∧ yb_bits (pMul u8 u8) W → yi_body P L I F G J (seq_write M R (mem_raw_le u8 W) u8) H → yi_body P L I F G (yb_do (ym_store A u8 u1 B ord_na) J) M H)"
					(yi_store hj ha hb))
				(h1 #"Q → yi_body P L I F G J (seq_write M R (mem_raw_le u8 W) u8) H" h)
				(c #"pMul u8 u8 = u40 → (yb_at G B (yb_bv (pMul u8 u8)) W ↔ yb_at G B (yb_bv u40) W)" (by congr))
				(d #"yb_bits (pMul u8 u8) W ↔ yb_bits u40 W" yz_wide)
				(s8 #"is_set u8" (ax_mp yz_nat8 yn_number))
				(s1 #"is_set u1" (ax_mp yz_nat1 yn_number))
				(sr #"yb_bits u40 R → (is_set u40 ∧ is_set R) ∧ (pNat u40 ∧ pNat R)" yz_sets)
				(sw #"yb_bits u40 W → (is_set u40 ∧ is_set W) ∧ (pNat u40 ∧ pNat W)" yz_sets)
				(e1 #"ym_size u8 → ya_area M R u8 → ym_access R u8 u1 ord_na" ya_area_access)
				(e2 #"yi_memory M → ya_area M R u8 → ym_mapped M R u8" ya_area_mapped)
				(e8 #"pMul u8 u8 = u40" yz_eight)
				(z8 #"ym_size u8" yz_size)
				(by taut l c d e8 z8 s8 s1 sr sw e1 e2 a b m r h1 (yz_is G A u40 R) (yz_is G B u40 W))))
		# what holds behind a store
		(theorem F pub yz_put_memory ((Q wff) (M R W class) (r #"Q → yb_bits u40 R") (w #"Q → yb_bits u40 W") (m #"Q → yi_memory M")) #"Q → yi_memory (ya_put M R u8 W)"
			(proof
				(a #"yi_memory M ∧ (seq_of (mem_raw_le u8 W) u8 seq_univ ∧ pNat R) → yi_memory (seq_write M R (mem_raw_le u8 W) u8)" yi_write_memory)
				(b #"pNat u8 → pNat W → seq_of (mem_raw_le u8 W) u8 seq_univ" yf_word)
				(n8 #"pNat u8" yz_nat8)
				(k #"Q → yi_memory (seq_write M R (mem_raw_le u8 W) u8)" (by taut a b n8 r w m (yb_bits u40 R) (yb_bits u40 W)))
				k))
		(theorem F pub yz_put_here ((Q wff) (M R W class) (r #"Q → yb_bits u40 R") (w #"Q → yb_bits u40 W")) #"Q → ya_word (ya_put M R u8 W) R u8 W"
			(proof (ya_word_put yz_nat8 (yz_nat r) (yz_wide_of w))))
		(theorem F yz_put_one ((Q wff) (M R W class) (r #"Q → yb_bits u40 R") (w #"Q → yb_bits u40 W")) #"Q → ya_same_but M (ya_put M R u8 W) (ym_window R u8)"
			(proof (ya_same_put yz_nat8 (yz_nat r) (yz_wide_of w))))
		(theorem F pub yz_put_same ((Q wff) (N M S R W class) (r #"Q → yb_bits u40 R") (w #"Q → yb_bits u40 W") (s #"Q → ya_same_but N M S"))
			#"Q → ya_same_but N (ya_put M R u8 W) (union_class (ym_window R u8) S)"
			(proof (ya_same_then s (yz_put_one r w))))
		(theorem F pub yz_put_area ((Q wff) (M R W P K class) (r #"Q → yb_bits u40 R") (w #"Q → yb_bits u40 W") (a #"Q → ya_area M P K")) #"Q → ya_area (ya_put M R u8 W) P K"
			(proof (ya_area_same (yz_put_one r w) a)))
		(theorem F pub yz_put_word ((Q wff) (M R W P V class) (r #"Q → yb_bits u40 R") (w #"Q → yb_bits u40 W") (o #"Q → ya_apart R u8 P u8") (h #"Q → ya_word M P u8 V"))
			#"Q → ya_word (ya_put M R u8 W) P u8 V"
			(proof
				(s #"Q → ya_same_but M (ya_put M R u8 W) (union_class (ym_window R u8) empty_class)" (yz_put_same r w ya_same_here))
				(u #"Q → ya_out (union_class (ym_window R u8) empty_class) P u8" (ya_out_and o ya_out_none))
				(ya_word_same s u h)))

		# --What several stores change, as part of a few windows `U`
		(theorem F pub yz_into_none ((Q wff) (U class)) #"Q → empty_class ⊆ U"
			(proof (e #"¬ a ∈ empty_class" in_empty) (q #"Q → a ∈ empty_class → a ∈ U" (by taut e)) (!! ya_sub_of a q)))
		(theorem F pub yz_into_and ((Q wff) (X S U class) (h #"Q → X ⊆ U") (k #"Q → S ⊆ U")) #"Q → union_class X S ⊆ U"
			(proof
				(s1 #"X ⊆ U → a ∈ X → a ∈ U" ya_sub_at)
				(s2 #"S ⊆ U → a ∈ S → a ∈ U" ya_sub_at)
				(u #"a ∈ union_class X S ↔ a ∈ X ∨ a ∈ S" in_union)
				(q #"Q → a ∈ union_class X S → a ∈ U" (by taut h k s1 s2 u))
				(!! ya_sub_of a q)))
		(theorem F pub yz_into_next ((Q wff) (X Y S class) (h #"Q → X ⊆ S")) #"Q → X ⊆ union_class Y S"
			(proof
				(s #"X ⊆ S → a ∈ X → a ∈ S" ya_sub_at)
				(u #"a ∈ union_class Y S ↔ a ∈ Y ∨ a ∈ S" in_union)
				(q #"Q → a ∈ X → a ∈ union_class Y S" (by taut h s u))
				(!! ya_sub_of a q)))
		(theorem F pub yz_into_here ((Q wff) (P N R L A B E S class) (n #"pNat N ∧ pNat L") (e #"pAdd B L = E") (l #"¬ paLT N E") (h #"Q → ya_off R P A B"))
			#"Q → ym_window R L ⊆ union_class (ym_window P N) S"
			(proof
				(u #"a ∈ union_class (ym_window P N) S ↔ a ∈ ym_window P N ∨ a ∈ S" in_union)
				(w1 #"a ∈ ym_window R L ↔ seq_win R L a" ya_in_window)
				(w2 #"a ∈ ym_window P N ↔ seq_win P N a" ya_in_window)
				(p #"((ya_off R P A B ∧ pNat N) ∧ (pNat L ∧ (pAdd B L = E ∧ ¬ paLT N E))) ∧ seq_win R L a → seq_win P N a" (!! ya_win_part k i j))
				(q #"Q → a ∈ ym_window R L → a ∈ union_class (ym_window P N) S" (by taut n e l h u w1 w2 p))
				(!! ya_sub_of a q)))
		(theorem F pub yz_same_into ((Q wff) (M N O S T U class) (h #"Q → ya_same_but M N S") (k #"Q → ya_same_but N O T") (i #"Q → S ⊆ U") (j #"Q → T ⊆ U")) #"Q → ya_same_but M O U"
			(proof (ya_same_wider (yz_into_and j i) (ya_same_then h k))))

		# --Blocks as values
		(theorem F pub yz_word_is ((Q wff) (P L B S K class) (hb #"is_set B") (hk #"is_set (pr S K)") (l #"Q → yw_links P L") (p #"pr B (pr S K) ∈ P")) #"Q → yb_bits u40 (yw_word L B)"
			(proof (a #"yw_links P L ∧ pr B (pr S K) ∈ P → yb_bits u40 (yw_word L B) ∧ pr B (yw_word L B) ∈ L" (yw_word_is hb hk)) (by taut a l p)))
		(theorem F pub yz_addr ((Q wff) (P L I F X J B G M H S K class) (hx #"is_set X") (hj #"is_set J") (hb #"is_set B") (hs #"is_set S") (hk #"is_set K") (l #"Q → yw_links P L") (p #"pr B (pr S K) ∈ P")
				(h #"Q → yi_body P L I F (yb_set G X (pr (yb_code S) (yw_word L B))) J M H"))
			#"Q → yi_body P L I F G (yb_let X (yb_addr B) J) M H"
			(proof
				(r #"(is_set S ∧ is_set K) ∧ is_set (yw_word L B) → ((yi_env P ∧ yi_env L) ∧ (pr B (pr S K) ∈ P ∧ pr B (yw_word L B) ∈ L) → yi_body P L I F (yb_set G X (pr (yb_code S) (yw_word L B))) J M H → yi_body P L I F G (yb_let X (yb_addr B) J) M H)"
					(yi_addr hx hj hb))
				(a #"yw_links P L ∧ pr B (pr S K) ∈ P → yb_bits u40 (yw_word L B) ∧ pr B (yw_word L B) ∈ L" (yw_word_is hb ym_pair_set))
				(d #"yw_links P L → (yi_env P ∧ yi_env L) ∧ ∀ b ∀ k (pr b k ∈ P → ∃ w (yb_bits u40 w ∧ pr b w ∈ L))" Lid)
				(s #"yb_bits u40 (yw_word L B) → (is_set u40 ∧ is_set (yw_word L B)) ∧ (pNat u40 ∧ pNat (yw_word L B))" yz_sets)
				(by taut r a d s hs hk l p h)))
		(theorem F pub yz_ptr_word ((Q wff) (P L I F X J A G M H S W class) (hx #"is_set X") (hj #"is_set J") (ha #"is_set A") (hs #"is_set S") (a #"Q → yz_code G A S W")
				(h #"Q → yi_body P L I F (yb_set G X (pr (yb_bv u40) W)) J M H"))
			#"Q → yi_body P L I F G (yb_let X (code_ptr_word A) J) M H"
			(proof
				(r #"is_set S ∧ is_set W → yb_at G A (yb_code S) W → yi_body P L I F (yb_set G X (pr (yb_bv u40) W)) J M H → yi_body P L I F G (yb_let X (code_ptr_word A) J) M H" (yi_ptr_word hx hj ha))
				(s #"yb_bits u40 W → (is_set u40 ∧ is_set W) ∧ (pNat u40 ∧ pNat W)" yz_sets)
				(by taut r s hs a h (yz_code G A S W))))
		(theorem F pub yz_bits_code ((Q wff) (G X S R class) (h #"Q → yz_code G X S R")) #"Q → yb_bits u40 R" (proof (by taut h (yz_code G X S R))))

		# --Branches
		(theorem F yz_pow1 () #"pow2 u1 = u2" (pow2-num 1))
		(theorem F yz_zero_one () #"¬ mz = u1" (bkM-ne 0 1))
		(theorem F yz_bit ((W class)) #"yb_bits u1 W → W = u1 ∨ W = mz"
			(proof
				(p #"pow2 u1 = u2" yz_pow1)
				(n1 #"pNat u1" yz_nat1)
				(c #"pow2 u1 = u2 → (paLT W (pow2 u1) ↔ paLT W u2)" (by congr))
				(e2 #"u2 = ms u1" (by lia))
				(e1 #"u1 = ms mz" (by lia))
				(n0 #"pNat mz" pZeroNat)
				(a #"(pNat W ∧ pNat u1) ∧ u2 = ms u1 → paLT W u2 → paLT W u1 ∨ W = u1" ye_step)
				(b #"(pNat W ∧ pNat mz) ∧ u1 = ms mz → paLT W u1 → paLT W mz ∨ W = mz" ye_step)
				(z #"pNat W → ¬ paLT W mz" ye_none)
				(by taut p c e1 e2 n0 n1 a b z (yb_bits u1 W))))
		(theorem F yz_branch_rule ((P L I F J K X G M H W class) (hj #"is_set J") (hk #"is_set K") (hx #"is_set X"))
			#"yz_is G X u1 W → (W = u1 → yi_body P L I F G J M H) → (W = mz → yi_body P L I F G K M H) → yi_body P L I F G (yb_branch X J K) M H"
			(proof
				(r #"is_set W → (yb_at G X (yb_bv u1) W ∧ (W = u1 ∨ W = mz) → (W = u1 → yi_body P L I F G J M H) → (W = mz → yi_body P L I F G K M H) → yi_body P L I F G (yb_branch X J K) M H)" (yi_branch hj hk hx))
				(s #"yb_bits u1 W → (is_set u1 ∧ is_set W) ∧ (pNat u1 ∧ pNat W)" yz_sets)
				(b #"yb_bits u1 W → W = u1 ∨ W = mz" yz_bit)
				(by taut r s b (yz_is G X u1 W))))
		(theorem F pub yz_branch ((Q wff) (P L I F J K X G M H W class) (hj #"is_set J") (hk #"is_set K") (hx #"is_set X") (x #"Q → yz_is G X u1 W")
				(h #"Q ∧ W = u1 → yi_body P L I F G J M H") (k #"Q ∧ W = mz → yi_body P L I F G K M H"))
			#"Q → yi_body P L I F G (yb_branch X J K) M H"
			(proof (r #"yz_is G X u1 W → (W = u1 → yi_body P L I F G J M H) → (W = mz → yi_body P L I F G K M H) → yi_body P L I F G (yb_branch X J K) M H" (yz_branch_rule hj hk hx)) (by taut r x h k)))
		(theorem F pub yz_branch_yes ((Q wff) (P L I F J K X G M H class) (hj #"is_set J") (hk #"is_set K") (hx #"is_set X") (x #"Q → yz_is G X u1 u1") (h #"Q → yi_body P L I F G J M H"))
			#"Q → yi_body P L I F G (yb_branch X J K) M H"
			(proof (r #"yz_is G X u1 u1 → (u1 = u1 → yi_body P L I F G J M H) → (u1 = mz → yi_body P L I F G K M H) → yi_body P L I F G (yb_branch X J K) M H" (yz_branch_rule hj hk hx)) (n #"¬ u1 = mz" yz_one_zero) (e #"u1 = u1" mEqId) (by taut r x h n e)))
		(theorem F pub yz_branch_no ((Q wff) (P L I F J K X G M H class) (hj #"is_set J") (hk #"is_set K") (hx #"is_set X") (x #"Q → yz_is G X u1 mz") (h #"Q → yi_body P L I F G K M H"))
			#"Q → yi_body P L I F G (yb_branch X J K) M H"
			(proof
				(r #"yz_is G X u1 mz → (mz = u1 → yi_body P L I F G J M H) → (mz = mz → yi_body P L I F G K M H) → yi_body P L I F G (yb_branch X J K) M H" (yz_branch_rule hj hk hx))
				(n #"¬ mz = u1" yz_zero_one)
				(e #"mz = mz" mEqId)
				(by taut r x h n e)))
		(define F
			(fold
				(λ (F t)
					(define op (car t))
					(define rel (cadr t))
					(define term (cat "(yw_" op " W R S)"))
					(stated F 'pub (sym "yz_branch_" op)
						(list '(Q wff) '(P L I F J K X G M H W R S class) '(hj #"is_set J") '(hk #"is_set K") '(hx #"is_set X") (list 'x (cat "Q → yz_is G X u1 " term))
							(list 'h (cat "Q ∧ " rel " → yi_body P L I F G J M H")) (list 'k (cat "Q ∧ ¬ " rel " → yi_body P L I F G K M H")))
						"Q → yi_body P L I F G (yb_branch X J K) M H"
						(list
							(list 'r (cat "yz_is G X u1 " term " → (" term " = u1 → yi_body P L I F G J M H) → (" term " = mz → yi_body P L I F G K M H) → yi_body P L I F G (yb_branch X J K) M H") '(yz_branch_rule hj hk hx))
							(list 'v (cat "yb_bits u1 " term " ∧ yv_" op " W R S " term) (sym "yw_" op "_is"))
							(list 'e (cat term " = u1 ∧ " term " = mz → u1 = mz") '(mEqTrd (opsSym anl) anr))
							'(n #"¬ u1 = mz" yz_one_zero)
							`(by taut r x h k v e n (,(sym "yv_" op) W R S (,(sym "yw_" op) W R S))))))
				F '(("eq" "R = S") ("ltu" "paLT R S"))))

		# --Ends
		(theorem F pub yz_exit ((Q wff) (P L I F X G M H W class) (hx #"is_set X") (x #"Q → yz_is G X u40 W") (h #"Q → pair W (pair M H) ∈ F")) #"Q → yi_body P L I F G (linux_amd64_exit X) M H"
			(proof
				(r #"is_set W → (yb_at G X (yb_bv u40) W → pair W (pair M H) ∈ F → yi_body P L I F G (linux_amd64_exit X) M H)" (yi_exit hx))
				(s #"yb_bits u40 W → (is_set u40 ∧ is_set W) ∧ (pNat u40 ∧ pNat W)" yz_sets)
				(by taut r s x h (yz_is G X u40 W))))
		# the memory gets a name, and what is known of it
		(theorem F pub yz_name ((Q wff) (P L I F G K M H class) (bound x set) (h #"Q ∧ x = M → yi_body P L I F G K x H")) #"Q → yi_body P L I F G K M H"
			(proof (k #"Q → x = M → yi_body P L I F G K x H" (exp h)) (!! yn_memory x k)))
		(theorem F pub yz_name_memory ((Q wff) (M class) (x set) (h #"Q → yi_memory M")) #"Q ∧ x = M → yi_memory x"
			(proof (c #"x = M → (yi_memory x ↔ yi_memory M)" (by congr)) (by taut c h)))
		(theorem F pub yz_name_same ((Q wff) (N M S class) (x set) (h #"Q → ya_same_but N M S")) #"Q ∧ x = M → ya_same_but N x S"
			(proof (ya_same_is anr (Lsyl h anl))))
		(theorem F pub yz_name_word ((Q wff) (M R W class) (x set) (h #"Q → ya_word M R u8 W")) #"Q ∧ x = M → ya_word x R u8 W"
			(proof (ya_word_is anr (Lsyl h anl))))))
