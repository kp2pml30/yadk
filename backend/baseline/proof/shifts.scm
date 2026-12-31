# The step of `yb_lshrBy`, whose number of bits is a value
(define-library (backend baseline proof shifts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (backend baseline proof words) is-one)
		(prefix (only (backend baseline proof steps) F) backend/baseline/proof/steps:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/shifts"))
		(import-unit F backend/baseline/proof/steps:F)
		(def F yw_mod ((T M class) (dummy k set)) class #"yw_the {k | pNat k ∧ paRem T M k}")
		(define F
			(is-one F 'pub "yw_mod" '((T M class)) "pNat T ∧ (pNat M ∧ paLT mz M)" (λ (z) (string-append "pNat " z " ∧ paRem T M " z)) "(yw_mod T M)"
				'((r #"pNat M → paLT mz M → pNat T → ∃ z (finiteNat z ∧ paRem T M z)" (!! word_remTotal z))
					(n #"finiteNat z → pNat z" indNatCv)
					(k1 #"T. → finiteNat z ∧ paRem T M z → pNat z ∧ paRem T M z" (by taut n))
					(k2 #"T. → (∃ z (finiteNat z ∧ paRem T M z)) → ∃ z (pNat z ∧ paRem T M z)" (!! eximd z k1))
					(by taut r k2))
				'((n #"pNat M → pNat z → pNat u → paRem T M z → paRem T M u → z = u" word_remUnique) (by taut n))))

		# --A power of a smaller number isn't 0
		(theorem F yw_two () #"pNat u2" (bkM-nat 2))
		(theorem F yw_pow_part((K D W class)) #"((pNat K ∧ pNat D) ∧ pAdd K D = W) ∧ paLT mz (pow2 W) → paLT mz (pow2 K)"
			(proof
				(t #"pNat u2" yw_two)
				(a #"pNat u2 → pNat K → pNat D → pow2 (pAdd K D) = pMul (pow2 K) (pow2 D)" word_powAdd)
				(p1 #"pNat (pow2 K)" word_powNat)
				(p2 #"pNat (pow2 D)" word_powNat)
				(c #"pAdd K D = W → pow2 (pAdd K D) = pow2 W" (by congr))
				(m #"pMul mz (pow2 D) = mz" (Tmul01 p2))
				(e #"pow2 K = mz → pMul (pow2 K) (pow2 D) = pMul mz (pow2 D)" (by congr))
				(l #"pNat (pow2 K) → ¬ pow2 K = mz → paLT mz (pow2 K)" ordNonzero)
				(x #"(pow2 (pAdd K D) = pow2 W ∧ pow2 (pAdd K D) = pMul (pow2 K) (pow2 D)) ∧ (pMul (pow2 K) (pow2 D) = pMul mz (pow2 D) ∧ pMul mz (pow2 D) = mz) → pow2 W = mz"
					(mEqTrd (opsSym anll) (mEqTrd anlr (mEqTrd anrl anrr))))
				(i #"¬ paLT mz mz" (ordIrrefl pZeroNat))
				(f #"pow2 W = mz → (paLT mz (pow2 W) ↔ paLT mz mz)" (by congr))
				(by taut t a p1 p2 c m e l x i f)))
		(theorem F yw_pow_less ((K W class)) #"(pNat K ∧ paLT K W) ∧ paLT mz (pow2 W) → paLT mz (pow2 K)"
			(proof
				(l #"paLT K W → ∃ d (finiteNat d ∧ pAdd (ms K) d = W)" Lid)
				(n #"finiteNat d → pNat d" indNatCv)
				(s #"pNat d → pNat (ms d)" pSuccNat)
				(q #"(pNat K ∧ pNat d) ∧ pAdd (ms K) d = W → pAdd K (ms d) = W" (by lia :cert ((0 1))))
				(p #"((pNat K ∧ pNat (ms d)) ∧ pAdd K (ms d) = W) ∧ paLT mz (pow2 W) → paLT mz (pow2 K)" yw_pow_part)
				(k1 #"pNat K ∧ paLT mz (pow2 W) → finiteNat d ∧ pAdd (ms K) d = W → paLT mz (pow2 K)" (by taut n s q p))
				(k2 #"pNat K ∧ paLT mz (pow2 W) → (∃ d (finiteNat d ∧ pAdd (ms K) d = W)) → paLT mz (pow2 K)" (!! opsElim d k1))
				(by taut l k2)))

		# --The word that it gives
		(theorem F yw_by_some ((W X Y Z K class)) #"is_set K → (pNat K ∧ paRem Y W K) ∧ word_div X (pow2 K) Z → yv_lshrBy W X Y Z"
			(proof
				(d0 #"(pNat k ∧ paRem Y W k) ∧ word_div X (pow2 k) Z → (pNat k ∧ paRem Y W k) ∧ word_div X (pow2 k) Z" Lid)
				(d1 #"(pNat k ∧ paRem Y W k) ∧ word_div X (pow2 k) Z → ∃ s ((pNat s ∧ paRem Y W s) ∧ word_div X (pow2 s) Z)" (by exi d0 k))
				(d2 #"(pNat k ∧ paRem Y W k) ∧ word_div X (pow2 k) Z → yv_lshrBy W X Y Z" d1)
				(c #"k = K → ((pNat k ∧ paRem Y W k) ∧ word_div X (pow2 k) Z ↔ (pNat K ∧ paRem Y W K) ∧ word_div X (pow2 K) Z)" (by congr))
				(e #"k = K → (pNat K ∧ paRem Y W K) ∧ word_div X (pow2 K) Z → yv_lshrBy W X Y Z" (by taut d2 c))
				(!! yi_val0 k e)))
		(theorem F pub yw_lshrBy_is ((W X Y class)) #"yb_bits W X ∧ yb_bits W Y → yb_bits W (yw_lshr W (yw_mod Y W) X) ∧ yv_lshrBy W X Y (yw_lshr W (yw_mod Y W) X)"
			(proof
				(w #"yb_bits W X → (yb_bits W mz ∧ pNat X) ∧ (paLT mz (pow2 W) ∧ pNat W)" yw_width)
				(m #"pNat Y ∧ (pNat W ∧ paLT mz W) → pNat (yw_mod Y W) ∧ paRem Y W (yw_mod Y W)" yw_mod_is)
				(l #"paRem Y W (yw_mod Y W) → paLT (yw_mod Y W) W" anl)
				(p #"(pNat (yw_mod Y W) ∧ paLT (yw_mod Y W) W) ∧ paLT mz (pow2 W) → paLT mz (pow2 (yw_mod Y W))" yw_pow_less)
				(g #"yb_bits W X ∧ (pNat (yw_mod Y W) ∧ paLT mz (pow2 (yw_mod Y W))) → yb_bits W (yw_lshr W (yw_mod Y W) X) ∧ yv_lshr W (yw_mod Y W) X (yw_lshr W (yw_mod Y W) X)" yw_lshr_is)
				(n #"pNat (yw_mod Y W) → is_set (yw_mod Y W)" yn_number)
				(s #"is_set (yw_mod Y W) → (pNat (yw_mod Y W) ∧ paRem Y W (yw_mod Y W)) ∧ word_div X (pow2 (yw_mod Y W)) (yw_lshr W (yw_mod Y W) X) → yv_lshrBy W X Y (yw_lshr W (yw_mod Y W) X)"
					yw_by_some)
				(by taut w m l p g n s (yb_bits W X) (yb_bits W Y) (yv_lshr W (yw_mod Y W) X (yw_lshr W (yw_mod Y W) X)))))
		# all that it may give is that word
		(theorem F yw_lshrBy_one ((W X Y Z class)) #"yb_bits W X ∧ yb_bits W Y → yb_bits W Z ∧ yv_lshrBy W X Y Z → Z = yw_lshr W (yw_mod Y W) X"
			(proof
				(w #"yb_bits W X → (yb_bits W mz ∧ pNat X) ∧ (paLT mz (pow2 W) ∧ pNat W)" yw_width)
				(m #"pNat Y ∧ (pNat W ∧ paLT mz W) → pNat (yw_mod Y W) ∧ paRem Y W (yw_mod Y W)" yw_mod_is)
				(l #"paRem Y W (yw_mod Y W) → paLT (yw_mod Y W) W" anl)
				(p #"(pNat (yw_mod Y W) ∧ paLT (yw_mod Y W) W) ∧ paLT mz (pow2 W) → paLT mz (pow2 (yw_mod Y W))" yw_pow_less)
				(g #"yb_bits W X ∧ (pNat (yw_mod Y W) ∧ paLT mz (pow2 (yw_mod Y W))) → yb_bits W (yw_lshr W (yw_mod Y W) X) ∧ yv_lshr W (yw_mod Y W) X (yw_lshr W (yw_mod Y W) X)" yw_lshr_is)
				(o #"yv_lshrBy W X Y Z → ∃ k ((pNat k ∧ paRem Y W k) ∧ word_div X (pow2 k) Z)" Lid)
				(u #"pNat W → pNat k → pNat (yw_mod Y W) → paRem Y W k → paRem Y W (yw_mod Y W) → k = yw_mod Y W" word_remUnique)
				(c #"k = yw_mod Y W → (word_div X (pow2 k) Z ↔ word_div X (pow2 (yw_mod Y W)) Z)" (by congr))
				(n #"pNat (pow2 (yw_mod Y W))" word_powNat)
				(q #"(pNat (pow2 (yw_mod Y W)) ∧ (pNat Z ∧ pNat (yw_lshr W (yw_mod Y W) X))) ∧ (word_div X (pow2 (yw_mod Y W)) Z ∧ word_div X (pow2 (yw_mod Y W)) (yw_lshr W (yw_mod Y W) X)) → Z = yw_lshr W (yw_mod Y W) X"
					(!! word_quoUniqueD r s anll (Lsyl anl anlr) (Lsyl anr anlr) anrl anrr))
				(k1 #"(yb_bits W X ∧ yb_bits W Y) ∧ yb_bits W Z → (pNat k ∧ paRem Y W k) ∧ word_div X (pow2 k) Z → Z = yw_lshr W (yw_mod Y W) X"
					(by taut w m l p g u c n q (yb_bits W X) (yb_bits W Y) (yb_bits W Z) (yb_bits W (yw_lshr W (yw_mod Y W) X)) (yv_lshr W (yw_mod Y W) X (yw_lshr W (yw_mod Y W) X))))
				(k2 #"(yb_bits W X ∧ yb_bits W Y) ∧ yb_bits W Z → (∃ k ((pNat k ∧ paRem Y W k) ∧ word_div X (pow2 k) Z)) → Z = yw_lshr W (yw_mod Y W) X" (!! opsElim k k1))
				(by taut o k2)))

		# --The step
		(theorem F yz_by_some ((W R S Z class) (bound z set)) #"is_set Z → yb_bits W Z ∧ yv_lshrBy W R S Z → ∃ z (yb_bits W z ∧ yv_lshrBy W R S z)"
			(proof
				(d0 #"yb_bits W u ∧ yv_lshrBy W R S u → yb_bits W u ∧ yv_lshrBy W R S u" Lid)
				(d1 #"yb_bits W u ∧ yv_lshrBy W R S u → ∃ z (yb_bits W z ∧ yv_lshrBy W R S z)" (by exi d0 u))
				(c #"u = Z → (yb_bits W u ∧ yv_lshrBy W R S u ↔ yb_bits W Z ∧ yv_lshrBy W R S Z)" (by congr))
				(e #"u = Z → yb_bits W Z ∧ yv_lshrBy W R S Z → ∃ z (yb_bits W z ∧ yv_lshrBy W R S z)" (by taut d1 c))
				(!! yi_val0 u e)))
		(theorem F pub yz_wide64 () #"yb_wide u40" (proof (e #"u40 = u40" mEqId) (by taut e (yb_wide u40))))
		(theorem F pub yz_lshrBy_any ((Q wff) (W R S class) (r #"Q → yb_bits W R") (s #"Q → yb_bits W S"))
			#"Q → yb_bits W (yw_lshr W (yw_mod S W) R) ∧ yv_lshrBy W R S (yw_lshr W (yw_mod S W) R)"
			(proof (a #"yb_bits W R ∧ yb_bits W S → yb_bits W (yw_lshr W (yw_mod S W) R) ∧ yv_lshrBy W R S (yw_lshr W (yw_mod S W) R)" yw_lshrBy_is) (by taut a r s)))
		(theorem F pub yz_lshrBy
			((Q wff) (P L I F X J A B G M H W R S Z class) (hx #"is_set X") (hj #"is_set J") (ha #"is_set A") (hb #"is_set B") (w #"yb_wide W")
				(a #"Q → yz_is G A W R") (b #"Q → yz_is G B W S") (z #"Q → yb_bits W Z ∧ yv_lshrBy W R S Z") (h #"Q → yi_body P L I F (yb_set G X (pr (yb_bv W) Z)) J M H"))
			#"Q → yi_body P L I F G (yb_let X (yb_lshrBy A B) J) M H"
			(proof
				(r #"(is_set W ∧ is_set R) ∧ is_set S → (yb_wide W ∧ (yb_at G A (yb_bv W) R ∧ yb_at G B (yb_bv W) S) → (∃ v (yb_bits W v ∧ yv_lshrBy W R S v)) → ∀ v (yb_bits W v ∧ yv_lshrBy W R S v → yi_body P L I F (yb_set G X (pr (yb_bv W) v)) J M H) → yi_body P L I F G (yb_let X (yb_lshrBy A B) J) M H)"
					(!! yi_lshrBy v hx hj ha hb))
				(s1 #"yb_bits W R → (is_set W ∧ is_set R) ∧ (pNat W ∧ pNat R)" yz_sets)
				(s2 #"yb_bits W S → (is_set W ∧ is_set S) ∧ (pNat W ∧ pNat S)" yz_sets)
				(s3 #"yb_bits W Z → (is_set W ∧ is_set Z) ∧ (pNat W ∧ pNat Z)" yz_sets)
				(x #"is_set Z → yb_bits W Z ∧ yv_lshrBy W R S Z → ∃ v (yb_bits W v ∧ yv_lshrBy W R S v)" (!! yz_by_some v))
				(o1 #"yb_bits W R ∧ yb_bits W S → yb_bits W v ∧ yv_lshrBy W R S v → v = yw_lshr W (yw_mod S W) R" yw_lshrBy_one)
				(o2 #"yb_bits W R ∧ yb_bits W S → yb_bits W Z ∧ yv_lshrBy W R S Z → Z = yw_lshr W (yw_mod S W) R" yw_lshrBy_one)
				(o3 #"v = yw_lshr W (yw_mod S W) R ∧ Z = yw_lshr W (yw_mod S W) R → v = Z" (mEqTrd anl (opsSym anr)))
				(c #"v = Z → (yi_body P L I F (yb_set G X (pr (yb_bv W) v)) J M H ↔ yi_body P L I F (yb_set G X (pr (yb_bv W) Z)) J M H)" (by congr))
				(g1 #"Q → yb_bits W v ∧ yv_lshrBy W R S v → yi_body P L I F (yb_set G X (pr (yb_bv W) v)) J M H" (by taut o1 o2 o3 c a b z h (yz_is G A W R) (yz_is G B W S)))
				(g2 #"Q → ∀ v (yb_bits W v ∧ yv_lshrBy W R S v → yi_body P L I F (yb_set G X (pr (yb_bv W) v)) J M H)" (!! iald v g1))
				(by taut r s1 s2 s3 x g2 w a b z (yz_is G A W R) (yz_is G B W S))))))
