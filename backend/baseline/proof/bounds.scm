# What bounds say of comparisons, and comparisons of bounds
(define-library (backend baseline proof bounds)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof steps) F) backend/baseline/proof/steps:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/bounds"))
		(import-unit F backend/baseline/proof/steps:F)

		(theorem F yz_order ((X Y U A class)) #"((pNat X ∧ pNat Y) ∧ (pNat U ∧ pNat A)) ∧ (paLT U A ∧ (¬ paLT U X ∧ ¬ paLT Y A)) → paLT X Y" (proof (by lia :cert ((1 1) (0 1) (2 1)))))
		(theorem F yz_order_no ((X Y L B class)) #"((pNat X ∧ pNat Y) ∧ (pNat L ∧ pNat B)) ∧ (¬ paLT L B ∧ (¬ paLT X L ∧ ¬ paLT B Y)) → ¬ paLT X Y" (proof (by lia :cert ((2 1) (0 1) (1 1)))))
		(theorem F yz_order_ne ((X Y class)) #"pNat X ∧ paLT X Y → ¬ X = Y"
			(proof (i #"pNat X → ¬ paLT X X" ordIrrefl) (c #"X = Y → (paLT X X ↔ paLT X Y)" (by congr)) (by taut i c)))
		(theorem F pub yz_lt_yes ((Q wff) (X Y L U A B class) (c #"paLT U A") (x #"Q → ya_range X L U") (y #"Q → ya_range Y A B")) #"Q → paLT X Y"
			(proof (o #"((pNat X ∧ pNat Y) ∧ (pNat U ∧ pNat A)) ∧ (paLT U A ∧ (¬ paLT U X ∧ ¬ paLT Y A)) → paLT X Y" yz_order) (by taut o c x y (ya_range X L U) (ya_range Y A B))))
		(theorem F pub yz_lt_no ((Q wff) (X Y L U A B class) (c #"¬ paLT L B") (x #"Q → ya_range X L U") (y #"Q → ya_range Y A B")) #"Q → ¬ paLT X Y"
			(proof (o #"((pNat X ∧ pNat Y) ∧ (pNat L ∧ pNat B)) ∧ (¬ paLT L B ∧ (¬ paLT X L ∧ ¬ paLT B Y)) → ¬ paLT X Y" yz_order_no) (by taut o c x y (ya_range X L U) (ya_range Y A B))))
		(theorem F pub yz_ne_below ((Q wff) (X Y L U A B class) (c #"paLT U A") (x #"Q → ya_range X L U") (y #"Q → ya_range Y A B")) #"Q → ¬ X = Y"
			(proof (l #"Q → paLT X Y" (yz_lt_yes c x y)) (n #"pNat X ∧ paLT X Y → ¬ X = Y" yz_order_ne) (by taut l n x (ya_range X L U))))
		(theorem F pub yz_ne_above ((Q wff) (X Y L U A B class) (c #"paLT B L") (x #"Q → ya_range X L U") (y #"Q → ya_range Y A B")) #"Q → ¬ X = Y"
			(proof (n #"Q → ¬ Y = X" (yz_ne_below c y x)) (s #"X = Y → Y = X" (opsSym Lid)) (by taut n s)))
		(theorem F yz_point ((X C class)) #"(pNat X ∧ pNat C) ∧ (¬ paLT X C ∧ ¬ paLT C X) → X = C"
			(proof
				(l #"(pNat X ∧ pNat C) ∧ ¬ paLT C X → paLT X (ms C)" (by lia :cert ((0 1))))
				(s #"(pNat X ∧ pNat C) ∧ ms C = ms C → paLT X (ms C) → paLT X C ∨ X = C" ye_step)
				(e #"ms C = ms C" mEqId)
				(by taut l s e)))
		(theorem F pub yz_eq_point ((Q wff) (X Y C class) (x #"Q → ya_range X C C") (y #"Q → ya_range Y C C")) #"Q → X = Y"
			(proof
				(a #"(pNat X ∧ pNat C) ∧ (¬ paLT X C ∧ ¬ paLT C X) → X = C" yz_point)
				(b #"(pNat Y ∧ pNat C) ∧ (¬ paLT Y C ∧ ¬ paLT C Y) → Y = C" yz_point)
				(a1 #"Q → X = C" (by taut a x (ya_range X C C)))
				(b1 #"Q → Y = C" (by taut b y (ya_range Y C C)))
				(mEqTrd a1 (opsSym b1))))
		(theorem F pub yz_range_eq ((Q wff) (X C class) (n #"pNat C") (h #"Q → X = C")) #"Q → ya_range X C C"
			(proof (r #"Q → ya_range C C C" (ya_range_num n)) (c #"X = C → (ya_range X C C ↔ ya_range C C C)" (by congr)) (by taut r c h)))
		(theorem F yz_up ((X L class)) #"(pNat X ∧ pNat L) ∧ (¬ paLT X L ∧ ¬ X = L) → ¬ paLT X (ms L)"
			(proof (s #"(pNat X ∧ pNat L) ∧ ms L = ms L → paLT X (ms L) → paLT X L ∨ X = L" ye_step) (e #"ms L = ms L" mEqId) (by taut s e)))
		(theorem F yz_down ((X V class)) #"(pNat X ∧ pNat V) ∧ (¬ paLT (ms V) X ∧ ¬ X = ms V) → ¬ paLT V X"
			(proof
				(m #"pNat V → pNat (ms V)" pSuccNat)
				(p #"(pNat X ∧ pNat (ms V)) ∧ (¬ paLT X (ms V) ∧ ¬ paLT (ms V) X) → X = ms V" yz_point)
				(l #"(pNat X ∧ pNat V) ∧ paLT V X → ¬ paLT X (ms V)" (by lia :cert ((0 1))))
				(by taut m p l)))
		(theorem F pub yz_range_up ((Q wff) (X L U V class) (s #"ms L = V") (x #"Q → ya_range X L U") (h #"Q → ¬ X = L")) #"Q → ya_range X V U"
			(proof
				(o #"(pNat X ∧ pNat L) ∧ (¬ paLT X L ∧ ¬ X = L) → ¬ paLT X (ms L)" yz_up)
				(c #"ms L = V → (paLT X (ms L) ↔ paLT X V)" (by congr))
				(d #"ms L = V → (pNat (ms L) ↔ pNat V)" (by congr))
				(m #"pNat L → pNat (ms L)" pSuccNat)
				(by taut o c d m s x h (ya_range X L U) (ya_range X V U))))
		(theorem F pub yz_range_down ((Q wff) (X L U V class) (n #"pNat V") (s #"ms V = U") (x #"Q → ya_range X L U") (h #"Q → ¬ X = U")) #"Q → ya_range X L V"
			(proof
				(o #"(pNat X ∧ pNat V) ∧ (¬ paLT (ms V) X ∧ ¬ X = ms V) → ¬ paLT V X" yz_down)
				(c #"ms V = U → (paLT (ms V) X ↔ paLT U X)" (by congr))
				(d #"ms V = U → (X = ms V ↔ X = U)" (by congr))
				(by taut o c d n s x h (ya_range X L U) (ya_range X L V))))

		(theorem F yz_less_word ((X Z K class)) #"((pNat X ∧ pNat Z) ∧ pNat K) ∧ pAdd K Z = X → pAdd Z K = X ∧ ¬ paLT X Z" (proof (by lia :cert (((0 1)) ((0 1))))))
		(theorem F yz_less_bits ((W X Z class)) #"(yb_bits W X ∧ pNat Z) ∧ ¬ paLT X Z → yb_bits W Z"
			(proof
				(p #"pNat (pow2 W)" word_powNat)
				(o #"((pNat X ∧ pNat Z) ∧ pNat (pow2 W)) ∧ (paLT X (pow2 W) ∧ ¬ paLT X Z) → paLT Z (pow2 W)" (by lia :cert ((1 1) (0 1))))
				(by taut p o (yb_bits W X) (yb_bits W Z))))
		(theorem F yz_less_bounds ((X Z K L U A B class))
			#"(((pNat X ∧ pNat Z) ∧ pNat K) ∧ (pNat A ∧ pNat B)) ∧ ((pAdd Z K = X ∧ (pAdd A K = L ∧ pAdd B K = U)) ∧ (¬ paLT X L ∧ ¬ paLT U X)) → ¬ paLT Z A ∧ ¬ paLT B Z"
			(proof (by lia :cert (((1 1) (3 1) (0 -1)) ((0 1) (4 1) (2 -1))))))
		(theorem F pub yz_range_sub
			((Q wff) (W X K L U A B class) (n #"pNat A ∧ pNat B") (l #"pAdd A K = L") (u #"pAdd B K = U") (x #"Q → ya_range X L U") (b #"Q → yb_bits W X") (k #"Q → yb_bits W K"))
			#"Q → ya_range (yw_sub W X K) A B"
			(proof
				(w #"(pNat X ∧ pNat K) ∧ ¬ paLT X K → ∃ z (finiteNat z ∧ pAdd K z = X)" (!! ya_behind z))
				(f #"finiteNat z → pNat z" indNatCv)
				(o1 #"((pNat X ∧ pNat z) ∧ pNat K) ∧ pAdd K z = X → pAdd z K = X ∧ ¬ paLT X z" yz_less_word)
				(o2 #"(yb_bits W X ∧ pNat z) ∧ ¬ paLT X z → yb_bits W z" yz_less_bits)
				(o3 #"(((pNat X ∧ pNat z) ∧ pNat K) ∧ (pNat A ∧ pNat B)) ∧ ((pAdd z K = X ∧ (pAdd A K = L ∧ pAdd B K = U)) ∧ (¬ paLT X L ∧ ¬ paLT U X)) → ¬ paLT z A ∧ ¬ paLT B z" yz_less_bounds)
				(o4 #"(yb_bits W X ∧ yb_bits W K) ∧ (yb_bits W z ∧ pAdd z K = X) → yw_sub W X K = z" yw_sub_known)
				(c #"yw_sub W X K = z → (ya_range (yw_sub W X K) A B ↔ ya_range z A B)" (by congr))
				(g #"((pNat X ∧ pNat K) ∧ pNat A) ∧ (pAdd A K = L ∧ ¬ paLT X L) → ¬ paLT X K" (by lia :cert ((0 1) (3 1))))
				(k1 #"Q → finiteNat z ∧ pAdd K z = X → ya_range (yw_sub W X K) A B" (by taut f o1 o2 o3 o4 c n l u x b k (ya_range X L U) (ya_range z A B) (yb_bits W X) (yb_bits W K)))
				(k2 #"Q → (∃ z (finiteNat z ∧ pAdd K z = X)) → ya_range (yw_sub W X K) A B" (!! opsElim z k1))
				(by taut w g k2 n l x k (ya_range X L U) (yb_bits W K))))
		(theorem F pub yz_range_below ((Q wff) (W X C V class) (n #"pNat V") (s #"ms V = C") (b #"Q → yb_bits W X") (h #"Q → paLT X C")) #"Q → ya_range X mz V"
			(proof
				(o #"(pNat X ∧ pNat V) ∧ paLT X (ms V) → ¬ paLT V X ∧ ¬ paLT X mz" (by lia :cert (((1 1)) #false)))
				(c #"ms V = C → (paLT X (ms V) ↔ paLT X C)" (by congr))
				(z #"pNat mz" pZeroNat)
				(by taut o c z n s b h (yb_bits W X) (ya_range X mz V))))
		(theorem F pub yz_range_gt ((Q wff) (X L U C V class) (n #"pNat C") (s #"ms C = V") (x #"Q → ya_range X L U") (h #"Q → paLT C X")) #"Q → ya_range X V U"
			(proof
				(o #"(pNat X ∧ pNat C) ∧ paLT C X → ¬ paLT X (ms C)" (by lia :cert ((1 1))))
				(c #"ms C = V → (paLT X (ms C) ↔ paLT X V)" (by congr))
				(d #"ms C = V → (pNat (ms C) ↔ pNat V)" (by congr))
				(m #"pNat C → pNat (ms C)" pSuccNat)
				(by taut o c d m n s x h (ya_range X L U) (ya_range X V U))))
		(theorem F pub yz_range_le ((Q wff) (X L U C class) (n #"pNat C") (x #"Q → ya_range X L U") (h #"Q → ¬ paLT C X")) #"Q → ya_range X L C"
			(proof (by taut n x h (ya_range X L U) (ya_range X L C))))

		(theorem F pub yz_add_zero ((Q wff) (R class) (n #"Q → pNat R")) #"Q → pAdd R mz = R" (proof (z #"pNat R → pAdd R mz = R" pAdd0) (by taut z n)))

		# --Arms that no run takes
		(theorem F pub yz_absurd ((A B C wff) (h #"A → B")) #"A ∧ ¬ B → C" (proof (by taut h)))
		(theorem F pub yz_absurd_no ((A B C wff) (h #"A → ¬ B")) #"A ∧ B → C" (proof (by taut h)))))
