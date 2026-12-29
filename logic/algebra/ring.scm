(define-library (logic algebra ring)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (logic algebra group) F) logic/algebra/group:))
	(export F)
	(begin
		(define F (unit "logic/algebra/ring"))
		(import-unit F logic/algebra/group:F)
		(def F semiring ((C P O M U class) (dummy x y z set)) wff
			#"(monoid C P O ∧ commutative C P) ∧ monoid C M U ∧ ∀ x ∀ y ∀ z (x ∈ C ∧ y ∈ C ∧ z ∈ C → op M x (op P y z) = op P (op M x y) (op M x z) ∧ op M (op P x y) z = op P (op M x z) (op M y z)) ∧ ∀ x (x ∈ C → op M O x = O ∧ op M x O = O)")
		(def F ring ((C P O M U class)) wff #"semiring C P O M U ∧ group C P O")
		(theorem F pub semiring_add ((C P O M U class)) #"semiring C P O M U → monoid C P O" (with-dummies (i j k) '(Lsyl anl an3l)))
		(theorem F pub semiring_add_comm ((C P O M U class)) #"semiring C P O M U → commutative C P" (with-dummies (i j k) '(Lsyl anr an3l)))
		(theorem F pub semiring_mul ((C P O M U class)) #"semiring C P O M U → monoid C M U" (with-dummies (i j k) 'anllr))
		(theorem F distr ((C P O M U A B D class))
			#"semiring C P O M U ∧ (A ∈ C ∧ B ∈ C ∧ D ∈ C) → op M A (op P B D) = op P (op M A B) (op M A D) ∧ op M (op P A B) D = op P (op M A D) (op M B D)"
			(proof
				(hx #"x = A → (∀ y ∀ z (x ∈ C ∧ y ∈ C ∧ z ∈ C → op M x (op P y z) = op P (op M x y) (op M x z) ∧ op M (op P x y) z = op P (op M x z) (op M y z)) ↔ ∀ y ∀ z (A ∈ C ∧ y ∈ C ∧ z ∈ C → op M A (op P y z) = op P (op M A y) (op M A z) ∧ op M (op P A y) z = op P (op M A z) (op M y z)))" (by congr))
				(hy #"y = B → (∀ z (A ∈ C ∧ y ∈ C ∧ z ∈ C → op M A (op P y z) = op P (op M A y) (op M A z) ∧ op M (op P A y) z = op P (op M A z) (op M y z)) ↔ ∀ z (A ∈ C ∧ B ∈ C ∧ z ∈ C → op M A (op P B z) = op P (op M A B) (op M A z) ∧ op M (op P A B) z = op P (op M A z) (op M B z)))" (by congr))
				(hz #"z = D → ((A ∈ C ∧ B ∈ C ∧ z ∈ C → op M A (op P B z) = op P (op M A B) (op M A z) ∧ op M (op P A B) z = op P (op M A z) (op M B z)) ↔ (A ∈ C ∧ B ∈ C ∧ D ∈ C → op M A (op P B D) = op P (op M A B) (op M A D) ∧ op M (op P A B) D = op P (op M A D) (op M B D)))" (by congr))
				(Lmpd anr (!! spec z (Lsyl anr anr) (!! spec y (Lsyl anlr anr) (!! spec x (Lsyl anll anr) (Lsyl anlr anl) hx) hy) hz))))
		(theorem F all_zeros ((bound x set) (C P O M U class)) #"semiring C P O M U → ∀ x (x ∈ C → op M O x = O ∧ op M x O = O)" (with-dummies (j k) (quote anr)))
		(theorem F zeros ((C P O M U A class)) #"semiring C P O M U ∧ A ∈ C → op M O A = O ∧ op M A O = O"
			(proof
				(hx #"x = A → ((x ∈ C → op M O x = O ∧ op M x O = O) ↔ (A ∈ C → op M O A = O ∧ op M A O = O))" (by congr))
				(Lmpd anr (!! spec x anr (Lsyl (!! all_zeros x) anl) hx))))
		(theorem F pub semiring_mul_add ((C P O M U A B D class))
			#"semiring C P O M U → A ∈ C ∧ B ∈ C ∧ D ∈ C → op M A (op P B D) = op P (op M A B) (op M A D)" '(exp (Lsyl anl distr)))
		(theorem F pub semiring_add_mul ((C P O M U A B D class))
			#"semiring C P O M U → A ∈ C ∧ B ∈ C ∧ D ∈ C → op M (op P A B) D = op P (op M A D) (op M B D)" '(exp (Lsyl anr distr)))
		(theorem F pub semiring_zero_mul ((C P O M U A class)) #"semiring C P O M U → A ∈ C → op M O A = O" '(exp (Lsyl anl zeros)))
		(theorem F pub semiring_mul_zero ((C P O M U A class)) #"semiring C P O M U → A ∈ C → op M A O = O" '(exp (Lsyl anr zeros)))))
