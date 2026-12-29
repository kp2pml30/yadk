(define-library (logic algebra semigroup)
	(import (owl toplevel)
		(core file)
		(prefix (only (logic algebra operation) F) logic/algebra/operation:)
		(only (logic nat peano logic cong) congr-lemmas)
		(prefix (only (logic nat peano logic cong) F) logic/nat/peano/logic/cong:))
	(export F)
	(begin
		(define F (unit "logic/algebra/semigroup"))
		(import-unit F logic/algebra/operation:F)
		(import-unit F logic/nat/peano/logic/cong:F)
		(define F (congr-lemmas F '((op 3 #f) (op_defined 3 #t))))
		(def F semigroup ((C F class) (dummy x y z set)) wff
			#"∀ x ∀ y ∀ z (x ∈ C ∧ y ∈ C ∧ z ∈ C → op_defined F x y ∧ op F x y ∈ C ∧ op F (op F x y) z = op F x (op F y z))")
		(theorem F semigroup_at ((C F A B D class))
			#"semigroup C F ∧ (A ∈ C ∧ B ∈ C ∧ D ∈ C) → op_defined F A B ∧ op F A B ∈ C ∧ op F (op F A B) D = op F A (op F B D)"
			(proof
				(hx #"x = A → (∀ y ∀ z (x ∈ C ∧ y ∈ C ∧ z ∈ C → op_defined F x y ∧ op F x y ∈ C ∧ op F (op F x y) z = op F x (op F y z)) ↔ ∀ y ∀ z (A ∈ C ∧ y ∈ C ∧ z ∈ C → op_defined F A y ∧ op F A y ∈ C ∧ op F (op F A y) z = op F A (op F y z)))" (by congr))
				(hy #"y = B → (∀ z (A ∈ C ∧ y ∈ C ∧ z ∈ C → op_defined F A y ∧ op F A y ∈ C ∧ op F (op F A y) z = op F A (op F y z)) ↔ ∀ z (A ∈ C ∧ B ∈ C ∧ z ∈ C → op_defined F A B ∧ op F A B ∈ C ∧ op F (op F A B) z = op F A (op F B z)))" (by congr))
				(hz #"z = D → ((A ∈ C ∧ B ∈ C ∧ z ∈ C → op_defined F A B ∧ op F A B ∈ C ∧ op F (op F A B) z = op F A (op F B z)) ↔ (A ∈ C ∧ B ∈ C ∧ D ∈ C → op_defined F A B ∧ op F A B ∈ C ∧ op F (op F A B) D = op F A (op F B D)))" (by congr))
				(Lmpd anr (!! spec z (Lsyl anr anr) (!! spec y (Lsyl anlr anr) (!! spec x (Lsyl anll anr) anl hx) hy) hz))))
		(theorem F pub semigroup_defined ((C F A B class)) #"semigroup C F → A ∈ C ∧ B ∈ C → op_defined F A B"
			'(exp (Lsyl anll (Lsyl semigroup_at (iand anl (iand anr (Lsyl anr anr)))))))
		(theorem F pub semigroup_closed ((C F A B class)) #"semigroup C F → A ∈ C ∧ B ∈ C → op F A B ∈ C"
			'(exp (Lsyl anlr (Lsyl semigroup_at (iand anl (iand anr (Lsyl anr anr)))))))
		(theorem F pub semigroup_assoc ((C F A B D class))
			#"semigroup C F → A ∈ C ∧ B ∈ C ∧ D ∈ C → op F (op F A B) D = op F A (op F B D)" '(exp (Lsyl anr semigroup_at)))))
