(define-library (logic algebra monoid)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (logic algebra semigroup) F) logic/algebra/semigroup:))
	(export F)
	(begin
		(define F (unit "logic/algebra/monoid"))
		(import-unit F logic/algebra/semigroup:F)
		(def F monoid ((C F E class) (dummy x set)) wff #"semigroup C F ∧ E ∈ C ∧ ∀ x (x ∈ C → op F E x = x ∧ op F x E = x)")
		(theorem F pub monoid_semigroup ((C F E class)) #"monoid C F E → semigroup C F" (with-dummies (i) 'anll))
		(theorem F pub monoid_unit ((C F E class)) #"monoid C F E → E ∈ C" (with-dummies (i) 'anlr))
		(theorem F monoid_at ((C F E A class)) #"monoid C F E ∧ A ∈ C → op F E A = A ∧ op F A E = A"
			(proof
				(hx #"x = A → ((x ∈ C → op F E x = x ∧ op F x E = x) ↔ (A ∈ C → op F E A = A ∧ op F A E = A))" (by congr))
				(Lmpd anr (!! spec x anr (Lsyl anr anl) hx))))
		(theorem F pub monoid_left ((C F E A class)) #"monoid C F E → A ∈ C → op F E A = A" '(exp (Lsyl anl monoid_at)))
		(theorem F pub monoid_right ((C F E A class)) #"monoid C F E → A ∈ C → op F A E = A" '(exp (Lsyl anr monoid_at)))
		(theorem F pub monoid_unit_unique ((C F E D class)) #"monoid C F E → monoid C F D → E = D"
			'(exp (mEqTrd (opsSym (sylc monoid_right anr (Lsyl monoid_unit anl))) (sylc monoid_left anl (Lsyl monoid_unit anr)))))))
