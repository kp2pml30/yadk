(define-library (logic algebra group)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (logic algebra monoid) F) logic/algebra/monoid:))
	(export F)
	(begin
		(define F (unit "logic/algebra/group"))
		(import-unit F logic/algebra/monoid:F)
		(def F group ((C F E class) (dummy x y set)) wff #"monoid C F E ∧ ∀ x (x ∈ C → ∃ y (y ∈ C ∧ op F x y = E ∧ op F y x = E))")
		(theorem F pub group_monoid ((C F E class)) #"group C F E → monoid C F E" (with-dummies (i j) 'anl))
		(theorem F pub group_inverse ((bound y set) (C F E A class)) #"group C F E → A ∈ C → ∃ y (y ∈ C ∧ op F A y = E ∧ op F y A = E)"
			(proof
				(hx #"x = A → ((x ∈ C → ∃ y (y ∈ C ∧ op F x y = E ∧ op F y x = E)) ↔ (A ∈ C → ∃ y (y ∈ C ∧ op F A y = E ∧ op F y A = E)))" (by congr))
				(exp (Lmpd anr (!! spec x anr (Lsyl anr anl) hx)))))
		# From Y A = E: B = E B = (Y A) B = Y (A B)
		(theorem F undo ((G wff) (C F E A B Y class) (m #"G → monoid C F E") (a #"G → A ∈ C") (b #"G → B ∈ C") (y #"G → Y ∈ C")
				(e #"G → op F Y A = E")) #"G → B = op F Y (op F A B)"
			'(mEqTrd (opsSym (sylc monoid_left m b)) (mEqTrd (sylc op_eq (opsSym e) (La1i mEqId))
				(sylc semigroup_assoc (Lsyl monoid_semigroup m) (iand (iand y a) b)))))
		(theorem F pub group_cancel ((C F E A B D class))
			#"group C F E → A ∈ C ∧ B ∈ C ∧ D ∈ C → op F A B = op F A D → B = D"
			'(exp (exp (!! opsUse y (sylc group_inverse anll (Lsyl anll anlr))
				(mEqTrd (undo (Lsyl group_monoid an3l) (Lsyl anll anllr) (Lsyl anlr anllr) (Lsyl anll anr) (Lsyl anr anr))
					(mEqTrd (sylc op_eq (La1i mEqId) anlr)
						(opsSym (undo (Lsyl group_monoid an3l) (Lsyl anll anllr) (Lsyl anr anllr) (Lsyl anll anr) (Lsyl anr anr)))))))))))
