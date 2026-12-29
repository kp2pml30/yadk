(define-library (logic algebra partial)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (logic algebra monoid) F) logic/algebra/monoid:))
	(export F)
	(begin
		(define F (unit "logic/algebra/partial"))
		(import-unit F logic/algebra/monoid:F)
		(def F partial_monoid ((C F E class) (dummy x y z set)) wff
			#"E ∈ C ∧ ∀ x (x ∈ C → op_defined F E x ∧ op F E x = x) ∧ ∀ x ∀ y (x ∈ C ∧ y ∈ C ∧ op_defined F x y → op F x y ∈ C ∧ op_defined F y x ∧ op F x y = op F y x) ∧ ∀ x ∀ y ∀ z (x ∈ C ∧ y ∈ C ∧ z ∈ C ∧ op_defined F x y ∧ op_defined F (op F x y) z → op_defined F y z ∧ op_defined F x (op F y z) ∧ op F (op F x y) z = op F x (op F y z))")
		(theorem F pub partial_unit ((C F E class)) #"partial_monoid C F E → E ∈ C" (with-dummies (i j k) 'an3l))
		(theorem F lefts ((bound x set) (C F E class)) #"partial_monoid C F E → ∀ x (x ∈ C → op_defined F E x ∧ op F E x = x)" (with-dummies (j k) 'anllr))
		(theorem F swaps ((bound x y set) (C F E class)) #"partial_monoid C F E → ∀ x ∀ y (x ∈ C ∧ y ∈ C ∧ op_defined F x y → op F x y ∈ C ∧ op_defined F y x ∧ op F x y = op F y x)" (with-dummies (k) 'anlr))
		(theorem F pub partial_left ((C F E A class)) #"partial_monoid C F E → A ∈ C → op_defined F E A ∧ op F E A = A"
			(proof
				(hx #"x = A → ((x ∈ C → op_defined F E x ∧ op F E x = x) ↔ (A ∈ C → op_defined F E A ∧ op F E A = A))" (by congr))
				(exp (Lmpd anr (!! spec x anr (Lsyl (!! lefts x) anl) hx)))))
		(theorem F pub partial_swap ((C F E A B class))
			#"partial_monoid C F E → A ∈ C ∧ B ∈ C ∧ op_defined F A B → op F A B ∈ C ∧ op_defined F B A ∧ op F A B = op F B A"
			(proof
				(hx #"x = A → (∀ y (x ∈ C ∧ y ∈ C ∧ op_defined F x y → op F x y ∈ C ∧ op_defined F y x ∧ op F x y = op F y x) ↔ ∀ y (A ∈ C ∧ y ∈ C ∧ op_defined F A y → op F A y ∈ C ∧ op_defined F y A ∧ op F A y = op F y A))" (by congr))
				(hy #"y = B → ((A ∈ C ∧ y ∈ C ∧ op_defined F A y → op F A y ∈ C ∧ op_defined F y A ∧ op F A y = op F y A) ↔ (A ∈ C ∧ B ∈ C ∧ op_defined F A B → op F A B ∈ C ∧ op_defined F B A ∧ op F A B = op F B A))" (by congr))
				(exp (Lmpd anr (!! spec y (Lsyl anlr anr) (!! spec x (Lsyl anll anr) (Lsyl (!! swaps x y) anl) hx) hy)))))
		(theorem F pub partial_assoc ((C F E A B D class))
			#"partial_monoid C F E → A ∈ C ∧ B ∈ C ∧ D ∈ C ∧ op_defined F A B ∧ op_defined F (op F A B) D → op_defined F B D ∧ op_defined F A (op F B D) ∧ op F (op F A B) D = op F A (op F B D)"
			(proof
				(hx #"x = A → (∀ y ∀ z (x ∈ C ∧ y ∈ C ∧ z ∈ C ∧ op_defined F x y ∧ op_defined F (op F x y) z → op_defined F y z ∧ op_defined F x (op F y z) ∧ op F (op F x y) z = op F x (op F y z)) ↔ ∀ y ∀ z (A ∈ C ∧ y ∈ C ∧ z ∈ C ∧ op_defined F A y ∧ op_defined F (op F A y) z → op_defined F y z ∧ op_defined F A (op F y z) ∧ op F (op F A y) z = op F A (op F y z)))" (by congr))
				(hy #"y = B → (∀ z (A ∈ C ∧ y ∈ C ∧ z ∈ C ∧ op_defined F A y ∧ op_defined F (op F A y) z → op_defined F y z ∧ op_defined F A (op F y z) ∧ op F (op F A y) z = op F A (op F y z)) ↔ ∀ z (A ∈ C ∧ B ∈ C ∧ z ∈ C ∧ op_defined F A B ∧ op_defined F (op F A B) z → op_defined F B z ∧ op_defined F A (op F B z) ∧ op F (op F A B) z = op F A (op F B z)))" (by congr))
				(hz #"z = D → ((A ∈ C ∧ B ∈ C ∧ z ∈ C ∧ op_defined F A B ∧ op_defined F (op F A B) z → op_defined F B z ∧ op_defined F A (op F B z) ∧ op F (op F A B) z = op F A (op F B z)) ↔ (A ∈ C ∧ B ∈ C ∧ D ∈ C ∧ op_defined F A B ∧ op_defined F (op F A B) D → op_defined F B D ∧ op_defined F A (op F B D) ∧ op F (op F A B) D = op F A (op F B D)))" (by congr))
				(exp (Lmpd anr (!! spec z (Lsyl anllr anr) (!! spec y (Lsyl (Lsyl anlr anll) anr) (!! spec x (Lsyl (Lsyl anll anll) anr) (Lsyl anr anl) hx) hy) hz)))))
		(theorem F defined ((G wff) (C F E A B class) (m #"G → monoid C F E") (a #"G → A ∈ C") (b #"G → B ∈ C")) #"G → op_defined F A B"
			'(sylc semigroup_defined (Lsyl monoid_semigroup m) (iand a b)))
		(theorem F closed ((G wff) (C F E A B class) (m #"G → monoid C F E") (a #"G → A ∈ C") (b #"G → B ∈ C")) #"G → op F A B ∈ C"
			'(sylc semigroup_closed (Lsyl monoid_semigroup m) (iand a b)))
		(define m '(Lsyl anl anl))
		(define x2 '(Lsyl anll anr))
		(define y2 '(Lsyl anlr anr))
		(define x3 '(Lsyl (Lsyl anll anll) anr))
		(define y3 '(Lsyl (Lsyl anlr anll) anr))
		(define z3 '(Lsyl anllr anr))
		(theorem F pub monoid_partial ((C F E class)) #"monoid C F E ∧ commutative C F → partial_monoid C F E"
			`(iand (iand (iand (Lsyl monoid_unit anl)
						(!! iald x (exp (iand (defined ,m (Lsyl monoid_unit ,m) anr) (sylc monoid_left ,m anr)))))
					(!! iald x (!! iald y (exp (iand (iand (closed ,m ,x2 ,y2) (defined ,m ,y2 ,x2)) (sylc commutative_at (Lsyl anr anl) (Lsyl anl anr)))))))
				(!! iald x (!! iald y (!! iald z (exp (iand (iand (defined ,m ,y3 ,z3) (defined ,m ,x3 (closed ,m ,y3 ,z3)))
					(sylc semigroup_assoc (Lsyl monoid_semigroup ,m) (Lsyl anll anr)))))))))))
