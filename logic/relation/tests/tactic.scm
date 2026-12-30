(define-library (logic relation tests tactic)
	(import (owl toplevel)
		(core file)
		(prefix (only (logic relation order) F) logic/relation/order:))
	(export F)
	(begin
		(define F (unit "logic/relation/tests/tactic"))
		(import-unit F logic/relation/order:F)
		# What the goal does not need: a hypothesis, and a variable that only a step has
		(theorem F pub taut_unused ((p q r wff) (h #"p ∨ q")) #"r → r" (proof (by taut h)))
		(theorem F pub taut_unused_variable ((A class) (p wff) (bound z set)) #"p → p"
			(proof
				(k #"z ∈ A ∨ ¬ z ∈ A" (by taut))
				(by taut k)))
		# A definition as data, also of a constant
		(theorem F pub taut_definition ((R class)) #"strict_order empty_class R → irreflexive R"
			(proof (by taut (strict_order empty_class R))))
		(theorem F pub taut_definition_of_sets ((G class) (a b c set)) #"sub_class a b ∧ strict_order a c → irreflexive c"
			(proof (by taut (strict_order a c))))
		# Through definitions by their congruences
		(theorem F pub exi_definition ((C R S class) (a b set) (bound x y set))
			#"strict_order C (compose R (inter_class S (inverse R))) ∧ a ∈ C → ∃ x (strict_order C (compose R (inter_class S (inverse R))) ∧ x ∈ C)"
			(proof
				(h #"strict_order C (compose R (inter_class S (inverse R))) ∧ a ∈ C → strict_order C (compose R (inter_class S (inverse R))) ∧ a ∈ C" Lid)
				(by exi h a)))
		(theorem F pub subst_definition ((C a b set)) #"a = b → (maximal C (restrict (before C a) a) a ↔ maximal C (restrict (before C b) b) b)"
			(proof (by subst)))))
