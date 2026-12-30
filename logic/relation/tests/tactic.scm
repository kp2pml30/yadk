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
		# A long chain, behind a hypothesis with 10 cases that the goal does not need
		(theorem F pub taut_long ((a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 wff)
				(h0 #"(u0 ∨ v0) ∧ (u1 ∨ v1) ∧ (u2 ∨ v2) ∧ (u3 ∨ v3) ∧ (u4 ∨ v4) ∧ (u5 ∨ v5) ∧ (u6 ∨ v6) ∧ (u7 ∨ v7) ∧ (u8 ∨ v8) ∧ (u9 ∨ v9)")
				(h1 #"a0 ∧ b0 → a1 ∧ b1") (h2 #"a1 ∧ b1 → a2 ∧ b2") (h3 #"a2 ∧ b2 → a3 ∧ b3") (h4 #"(a3 ∧ b3 → a4) ∧ (a4 → b4)")
				(h5 #"a4 ∧ b4 → (a5 ↔ b0)") (h6 #"a5 → (¬ b5 ↔ ¬ a4)") (h7 #"¬ (a5 ∧ b5) ∨ a6 ∧ b6") (h8 #"¬ (a6 → ¬ (a7 ∨ b7))")
				(h9 #"a7 → a8 ∧ (b8 ∨ ¬ a8)") (h10 #"b7 → ¬ ¬ (a8 ∧ (a8 → b8))") (h11 #"a8 ∧ b8 → (¬ (a9 ↔ ¬ b9) ∧ (¬ b9 → ¬ a0))"))
			#"a0 ∧ b0 → a9 ∧ b9" (proof (by taut h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)))
		# A definition as data, also of a constant
		(theorem F pub taut_definition ((R class)) #"strict_order empty_class R → irreflexive R"
			(proof (by taut (strict_order empty_class R))))
		(theorem F pub taut_definition_of_sets ((G class) (a b c set)) #"sub_class a b ∧ strict_order a c → irreflexive c"
			(proof (by taut (strict_order a c))))
		# With names that the statement binds itself
		(theorem F pub inst_bound ((A B wff) (R class) (w set) (bound x y z set) (h #"A → ∀ x ∀ y ∀ z (x ∈ R ∧ y ∈ R → z ∈ R)")) #"A → (x ∈ R ∧ w ∈ R → y ∈ R)"
			(proof (by inst h x w y)))
		(theorem F pub exi_bound ((A wff) (R class) (bound x y set) (h #"A → x ∈ R ∧ x ∈ R")) #"A → ∃ x ∃ y (x ∈ R ∧ y ∈ R)"
			(proof (by exi h x x)))
		# Through definitions by their congruences
		(theorem F pub exi_definition ((C R S class) (a b set) (bound x y set))
			#"strict_order C (compose R (inter_class S (inverse R))) ∧ a ∈ C → ∃ x (strict_order C (compose R (inter_class S (inverse R))) ∧ x ∈ C)"
			(proof
				(h #"strict_order C (compose R (inter_class S (inverse R))) ∧ a ∈ C → strict_order C (compose R (inter_class S (inverse R))) ∧ a ∈ C" Lid)
				(by exi h a)))
		(theorem F pub subst_definition ((C a b set)) #"a = b → (maximal C (restrict (before C a) a) a ↔ maximal C (restrict (before C b) b) b)"
			(proof (by subst)))))
