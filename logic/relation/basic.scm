(define-library (logic relation basic)
	(import (owl toplevel)
		(core file)
		(only (logic nat peano logic cong) congr-lemmas)
		(prefix (only (logic relation class) F) logic/relation/class:))
	(export F)
	(begin
		(define F (unit "logic/relation/basic"))
		(import-unit F logic/relation/class:F)
		(def F related ((R A B class)) wff #"pair A B ∈ R")
		(def F relation ((bound x y set) (P (wff x y)) (dummy p set)) class #"{p | ∃ x ∃ y (p = pair x y ∧ P)}")
		(def F relation_on ((C R class) (dummy p x y set)) wff #"∀ p (p ∈ R → ∃ x ∃ y (p = pair x y ∧ x ∈ C ∧ y ∈ C))")
		(def F inverse ((R class) (dummy x y set)) class #"relation x y (related R y x)")
		(def F compose ((R S class) (dummy x y z set)) class #"relation x y (∃ z (related R x z ∧ related S z y))")
		(def F restrict ((R C class) (dummy x y set)) class #"relation x y (related R x y ∧ x ∈ C ∧ y ∈ C)")
		(def F irreflexive ((R class) (dummy x set)) wff #"∀ x ¬ related R x x")
		(def F transitive ((R class) (dummy x y z set)) wff #"∀ x ∀ y ∀ z (related R x y ∧ related R y z → related R x z)")
		(def F total_on ((C R class) (dummy x y set)) wff #"∀ x ∀ y (x ∈ C ∧ y ∈ C ∧ ¬ x = y → related R x y ∨ related R y x)")
		(def F domain_class ((R class) (dummy x y set)) class #"{x | ∃ y related R x y}")
		(def F range_class ((R class) (dummy x y set)) class #"{y | ∃ x related R x y}")
		(define F
			(congr-lemmas F
				'((related 3 #true) (relation_on 2 #true) (inverse 1 #false) (compose 2 #false) (restrict 2 #false) (irreflexive 1 #true)
					(transitive 1 #true) (total_on 2 #true) (domain_class 1 #false) (range_class 1 #false))))
		# What holds of a set that is named as a pair
		(theorem F pair_name ((bound q set) (a b set) (p wff) (h #"q = pair a b → p")) #"p"
			'(ax_mp (pair_is_set set_is_set set_is_set) (!! eex q h)))
		(theorem F in_relation ((bound x y set) (Q class) (P (wff x y))) #"is_set Q → (Q ∈ relation x y P ↔ ∃ x ∃ y (Q = pair x y ∧ P))"
			(proof
				(c1 #"p = q → (∃ x ∃ y (p = pair x y ∧ P) ↔ ∃ x ∃ y (q = pair x y ∧ P))" (by congr))
				(m #"q ∈ relation x y P ↔ ∃ x ∃ y (q = pair x y ∧ P)" (!! in_abs p c1))
				(c2 #"q = Q → (q ∈ relation x y P ↔ Q ∈ relation x y P)" (by congr))
				(c3 #"q = Q → (∃ x ∃ y (q = pair x y ∧ P) ↔ ∃ x ∃ y (Q = pair x y ∧ P))" (by congr))
				(k #"q = Q → (Q ∈ relation x y P ↔ ∃ x ∃ y (Q = pair x y ∧ P))" (by taut m c2 c3))
				(!! eex q k)))
		(theorem F pub related_relation ((bound x y set) (a b set) (q wff) (P (wff x y)) (h #"x = a ∧ y = b → (P ↔ q)"))
			#"related (relation x y P) a b ↔ q"
			(proof
				(m #"related (relation x y P) a b ↔ ∃ x ∃ y (pair a b = pair x y ∧ P)" (ax_mp (pair_is_set set_is_set set_is_set) (!! in_relation x y)))
				(i #"pair a b = pair x y → a = x ∧ b = y" pair_inj_set)
				(sx #"a = x → x = a" Teqcom)
				(sy #"b = y → y = b" Teqcom)
				(f #"pair a b = pair x y ∧ P → q" (by taut i sx sy h))
				(fw #"∃ x ∃ y (pair a b = pair x y ∧ P) → q" (!! eex x (!! eex y f)))
				(e1 #"x = a ↔ x =s a" mSetEq)
				(e2 #"y = b ↔ y =s b" mSetEq)
				(tx #"x = a → a = x" Teqcom)
				(ty #"y = b → b = y" Teqcom)
				(pe #"a = x → b = y → pair a b = pair x y" pair_eq)
				(g #"x =s a → y =s b → q → pair a b = pair x y ∧ P" (by taut e1 e2 tx ty pe h))
				(bw #"q → ∃ x ∃ y (pair a b = pair x y ∧ P)" (!! packTwo x y g))
				(by taut m fw bw)))
		(theorem F pub relation_on_relation ((bound x y set) (G wff) (C class) (P (wff x y)) (h #"G ∧ P → x ∈ C ∧ y ∈ C"))
			#"G → relation_on C (relation x y P)"
			(proof
				(c1 #"p = w → (∃ x ∃ y (p = pair x y ∧ P) ↔ ∃ x ∃ y (w = pair x y ∧ P))" (by congr))
				(m #"w ∈ relation x y P ↔ ∃ x ∃ y (w = pair x y ∧ P)" (!! in_abs p c1))
				(f #"G ∧ (w = pair x y ∧ P) → w = pair x y ∧ x ∈ C ∧ y ∈ C" (by taut h))
				(e #"G ∧ (w = pair x y ∧ P) → ∃ u ∃ v (w = pair u v ∧ u ∈ C ∧ v ∈ C)" (by exi f x y))
				(g #"G → (∃ x ∃ y (w = pair x y ∧ P) → ∃ u ∃ v (w = pair u v ∧ u ∈ C ∧ v ∈ C))" (!! opsElim x (!! opsElim y (exp e))))
				(k #"G → (w ∈ relation x y P → ∃ u ∃ v (w = pair u v ∧ u ∈ C ∧ v ∈ C))" (by taut m g))
				(!! iald w k)))
		(theorem F pub relation_sub ((bound x y set) (G wff) (S class) (P (wff x y)) (h #"G ∧ P → related S x y")) #"G → relation x y P ⊆ S"
			(proof
				(c1 #"p = w → (∃ x ∃ y (p = pair x y ∧ P) ↔ ∃ x ∃ y (w = pair x y ∧ P))" (by congr))
				(m #"w ∈ relation x y P ↔ ∃ x ∃ y (w = pair x y ∧ P)" (!! in_abs p c1))
				(e #"w = pair x y → (w ∈ S ↔ pair x y ∈ S)" (by congr))
				(r #"related S x y ↔ pair x y ∈ S" Lbiid)
				(f #"G → (w = pair x y ∧ P → w ∈ S)" (by taut h e r))
				(g #"G → (∃ x ∃ y (w = pair x y ∧ P) → w ∈ S)" (!! opsElim x (!! opsElim y f)))
				(k #"G → (w ∈ relation x y P → w ∈ S)" (by taut m g))
				(!! iald w k)))
		(theorem F pub related_sub ((R S class) (a b set)) #"R ⊆ S → related R a b → related S a b" 'sub_mem)
		(theorem F pub sub_of_related ((C R S class) (bound x y set)) #"relation_on C R → ∀ x ∀ y (related R x y → related S x y) → R ⊆ S"
			(proof
				(i #"relation_on C R ∧ ∀ x ∀ y (related R x y → related S x y) → (w ∈ R → ∃ u ∃ v (w = pair u v ∧ u ∈ C ∧ v ∈ C))"
					(by inst (relation_on C R) w))
				(h #"relation_on C R ∧ ∀ x ∀ y (related R x y → related S x y) → ∀ x ∀ y (related R x y → related S x y)" anr)
				(j #"relation_on C R ∧ ∀ x ∀ y (related R x y → related S x y) → (related R u v → related S u v)" (by inst h u v))
				(e1 #"w = pair u v → (w ∈ R ↔ pair u v ∈ R)" (by congr))
				(e2 #"w = pair u v → (w ∈ S ↔ pair u v ∈ S)" (by congr))
				(r1 #"related R u v ↔ pair u v ∈ R" Lbiid)
				(r2 #"related S u v ↔ pair u v ∈ S" Lbiid)
				(f #"(relation_on C R ∧ ∀ x ∀ y (related R x y → related S x y)) ∧ w ∈ R → (w = pair u v ∧ u ∈ C ∧ v ∈ C → w ∈ S)"
					(by taut j e1 e2 r1 r2))
				(g #"(relation_on C R ∧ ∀ x ∀ y (related R x y → related S x y)) ∧ w ∈ R → (∃ u ∃ v (w = pair u v ∧ u ∈ C ∧ v ∈ C) → w ∈ S)"
					(!! opsElim u (!! opsElim v f)))
				(k #"relation_on C R ∧ ∀ x ∀ y (related R x y → related S x y) → (w ∈ R → w ∈ S)" (by taut i g))
				(exp (!! iald w k))))
		(theorem F pub related_inverse ((R class) (a b set)) #"related (inverse R) a b ↔ related R b a"
			(proof (c #"x = a ∧ y = b → (related R y x ↔ related R b a)" (by congr)) (!! related_relation x y c)))
		(theorem F pub related_compose ((R S class) (a b set) (bound z set)) #"related (compose R S) a b ↔ ∃ z (related R a z ∧ related S z b)"
			(proof
				(c #"x = a ∧ y = b → (∃ z (related R x z ∧ related S z y) ↔ ∃ z (related R a z ∧ related S z b))" (by congr))
				(!! related_relation x y c)))
		(theorem F pub related_restrict ((R C class) (a b set)) #"related (restrict R C) a b ↔ related R a b ∧ a ∈ C ∧ b ∈ C"
			(proof
				(c #"x = a ∧ y = b → (related R x y ∧ x ∈ C ∧ y ∈ C ↔ related R a b ∧ a ∈ C ∧ b ∈ C)" (by congr))
				(!! related_relation x y c)))
		(theorem F pub related_union ((R S class) (a b set)) #"related (union_class R S) a b ↔ related R a b ∨ related S a b"
			(proof
				(u #"q ∈ union_class R S ↔ q ∈ R ∨ q ∈ S" in_union)
				(e1 #"q = pair a b → (q ∈ union_class R S ↔ pair a b ∈ union_class R S)" (by congr))
				(e2 #"q = pair a b → (q ∈ R ↔ pair a b ∈ R)" (by congr))
				(e3 #"q = pair a b → (q ∈ S ↔ pair a b ∈ S)" (by congr))
				(k #"q = pair a b → (pair a b ∈ union_class R S ↔ pair a b ∈ R ∨ pair a b ∈ S)" (by taut u e1 e2 e3))
				(!! pair_name q k)))
		(theorem F pub compose_on ((C R S class) (bound x y set))
			#"∀ x ∀ y (related (compose R S) x y → x ∈ C ∧ y ∈ C) → relation_on C (compose R S)"
			(proof
				(hh #"∀ x ∀ y (related (compose R S) x y → x ∈ C ∧ y ∈ C) → ∀ x ∀ y (related (compose R S) x y → x ∈ C ∧ y ∈ C)" Lid)
				(i #"∀ x ∀ y (related (compose R S) x y → x ∈ C ∧ y ∈ C) → (related (compose R S) u v → u ∈ C ∧ v ∈ C)" (by inst hh u v))
				(c #"related (compose R S) u v ↔ ∃ z (related R u z ∧ related S z v)" (!! related_compose z))
				(h #"∀ x ∀ y (related (compose R S) x y → x ∈ C ∧ y ∈ C) ∧ ∃ z (related R u z ∧ related S z v) → u ∈ C ∧ v ∈ C" (by taut i c))
				(!! relation_on_relation u v h)))
		(theorem F pub compose_sub ((R S T class) (bound x y set))
			#"∀ x ∀ y (related (compose R S) x y → related T x y) → compose R S ⊆ T"
			(proof
				(hh #"∀ x ∀ y (related (compose R S) x y → related T x y) → ∀ x ∀ y (related (compose R S) x y → related T x y)" Lid)
				(i #"∀ x ∀ y (related (compose R S) x y → related T x y) → (related (compose R S) u v → related T u v)" (by inst hh u v))
				(c #"related (compose R S) u v ↔ ∃ z (related R u z ∧ related S z v)" (!! related_compose z))
				(h #"∀ x ∀ y (related (compose R S) x y → related T x y) ∧ ∃ z (related R u z ∧ related S z v) → related T u v" (by taut i c))
				(!! relation_sub u v h)))
		# Nothing is related where 1 of the 2 relations relates nothing
		(theorem F compose_none_left ((R S class) (a b set) (bound z set) (h #"¬ related R a z")) #"¬ related (compose R S) a b"
			(proof
				(c #"related (compose R S) a b ↔ ∃ z (related R a z ∧ related S z b)" (!! related_compose z))
				(k #"related R a z ∧ related S z b → ¬ related (compose R S) a b" (by taut h))
				(g #"∃ z (related R a z ∧ related S z b) → ¬ related (compose R S) a b" (!! eex z k))
				(by taut c g)))
		(theorem F compose_none_right ((R S class) (a b set) (bound z set) (h #"¬ related S z b")) #"¬ related (compose R S) a b"
			(proof
				(c #"related (compose R S) a b ↔ ∃ z (related R a z ∧ related S z b)" (!! related_compose z))
				(k #"related R a z ∧ related S z b → ¬ related (compose R S) a b" (by taut h))
				(g #"∃ z (related R a z ∧ related S z b) → ¬ related (compose R S) a b" (!! eex z k))
				(by taut c g)))
		# A union of 5 and of 6 relations
		(theorem F related_union5 ((A B C D E class) (a b set))
			#"related (union_class (union_class (union_class (union_class A B) C) D) E) a b ↔ related A a b ∨ related B a b ∨ related C a b ∨ related D a b ∨ related E a b"
			(proof
				(u4 #"related (union_class (union_class (union_class (union_class A B) C) D) E) a b ↔ related (union_class (union_class (union_class A B) C) D) a b ∨ related E a b" related_union)
				(u3 #"related (union_class (union_class (union_class A B) C) D) a b ↔ related (union_class (union_class A B) C) a b ∨ related D a b" related_union)
				(u2 #"related (union_class (union_class A B) C) a b ↔ related (union_class A B) a b ∨ related C a b" related_union)
				(u1 #"related (union_class A B) a b ↔ related A a b ∨ related B a b" related_union)
				(by taut u4 u3 u2 u1)))
		(theorem F related_union6 ((A B C D E H class) (a b set))
			#"related (union_class (union_class (union_class (union_class (union_class A B) C) D) E) H) a b ↔ related A a b ∨ related B a b ∨ related C a b ∨ related D a b ∨ related E a b ∨ related H a b"
			(proof
				(u5 #"related (union_class (union_class (union_class (union_class (union_class A B) C) D) E) H) a b ↔ related (union_class (union_class (union_class (union_class A B) C) D) E) a b ∨ related H a b" related_union)
				(u4 #"related (union_class (union_class (union_class (union_class A B) C) D) E) a b ↔ related A a b ∨ related B a b ∨ related C a b ∨ related D a b ∨ related E a b" related_union5)
				(by taut u5 u4)))
		(theorem F in_union6 ((A B C D E H class) (a set))
			#"a ∈ union_class (union_class (union_class (union_class (union_class A B) C) D) E) H ↔ a ∈ A ∨ a ∈ B ∨ a ∈ C ∨ a ∈ D ∨ a ∈ E ∨ a ∈ H"
			(proof
				(m5 #"a ∈ union_class (union_class (union_class (union_class (union_class A B) C) D) E) H ↔ a ∈ union_class (union_class (union_class (union_class A B) C) D) E ∨ a ∈ H" in_union)
				(m4 #"a ∈ union_class (union_class (union_class (union_class A B) C) D) E ↔ a ∈ union_class (union_class (union_class A B) C) D ∨ a ∈ E" in_union)
				(m3 #"a ∈ union_class (union_class (union_class A B) C) D ↔ a ∈ union_class (union_class A B) C ∨ a ∈ D" in_union)
				(m2 #"a ∈ union_class (union_class A B) C ↔ a ∈ union_class A B ∨ a ∈ C" in_union)
				(m1 #"a ∈ union_class A B ↔ a ∈ A ∨ a ∈ B" in_union)
				(by taut m5 m4 m3 m2 m1)))
		(theorem F sub_union6_5((A B C D E H class)) #"E ⊆ union_class (union_class (union_class (union_class (union_class A B) C) D) E) H"
			(proof
				(m #"x ∈ union_class (union_class (union_class (union_class (union_class A B) C) D) E) H ↔ x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D ∨ x ∈ E ∨ x ∈ H" in_union6)
				(k #"x ∈ E → x ∈ union_class (union_class (union_class (union_class (union_class A B) C) D) E) H" (by taut m))
				(!! ax_gen x k)))
		(theorem F sub_union6_4 ((A B C D E H class)) #"D ⊆ union_class (union_class (union_class (union_class (union_class A B) C) D) E) H"
			(proof
				(m #"x ∈ union_class (union_class (union_class (union_class (union_class A B) C) D) E) H ↔ x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D ∨ x ∈ E ∨ x ∈ H" in_union6)
				(k #"x ∈ D → x ∈ union_class (union_class (union_class (union_class (union_class A B) C) D) E) H" (by taut m))
				(!! ax_gen x k)))
		(theorem F sub_union6_3 ((A B C D E H class)) #"C ⊆ union_class (union_class (union_class (union_class (union_class A B) C) D) E) H"
			(proof
				(m #"x ∈ union_class (union_class (union_class (union_class (union_class A B) C) D) E) H ↔ x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D ∨ x ∈ E ∨ x ∈ H" in_union6)
				(k #"x ∈ C → x ∈ union_class (union_class (union_class (union_class (union_class A B) C) D) E) H" (by taut m))
				(!! ax_gen x k)))
		(theorem F sub_union6_2 ((A B C D E H class)) #"B ⊆ union_class (union_class (union_class (union_class (union_class A B) C) D) E) H"
			(proof
				(m #"x ∈ union_class (union_class (union_class (union_class (union_class A B) C) D) E) H ↔ x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D ∨ x ∈ E ∨ x ∈ H" in_union6)
				(k #"x ∈ B → x ∈ union_class (union_class (union_class (union_class (union_class A B) C) D) E) H" (by taut m))
				(!! ax_gen x k)))
		(theorem F sub_union6_1 ((A B C D E H class)) #"A ⊆ union_class (union_class (union_class (union_class (union_class A B) C) D) E) H"
			(proof
				(m #"x ∈ union_class (union_class (union_class (union_class (union_class A B) C) D) E) H ↔ x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D ∨ x ∈ E ∨ x ∈ H" in_union6)
				(k #"x ∈ A → x ∈ union_class (union_class (union_class (union_class (union_class A B) C) D) E) H" (by taut m))
				(!! ax_gen x k)))
		# All that a relation relates to something, and all that it relates something to
		(theorem F pub in_domain_class ((R class) (a set) (bound y set)) #"a ∈ domain_class R ↔ ∃ y related R a y"
			(proof (c #"x = a → (∃ y related R x y ↔ ∃ y related R a y)" (by congr)) (!! in_abs x c)))
		(theorem F pub in_range_class ((R class) (a set) (bound x set)) #"a ∈ range_class R ↔ ∃ x related R x a"
			(proof (c #"y = a → (∃ x related R x y ↔ ∃ x related R x a)" (by congr)) (!! in_abs y c)))
		(theorem F pub related_inter ((R S class) (a b set)) #"related (inter_class R S) a b ↔ related R a b ∧ related S a b"
			(proof
				(u #"q ∈ inter_class R S ↔ q ∈ R ∧ q ∈ S" in_inter)
				(e1 #"q = pair a b → (q ∈ inter_class R S ↔ pair a b ∈ inter_class R S)" (by congr))
				(e2 #"q = pair a b → (q ∈ R ↔ pair a b ∈ R)" (by congr))
				(e3 #"q = pair a b → (q ∈ S ↔ pair a b ∈ S)" (by congr))
				(k #"q = pair a b → (pair a b ∈ inter_class R S ↔ pair a b ∈ R ∧ pair a b ∈ S)" (by taut u e1 e2 e3))
				(!! pair_name q k)))
		(theorem F pub relation_on_at ((C R class) (a b set)) #"relation_on C R → related R a b → a ∈ C ∧ b ∈ C"
			(proof
				(i #"(relation_on C R ∧ related R a b) ∧ q = pair a b → (q ∈ R → ∃ x ∃ y (q = pair x y ∧ x ∈ C ∧ y ∈ C))"
					(by inst (relation_on C R) q))
				(e #"(relation_on C R ∧ related R a b) ∧ q = pair a b → (q ∈ R ↔ pair a b ∈ R)" (by congr))
				(r #"related R a b ↔ pair a b ∈ R" Lbiid)
				(t1 #"q = pair a b → q = pair x y → pair a b = pair x y" Teqtr3)
				(inj #"pair a b = pair x y → a = x ∧ b = y" pair_inj_set)
				(ca #"a = x → (a ∈ C ↔ x ∈ C)" (by congr))
				(cb #"b = y → (b ∈ C ↔ y ∈ C)" (by congr))
				(f #"(relation_on C R ∧ related R a b) ∧ q = pair a b → (q = pair x y ∧ x ∈ C ∧ y ∈ C → a ∈ C ∧ b ∈ C)" (by taut t1 inj ca cb))
				(g #"(relation_on C R ∧ related R a b) ∧ q = pair a b → (∃ x ∃ y (q = pair x y ∧ x ∈ C ∧ y ∈ C) → a ∈ C ∧ b ∈ C)"
					(!! opsElim x (!! opsElim y f)))
				(k #"(relation_on C R ∧ related R a b) ∧ q = pair a b → a ∈ C ∧ b ∈ C" (by taut i e r g))
				(exp (!! opsUse q (La1i (pair_is_set set_is_set set_is_set)) k))))
		(theorem F pub relation_on_wider ((C D R class)) #"relation_on C R → C ⊆ D → relation_on D R"
			(proof
				(i #"relation_on C R ∧ C ⊆ D → (w ∈ R → ∃ x ∃ y (w = pair x y ∧ x ∈ C ∧ y ∈ C))" (by inst (relation_on C R) w))
				(sx #"relation_on C R ∧ C ⊆ D → (x ∈ C → x ∈ D)" (by inst (sub_class C D) x))
				(sy #"relation_on C R ∧ C ⊆ D → (y ∈ C → y ∈ D)" (by inst (sub_class C D) y))
				(f #"relation_on C R ∧ C ⊆ D → (w = pair x y ∧ x ∈ C ∧ y ∈ C → w = pair x y ∧ x ∈ D ∧ y ∈ D)" (by taut sx sy))
				(g #"relation_on C R ∧ C ⊆ D → (∃ x ∃ y (w = pair x y ∧ x ∈ C ∧ y ∈ C) → ∃ x ∃ y (w = pair x y ∧ x ∈ D ∧ y ∈ D))"
					(!! eximd x (!! eximd y f)))
				(k #"relation_on C R ∧ C ⊆ D → (w ∈ R → ∃ x ∃ y (w = pair x y ∧ x ∈ D ∧ y ∈ D))" (by taut i g))
				(exp (!! iald w k))))
		(theorem F pub relation_on_sub ((C R S class)) #"relation_on C R → S ⊆ R → relation_on C S"
			(proof
				(i #"relation_on C R ∧ S ⊆ R → (w ∈ R → ∃ x ∃ y (w = pair x y ∧ x ∈ C ∧ y ∈ C))" (by inst (relation_on C R) w))
				(s #"relation_on C R ∧ S ⊆ R → (w ∈ S → w ∈ R)" (by inst (sub_class S R) w))
				(k #"relation_on C R ∧ S ⊆ R → (w ∈ S → ∃ x ∃ y (w = pair x y ∧ x ∈ C ∧ y ∈ C))" (by taut i s))
				(exp (!! iald w k))))
		(theorem F pub relation_on_inverse ((C R class)) #"relation_on C R → relation_on C (inverse R)"
			(proof
				(a #"relation_on C R → related R y x → y ∈ C ∧ x ∈ C" relation_on_at)
				(h #"relation_on C R ∧ related R y x → x ∈ C ∧ y ∈ C" (by taut a))
				(!! relation_on_relation x y h)))
		(theorem F pub relation_on_restrict ((R C class)) #"relation_on C (restrict R C)"
			(proof
				(h #"T. ∧ (related R x y ∧ x ∈ C ∧ y ∈ C) → x ∈ C ∧ y ∈ C" (by taut))
				(ax_mp tru (!! relation_on_relation x y h))))
		(theorem F pub relation_on_union ((C R S class)) #"relation_on C R ∧ relation_on C S → relation_on C (union_class R S)"
			(proof
				(i #"relation_on C R ∧ relation_on C S → (w ∈ R → ∃ x ∃ y (w = pair x y ∧ x ∈ C ∧ y ∈ C))" (by inst (relation_on C R) w))
				(j #"relation_on C R ∧ relation_on C S → (w ∈ S → ∃ x ∃ y (w = pair x y ∧ x ∈ C ∧ y ∈ C))" (by inst (relation_on C S) w))
				(u #"w ∈ union_class R S ↔ w ∈ R ∨ w ∈ S" in_union)
				(k #"relation_on C R ∧ relation_on C S → (w ∈ union_class R S → ∃ x ∃ y (w = pair x y ∧ x ∈ C ∧ y ∈ C))" (by taut i j u))
				(!! iald w k)))
		(theorem F pub relation_on_inter ((C R S class)) #"relation_on C R → relation_on C (inter_class R S)"
			(proof
				(s #"inter_class R S ⊆ R" inter_sub_left)
				(a #"relation_on C R → inter_class R S ⊆ R → relation_on C (inter_class R S)" relation_on_sub)
				(by taut s a)))
		(theorem F pub restrict_sub ((R C class)) #"restrict R C ⊆ R"
			(proof
				(h #"T. ∧ (related R x y ∧ x ∈ C ∧ y ∈ C) → related R x y" (by taut))
				(ax_mp tru (!! relation_sub x y h))))
		(theorem F pub irreflexive_at ((R class) (a set)) #"irreflexive R → ¬ related R a a" (proof (by inst (irreflexive R) a)))
		(theorem F pub irreflexive_sub ((R S class)) #"S ⊆ R → irreflexive R → irreflexive S"
			(proof
				(i #"S ⊆ R ∧ irreflexive R → ¬ related R x x" (by inst (irreflexive R) x))
				(s #"S ⊆ R → related S x x → related R x x" related_sub)
				(k #"S ⊆ R ∧ irreflexive R → ¬ related S x x" (by taut i s))
				(exp (!! iald x k))))
		(theorem F pub irreflexive_inverse ((R class)) #"irreflexive R → irreflexive (inverse R)"
			(proof
				(i #"irreflexive R → ¬ related R x x" (by inst (irreflexive R) x))
				(v #"related (inverse R) x x ↔ related R x x" related_inverse)
				(k #"irreflexive R → ¬ related (inverse R) x x" (by taut i v))
				(!! iald x k)))
		(theorem F pub transitive_at ((R class) (a b c set)) #"transitive R → related R a b ∧ related R b c → related R a c"
			(proof (by inst (transitive R) a b c)))
		(theorem F pub transitive_inverse ((R class)) #"transitive R → transitive (inverse R)"
			(proof
				(t #"transitive R → (related R z y ∧ related R y x → related R z x)" (by inst (transitive R) z y x))
				(v1 #"related (inverse R) x y ↔ related R y x" related_inverse)
				(v2 #"related (inverse R) y z ↔ related R z y" related_inverse)
				(v3 #"related (inverse R) x z ↔ related R z x" related_inverse)
				(k #"transitive R → (related (inverse R) x y ∧ related (inverse R) y z → related (inverse R) x z)" (by taut t v1 v2 v3))
				(!! iald x (!! iald y (!! iald z k)))))
		(theorem F pub transitive_restrict ((R C class)) #"transitive R → transitive (restrict R C)"
			(proof
				(t #"transitive R → (related R x y ∧ related R y z → related R x z)" (by inst (transitive R) x y z))
				(v1 #"related (restrict R C) x y ↔ related R x y ∧ x ∈ C ∧ y ∈ C" related_restrict)
				(v2 #"related (restrict R C) y z ↔ related R y z ∧ y ∈ C ∧ z ∈ C" related_restrict)
				(v3 #"related (restrict R C) x z ↔ related R x z ∧ x ∈ C ∧ z ∈ C" related_restrict)
				(k #"transitive R → (related (restrict R C) x y ∧ related (restrict R C) y z → related (restrict R C) x z)" (by taut t v1 v2 v3))
				(!! iald x (!! iald y (!! iald z k)))))
		(theorem F pub transitive_inter ((R S class)) #"transitive R ∧ transitive S → transitive (inter_class R S)"
			(proof
				(t #"transitive R ∧ transitive S → (related R x y ∧ related R y z → related R x z)" (by inst (transitive R) x y z))
				(u #"transitive R ∧ transitive S → (related S x y ∧ related S y z → related S x z)" (by inst (transitive S) x y z))
				(v1 #"related (inter_class R S) x y ↔ related R x y ∧ related S x y" related_inter)
				(v2 #"related (inter_class R S) y z ↔ related R y z ∧ related S y z" related_inter)
				(v3 #"related (inter_class R S) x z ↔ related R x z ∧ related S x z" related_inter)
				(k #"transitive R ∧ transitive S → (related (inter_class R S) x y ∧ related (inter_class R S) y z → related (inter_class R S) x z)"
					(by taut t u v1 v2 v3))
				(!! iald x (!! iald y (!! iald z k)))))
		(theorem F pub transitive_compose ((R class)) #"transitive R → compose R R ⊆ R"
			(proof
				(t #"transitive R → (related R x z ∧ related R z y → related R x y)" (by inst (transitive R) x z y))
				(h #"transitive R ∧ ∃ z (related R x z ∧ related R z y) → related R x y" (imp (!! opsElim z t)))
				(!! relation_sub x y h)))
		(theorem F pub total_on_at ((C R class) (a b set)) #"total_on C R → a ∈ C ∧ b ∈ C ∧ ¬ a = b → related R a b ∨ related R b a"
			(proof (by inst (total_on C R) a b)))
		(theorem F pub total_on_inverse ((C R class)) #"total_on C R → total_on C (inverse R)"
			(proof
				(t #"total_on C R → (x ∈ C ∧ y ∈ C ∧ ¬ x = y → related R x y ∨ related R y x)" (by inst (total_on C R) x y))
				(v1 #"related (inverse R) x y ↔ related R y x" related_inverse)
				(v2 #"related (inverse R) y x ↔ related R x y" related_inverse)
				(k #"total_on C R → (x ∈ C ∧ y ∈ C ∧ ¬ x = y → related (inverse R) x y ∨ related (inverse R) y x)" (by taut t v1 v2))
				(!! iald x (!! iald y k))))
		(theorem F pub total_on_restrict ((C D R class)) #"total_on C R → D ⊆ C → total_on D (restrict R D)"
			(proof
				(t #"total_on C R ∧ D ⊆ C → (x ∈ C ∧ y ∈ C ∧ ¬ x = y → related R x y ∨ related R y x)" (by inst (total_on C R) x y))
				(sx #"total_on C R ∧ D ⊆ C → (x ∈ D → x ∈ C)" (by inst (sub_class D C) x))
				(sy #"total_on C R ∧ D ⊆ C → (y ∈ D → y ∈ C)" (by inst (sub_class D C) y))
				(v1 #"related (restrict R D) x y ↔ related R x y ∧ x ∈ D ∧ y ∈ D" related_restrict)
				(v2 #"related (restrict R D) y x ↔ related R y x ∧ y ∈ D ∧ x ∈ D" related_restrict)
				(k #"total_on C R ∧ D ⊆ C → (x ∈ D ∧ y ∈ D ∧ ¬ x = y → related (restrict R D) x y ∨ related (restrict R D) y x)"
					(by taut t sx sy v1 v2))
				(exp (!! iald x (!! iald y k)))))
		# A relation on a set is a set: a pair of 2 members of `c` is a part of the parts of `c`
		(def F local part_of ((a b set) (dummy z set)) wff #"∀ z (z ∈_set a → z ∈_set b)")
		(def F local has_parts ((c d set) (dummy y set)) wff #"∀ y (part_of y c → y ∈_set d)")
		(theorem F pair_part ((u v c d w set)) #"has_parts c d ∧ (u ∈_set c ∧ v ∈_set c) ∧ w = pair u v → part_of w d"
			(proof
				(s1 #"has_parts c d ∧ (u ∈_set c ∧ v ∈_set c) ∧ w = pair u v → (part_of s c → s ∈_set d)" (by inst (has_parts c d) s))
				(e #"has_parts c d ∧ (u ∈_set c ∧ v ∈_set c) ∧ w = pair u v → (s ∈_class w ↔ s ∈_class pair u v)" (by congr))
				(m #"s ∈_class w ↔ s ∈_set w" mMember)
				(pm #"s ∈_class pair u v ↔ ∀ t (t ∈_set s ↔ t = u) ∨ ∀ t (t ∈_set s ↔ (t = u ∨ t = v))" (!! pair_mem t))
				(q1 #"t =s u → (t ∈_set c ↔ u ∈_set c)" elem_eq)
				(q2 #"t =s v → (t ∈_set c ↔ v ∈_set c)" elem_eq)
				(n1 #"t = u ↔ t =s u" mSetEq)
				(n2 #"t = v ↔ t =s v" mSetEq)
				(b1 #"u ∈_set c ∧ v ∈_set c → ((t ∈_set s ↔ t = u) → (t ∈_set s → t ∈_set c))" (by taut q1 n1))
				(b2 #"u ∈_set c ∧ v ∈_set c → ((t ∈_set s ↔ (t = u ∨ t = v)) → (t ∈_set s → t ∈_set c))" (by taut q1 q2 n1 n2))
				(a1 #"u ∈_set c ∧ v ∈_set c → (∀ t (t ∈_set s ↔ t = u) → part_of s c)" (!! alimd t b1))
				(a2 #"u ∈_set c ∧ v ∈_set c → (∀ t (t ∈_set s ↔ (t = u ∨ t = v)) → part_of s c)" (!! alimd t b2))
				(k #"has_parts c d ∧ (u ∈_set c ∧ v ∈_set c) ∧ w = pair u v → (s ∈_set w → s ∈_set d)" (by taut s1 e m pm a1 a2))
				(!! iald s k)))
		(theorem F pub relation_on_is_set ((C R class)) #"is_set C → relation_on C R → is_set R"
			(proof
				(i #"(((is_set C ∧ relation_on C R) ∧ c = C) ∧ has_parts c d) ∧ has_parts d e → (w ∈ R → ∃ u ∃ v (w = pair u v ∧ u ∈ C ∧ v ∈ C))"
					(by inst (relation_on C R) w))
				(c1 #"(((is_set C ∧ relation_on C R) ∧ c = C) ∧ has_parts c d) ∧ has_parts d e → (u ∈ c ↔ u ∈ C)" (by congr))
				(c2 #"(((is_set C ∧ relation_on C R) ∧ c = C) ∧ has_parts c d) ∧ has_parts d e → (v ∈ c ↔ v ∈ C)" (by congr))
				(m1 #"u ∈ c ↔ u ∈_set c" (bitr set_mem mMember))
				(m2 #"v ∈ c ↔ v ∈_set c" (bitr set_mem mMember))
				(pp #"has_parts c d ∧ (u ∈_set c ∧ v ∈_set c) ∧ w = pair u v → part_of w d" pair_part)
				(p2 #"(((is_set C ∧ relation_on C R) ∧ c = C) ∧ has_parts c d) ∧ has_parts d e → (part_of w d → w ∈_set e)" (by inst (has_parts d e) w))
				(f #"(((is_set C ∧ relation_on C R) ∧ c = C) ∧ has_parts c d) ∧ has_parts d e → (w = pair u v ∧ u ∈ C ∧ v ∈ C → w ∈_set e)"
					(by taut c1 c2 m1 m2 pp p2))
				(g #"(((is_set C ∧ relation_on C R) ∧ c = C) ∧ has_parts c d) ∧ has_parts d e → (∃ u ∃ v (w = pair u v ∧ u ∈ C ∧ v ∈ C) → w ∈_set e)"
					(!! opsElim u (!! opsElim v f)))
				(m3 #"w ∈ e ↔ w ∈_set e" (bitr set_mem mMember))
				(k #"(((is_set C ∧ relation_on C R) ∧ c = C) ∧ has_parts c d) ∧ has_parts d e → (w ∈ R → w ∈ e)" (by taut i g m3))
				(s #"(((is_set C ∧ relation_on C R) ∧ c = C) ∧ has_parts c d) ∧ has_parts d e → R ⊆ e" (!! iald w k))
				(r #"(((is_set C ∧ relation_on C R) ∧ c = C) ∧ has_parts c d) ∧ has_parts d e → is_set R" (Lsyl (ax_mp set_is_set sub_is_set) s))
				(exp (!! opsUse c anl (!! opsUse d (La1i (!! ax_pow d y z)) (!! opsUse e (La1i (!! ax_pow e y z)) r))))))))
