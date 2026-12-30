(define-library (model memory exec operator)
	(import (owl toplevel)
		(core file)
		(only (logic nat peano logic cong) congr-lemmas)
		(core mm1)
		(prefix (only (logic relation finite) F) logic/relation/finite:))
	(export F)
	(begin
		(define F (unit "model/memory/exec/operator"))
		(import-unit F logic/relation/finite:F)
		(def F value ((F A class) (dummy c z set)) class #"{z | ∃ c (pair A c ∈ F ∧ z ∈_set c)}")
		(def F value_defined ((F A class) (dummy c set)) wff #"∃! c pair A c ∈ F")
		(def F function_on ((C F class) (dummy x set)) wff #"∀ x (x ∈ C → value_defined F x)")
		(def F domain_in ((C F class) (dummy p x y set)) wff #"∀ p (p ∈ F → ∃ x ∃ y (p = pair x y ∧ x ∈ C))")
		(def F identity_on ((C class) (dummy x y set)) class #"relation x y (x ∈ C ∧ x = y)")
		(def F cross_class ((A B class) (dummy x y set)) class #"relation x y (x ∈ A ∧ y ∈ B)")
		(def F minus_class ((A B class) (dummy x set)) class #"{x | x ∈ A ∧ ¬ x ∈ B}")
		(def F optional ((R class) (dummy x y set)) class #"relation x y (x = y ∨ related R x y)")
		(def F star ((R class) (dummy x y set)) class #"relation x y (reaches R x y)")
		(def F immediate ((R class) (dummy x y z set)) class #"relation x y (related R x y ∧ ¬ ∃ z (related R x z ∧ related R z y))")
		(define F
			(congr-lemmas F
				'((value 2 #false) (value_defined 2 #true) (function_on 2 #true) (domain_in 2 #true) (identity_on 1 #false) (cross_class 2 #false)
					(minus_class 2 #false) (optional 1 #false) (star 1 #false) (immediate 1 #false))))
		# The value where `w` is the 1 set that `F` gives
		(theorem F value_the ((F A class) (w set) (bound c set)) #"∀ c (pair A c ∈ F ↔ c =s w) → value F A = w"
			'(mEqTrd (!! mAbsCond z (!! exeqd e (aneq1d (!! get c (bi1d (bieqd (Lsyl mem_congr (sylc pair_eq (La1i mEqId) (bi2i mSetEq))) (bitrd eqeq1 (La1i (bicom mSetEq)))))))))
				(La1i (ax_mp set_is_set (!! the_set e z)))))
		(theorem F pub value_at ((F A class) (c set)) #"value_defined F A → (pair A c ∈ F ↔ value F A = c)"
			(proof
				(d #"value_defined F A ↔ ∃ w ∀ x (pair A x ∈ F ↔ x =s w)" Lbiid)
				(t #"∀ x (pair A x ∈ F ↔ x =s w) → value F A = w" (!! value_the x))
				(h #"∀ x (pair A x ∈ F ↔ x =s w) → ∀ x (pair A x ∈ F ↔ x =s w)" Lid)
				(i #"∀ x (pair A x ∈ F ↔ x =s w) → (pair A c ∈ F ↔ c =s w)" (by inst h c))
				(e #"c = w ↔ c =s w" mSetEq)
				(q #"value F A = w → (value F A = c ↔ w = c)" (by congr))
				(s1 #"w = c → c = w" Teqcom)
				(s2 #"c = w → w = c" Teqcom)
				(k #"∀ x (pair A x ∈ F ↔ x =s w) → (pair A c ∈ F ↔ value F A = c)" (by taut t i e q s1 s2))
				(kk #"∃ w ∀ x (pair A x ∈ F ↔ x =s w) → (pair A c ∈ F ↔ value F A = c)" (!! eex w k))
				(by taut d kk)))
		(theorem F pub value_is_set ((F A class)) #"value_defined F A → is_set (value F A)"
			(proof
				(d #"value_defined F A ↔ ∃ w ∀ x (pair A x ∈ F ↔ x =s w)" Lbiid)
				(t #"∀ x (pair A x ∈ F ↔ x =s w) → value F A = w" (!! value_the x))
				(s #"value F A = w → w = value F A" Teqcom)
				(u #"∀ x (pair A x ∈ F ↔ x =s w) → w = value F A" (by taut t s))
				(v #"∀ x (pair A x ∈ F ↔ x =s w) → is_set (value F A)" (by exi u w))
				(kk #"∃ w ∀ x (pair A x ∈ F ↔ x =s w) → is_set (value F A)" (!! eex w v))
				(by taut d kk)))
		(theorem F pub value_result ((F A class)) #"value_defined F A → pair A (value F A) ∈ F"
			(proof
				(a #"value_defined F A → (pair A c ∈ F ↔ value F A = c)" value_at)
				(e #"c = value F A → (pair A c ∈ F ↔ pair A (value F A) ∈ F)" (by congr))
				(s #"c = value F A → value F A = c" Teqcom)
				(k #"c = value F A → (value_defined F A → pair A (value F A) ∈ F)" (by taut a e s))
				(n #"is_set (value F A) → (value_defined F A → pair A (value F A) ∈ F)" (!! eex c k))
				(i #"value_defined F A → is_set (value F A)" value_is_set)
				(by taut n i)))
		(theorem F pub function_on_at ((C F class) (a set)) #"function_on C F → a ∈ C → value_defined F a"
			(proof (h #"function_on C F → function_on C F" Lid) (by inst h a)))
		(theorem F pub domain_in_at ((C F class) (a b set)) #"domain_in C F → related F a b → a ∈ C"
			(proof
				(i #"(domain_in C F ∧ related F a b) ∧ q = pair a b → (q ∈ F → ∃ x ∃ y (q = pair x y ∧ x ∈ C))" (by inst (domain_in C F) q))
				(e #"(domain_in C F ∧ related F a b) ∧ q = pair a b → (q ∈ F ↔ pair a b ∈ F)" (by congr))
				(r #"related F a b ↔ pair a b ∈ F" Lbiid)
				(t1 #"q = pair a b → q = pair x y → pair a b = pair x y" Teqtr3)
				(inj #"pair a b = pair x y → a = x ∧ b = y" pair_inj_set)
				(ca #"a = x → (a ∈ C ↔ x ∈ C)" (by congr))
				(f #"(domain_in C F ∧ related F a b) ∧ q = pair a b → (q = pair x y ∧ x ∈ C → a ∈ C)" (by taut t1 inj ca))
				(g #"(domain_in C F ∧ related F a b) ∧ q = pair a b → (∃ x ∃ y (q = pair x y ∧ x ∈ C) → a ∈ C)" (!! opsElim x (!! opsElim y f)))
				(k #"(domain_in C F ∧ related F a b) ∧ q = pair a b → a ∈ C" (by taut i e r g))
				(exp (!! opsUse q (La1i (pair_is_set set_is_set set_is_set)) k))))
		(theorem F pub related_identity_on ((C class) (a b set)) #"related (identity_on C) a b ↔ a ∈ C ∧ a = b"
			(proof (c #"x = a ∧ y = b → (x ∈ C ∧ x = y ↔ a ∈ C ∧ a = b)" (by subst)) (!! related_relation x y c)))
		(theorem F pub related_identity_compose ((C R class) (a b set)) #"related (compose (identity_on C) R) a b ↔ a ∈ C ∧ related R a b"
			(proof
				(c #"related (compose (identity_on C) R) a b ↔ ∃ z (related (identity_on C) a z ∧ related R z b)" (!! related_compose z))
				(i #"related (identity_on C) a z ↔ a ∈ C ∧ a = z" related_identity_on)
				(e #"a = z → (related R a b ↔ related R z b)" (by congr))
				(f #"related (identity_on C) a z ∧ related R z b → a ∈ C ∧ related R a b" (by taut i e))
				(g #"∃ z (related (identity_on C) a z ∧ related R z b) → a ∈ C ∧ related R a b" (!! eex z f))
				(ia #"related (identity_on C) a a ↔ a ∈ C ∧ a = a" related_identity_on)
				(r #"a = a" mEqId)
				(h #"a ∈ C ∧ related R a b → related (identity_on C) a a ∧ related R a b" (by taut ia r))
				(k #"a ∈ C ∧ related R a b → ∃ z (related (identity_on C) a z ∧ related R z b)" (by exi h a))
				(by taut c g k)))
		(theorem F pub related_compose_identity ((C R class) (a b set)) #"related (compose R (identity_on C)) a b ↔ related R a b ∧ b ∈ C"
			(proof
				(c #"related (compose R (identity_on C)) a b ↔ ∃ z (related R a z ∧ related (identity_on C) z b)" (!! related_compose z))
				(i #"related (identity_on C) z b ↔ z ∈ C ∧ z = b" related_identity_on)
				(e1 #"z = b → (related R a z ↔ related R a b)" (by congr))
				(e2 #"z = b → (z ∈ C ↔ b ∈ C)" (by congr))
				(f #"related R a z ∧ related (identity_on C) z b → related R a b ∧ b ∈ C" (by taut i e1 e2))
				(g #"∃ z (related R a z ∧ related (identity_on C) z b) → related R a b ∧ b ∈ C" (!! eex z f))
				(ib #"related (identity_on C) b b ↔ b ∈ C ∧ b = b" related_identity_on)
				(r #"b = b" mEqId)
				(h #"related R a b ∧ b ∈ C → related R a b ∧ related (identity_on C) b b" (by taut ib r))
				(k #"related R a b ∧ b ∈ C → ∃ z (related R a z ∧ related (identity_on C) z b)" (by exi h b))
				(by taut c g k)))
		(theorem F pub related_cross ((A B class) (a b set)) #"related (cross_class A B) a b ↔ a ∈ A ∧ b ∈ B"
			(proof (c #"x = a ∧ y = b → (x ∈ A ∧ y ∈ B ↔ a ∈ A ∧ b ∈ B)" (by subst)) (!! related_relation x y c)))
		(theorem F pub in_minus ((A B class) (a set)) #"a ∈ minus_class A B ↔ a ∈ A ∧ ¬ a ∈ B"
			(proof (c #"x = a → (x ∈ A ∧ ¬ x ∈ B ↔ a ∈ A ∧ ¬ a ∈ B)" (by congr)) (!! in_abs x c)))
		(theorem F pub related_minus ((R S class) (a b set)) #"related (minus_class R S) a b ↔ related R a b ∧ ¬ related S a b"
			(proof
				(u #"q ∈ minus_class R S ↔ q ∈ R ∧ ¬ q ∈ S" in_minus)
				(e1 #"q = pair a b → (q ∈ minus_class R S ↔ pair a b ∈ minus_class R S)" (by congr))
				(e2 #"q = pair a b → (q ∈ R ↔ pair a b ∈ R)" (by congr))
				(e3 #"q = pair a b → (q ∈ S ↔ pair a b ∈ S)" (by congr))
				(k #"q = pair a b → (pair a b ∈ minus_class R S ↔ pair a b ∈ R ∧ ¬ pair a b ∈ S)" (by taut u e1 e2 e3))
				(!! pair_name q k)))
		(theorem F pub related_optional ((R class) (a b set)) #"related (optional R) a b ↔ a = b ∨ related R a b"
			(proof (c #"x = a ∧ y = b → (x = y ∨ related R x y ↔ a = b ∨ related R a b)" (by subst)) (!! related_relation x y c)))
		(theorem F pub related_star ((R class) (a b set)) #"related (star R) a b ↔ reaches R a b"
			(proof (c #"x = a ∧ y = b → (reaches R x y ↔ reaches R a b)" (by subst)) (!! related_relation x y c)))
		(theorem F pub related_immediate ((R class) (a b set) (bound z set))
			#"related (immediate R) a b ↔ related R a b ∧ ¬ ∃ z (related R a z ∧ related R z b)"
			(proof
				(c #"x = a ∧ y = b → (related R x y ∧ ¬ ∃ z (related R x z ∧ related R z y) ↔ related R a b ∧ ¬ ∃ z (related R a z ∧ related R z b))"
					(by subst))
				(!! related_relation x y c)))
		(theorem F pub immediate_sub ((R class)) #"immediate R ⊆ R"
			(proof
				(h #"T. ∧ (related R x y ∧ ¬ ∃ z (related R x z ∧ related R z y)) → related R x y" (by taut))
				(ax_mp tru (!! relation_sub x y h))))
		(theorem F pub minus_sub ((A B class)) #"minus_class A B ⊆ A"
			(proof
				(m #"x ∈ minus_class A B ↔ x ∈ A ∧ ¬ x ∈ B" in_minus)
				(k #"x ∈ minus_class A B → x ∈ A" (by taut m))
				(!! ax_gen x k)))
		(theorem F pub relation_on_identity ((C class)) #"relation_on C (identity_on C)"
			(proof
				(e #"x = y → (x ∈ C ↔ y ∈ C)" (by congr))
				(h #"T. ∧ (x ∈ C ∧ x = y) → x ∈ C ∧ y ∈ C" (by taut e))
				(ax_mp tru (!! relation_on_relation x y h))))
		(theorem F pub relation_on_compose ((C R S class)) #"relation_on C R ∧ relation_on C S → relation_on C (compose R S)"
			(proof
				(r1 #"relation_on C R → related R x z → x ∈ C ∧ z ∈ C" relation_on_at)
				(r2 #"relation_on C S → related S z y → z ∈ C ∧ y ∈ C" relation_on_at)
				(f #"relation_on C R ∧ relation_on C S → (related R x z ∧ related S z y → x ∈ C ∧ y ∈ C)" (by taut r1 r2))
				(g #"relation_on C R ∧ relation_on C S → (∃ z (related R x z ∧ related S z y) → x ∈ C ∧ y ∈ C)" (!! opsElim z f))
				(h #"(relation_on C R ∧ relation_on C S) ∧ ∃ z (related R x z ∧ related S z y) → x ∈ C ∧ y ∈ C" (by taut g))
				(!! relation_on_relation x y h)))))
