(define-library (model yair raw finite)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw backing) F) model/yair/raw/backing:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/finite"))
		(import-unit F model/yair/raw/backing:F)
		# The indices of the actions of a thread
		(def F local yg_indices ((N class) (dummy i set)) class #"{i | word_below N i}")
		(theorem F yg_indices_at ((N class) (i set)) #"i ∈ yg_indices N ↔ word_below N i"
			(proof (c #"j = i → (word_below N j ↔ word_below N i)" (by subst)) (!! in_abs j c)))
		(theorem F yg_indices_zero () #"finite (yg_indices mz)"
			(proof
				(a #"i ∈ yg_indices mz ↔ word_below mz i" yg_indices_at)
				(n #"word_below mz i → pNat i" (word_belowNat Lid))
				(l #"pNat i → ¬ paLT i mz" ordZeroLeast)
				(h #"i ∈ yg_indices mz → i ∈ empty_class" (by taut a n l (word_below mz i)))
				(s #"yg_indices mz ⊆ empty_class" (!! ax_gen i h))
				(ax_mp s (ax_mp finite_empty finite_sub))))
		(theorem F yg_indices_succ ((n set)) #"pNat n → finite (yg_indices n) → finite (yg_indices (ms n))"
			(proof
				(a #"i ∈ yg_indices (ms n) ↔ word_below (ms n) i" yg_indices_at)
				(b #"i ∈ yg_indices n ↔ word_below n i" yg_indices_at)
				(c #"i ∈ adjoin_class (yg_indices n) n ↔ i ∈ yg_indices n ∨ i = n" in_adjoin)
				(m #"word_below (ms n) i → pNat i" (word_belowNat Lid))
				(l #"pNat i ∧ pNat n → paLT i (ms n) → i = n ∨ paLT i n" (by lia :cert ((0 1))))
				(h #"pNat n → i ∈ yg_indices (ms n) → i ∈ adjoin_class (yg_indices n) n" (by taut a b c m l (word_below (ms n) i) (word_below n i)))
				(s #"pNat n → yg_indices (ms n) ⊆ adjoin_class (yg_indices n) n" (!! iald i h))
				(f #"finite (yg_indices n) → finite (adjoin_class (yg_indices n) n)" finite_adjoin)
				(r #"finite (adjoin_class (yg_indices n) n) → yg_indices (ms n) ⊆ adjoin_class (yg_indices n) n → finite (yg_indices (ms n))" finite_sub)
				(by taut s f r)))
		(theorem F yg_indices_congr ((N M class)) #"N = M → (finite (yg_indices N) ↔ finite (yg_indices M))" (proof (by congr)))
		(theorem F yg_finite_indices ((N class)) #"pNat N → finite (yg_indices N)"
			'(!! interpInd x y yg_indices_congr yg_indices_congr yg_indices_congr yg_indices_congr yg_indices_zero yg_indices_succ))
		# At most one image for each member of D
		(def F local yg_partial ((D R class) (dummy x y z set)) wff #"∀ x ∀ y ∀ z (x ∈ D ∧ related R x y ∧ related R x z → y = z)")
		(def F local yg_image ((D R class) (dummy x y set)) class #"{y | ∃ x (x ∈ D ∧ related R x y)}")
		(theorem F yg_partial_of ((bound x y z set) (G wff) (D R class) (h #"G → x ∈ D ∧ related R x y ∧ related R x z → y = z"))
			#"G → yg_partial D R" '(!! iald x (!! iald y (!! iald z h))))
		(theorem F yg_partial_at ((D R class) (x y z set)) #"yg_partial D R → x ∈ D ∧ related R x y ∧ related R x z → y = z"
			(proof (by inst (yg_partial D R) x y z)))
		(theorem F yg_image_at ((D R class) (y set) (bound x set)) #"y ∈ yg_image D R ↔ ∃ x (x ∈ D ∧ related R x y)"
			(proof (c #"v = y → (∃ x (x ∈ D ∧ related R x v) ↔ ∃ x (x ∈ D ∧ related R x y))" (by congr)) (!! in_abs v c)))
		(theorem F yg_image_of ((D R class) (x y set)) #"x ∈ D ∧ related R x y → y ∈ yg_image D R"
			(proof
				(h #"x ∈ D ∧ related R x y → x ∈ D ∧ related R x y" Lid)
				(a #"x ∈ D ∧ related R x y → ∃ z (z ∈ D ∧ related R z y)" (by exi h x))
				(Lsyl (bi2i (!! yg_image_at z)) a)))
		(theorem F yg_image_sub ((bound x y set) (G wff) (D R C class) (h #"G → x ∈ D ∧ related R x y → y ∈ C"))
			#"G → yg_image D R ⊆ C"
			(proof
				(a #"y ∈ yg_image D R ↔ ∃ x (x ∈ D ∧ related R x y)" (!! yg_image_at x))
				(e #"G → ∃ x (x ∈ D ∧ related R x y) → y ∈ C" (!! opsElim x h))
				(k #"G → y ∈ yg_image D R → y ∈ C" (by taut a e))
				(!! iald y k)))
		(theorem F yg_image_empty ((R class)) #"finite (yg_image empty_class R)"
			(proof
				(n #"¬ x ∈ empty_class" in_empty)
				(h #"T. → x ∈ empty_class ∧ related R x y → y ∈ empty_class" (by taut n))
				(ax_mp (ax_mp tru (!! yg_image_sub x y h)) (ax_mp finite_empty finite_sub))))
		(theorem F yg_partial_drop ((D R class) (a set)) #"yg_partial (adjoin_class D a) R → yg_partial D R"
			(proof
				(m #"x ∈ adjoin_class D a ↔ x ∈ D ∨ x = a" in_adjoin)
				(p #"yg_partial (adjoin_class D a) R → x ∈ adjoin_class D a ∧ related R x y ∧ related R x z → y = z" yg_partial_at)
				(h #"yg_partial (adjoin_class D a) R → x ∈ D ∧ related R x y ∧ related R x z → y = z" (by taut m p))
				(!! yg_partial_of x y z h)))
		# With no image at a, a itself bounds the new images just as well
		(theorem F yg_bound ((D R class) (a set) (bound b y set)) #"yg_partial (adjoin_class D a) R → ∃ b ∀ y (related R a y → y = b)"
			(proof
				(m #"a ∈ adjoin_class D a ↔ a ∈ D ∨ a = a" in_adjoin)
				(e #"a = a" mEqId)
				(p #"yg_partial (adjoin_class D a) R → a ∈ adjoin_class D a ∧ related R a y ∧ related R a z → y = z" yg_partial_at)
				(h #"yg_partial (adjoin_class D a) R ∧ related R a z → related R a y → y = z" (by taut m e p))
				(k #"yg_partial (adjoin_class D a) R ∧ related R a z → ∀ y (related R a y → y = z)" (!! iald y h))
				(w #"yg_partial (adjoin_class D a) R ∧ related R a z → ∃ b ∀ y (related R a y → y = b)" (by exi k z))
				(s #"yg_partial (adjoin_class D a) R → ∃ z related R a z → ∃ b ∀ y (related R a y → y = b)" (!! opsElim z (exp w)))
				(l #"related R a y → related R a y" Lid)
				(t #"related R a y → ∃ z related R a z" (by exi l y))
				(n #"¬ ∃ z related R a z → related R a y → y = a" (by taut t))
				(u #"¬ ∃ z related R a z → ∀ y (related R a y → y = a)" (!! iald y n))
				(v #"¬ ∃ z related R a z → ∃ b ∀ y (related R a y → y = b)" (by exi u a))
				(by taut s v)))
		(theorem F yg_image_bound ((D R class) (a b set) (bound z set))
			#"∀ z (related R a z → z = b) → yg_image (adjoin_class D a) R ⊆ adjoin_class (yg_image D R) b"
			(proof
				(i #"x ∈ adjoin_class D a ↔ x ∈ D ∨ x = a" in_adjoin)
				(j #"y ∈ adjoin_class (yg_image D R) b ↔ y ∈ yg_image D R ∨ y = b" in_adjoin)
				(c #"x = a → (related R x y ↔ related R a y)" (by congr))
				(o #"x ∈ D ∧ related R x y → y ∈ yg_image D R" yg_image_of)
				(u #"∀ z (related R a z → z = b) → ∀ z (related R a z → z = b)" Lid)
				(r #"∀ z (related R a z → z = b) → related R a y → y = b" (by inst u y))
				(h #"∀ z (related R a z → z = b) → x ∈ adjoin_class D a ∧ related R x y → y ∈ adjoin_class (yg_image D R) b" (by taut i j c o r))
				(!! yg_image_sub x y h)))
		(theorem F yg_image_adjoin ((D R class) (a set))
			#"(yg_partial D R → finite (yg_image D R)) → yg_partial (adjoin_class D a) R → finite (yg_image (adjoin_class D a) R)"
			(proof
				(s #"∀ z (related R a z → z = b) → yg_image (adjoin_class D a) R ⊆ adjoin_class (yg_image D R) b" (!! yg_image_bound z))
				(f #"finite (yg_image D R) → finite (adjoin_class (yg_image D R) b)" finite_adjoin)
				(r #"finite (adjoin_class (yg_image D R) b) → yg_image (adjoin_class D a) R ⊆ adjoin_class (yg_image D R) b → finite (yg_image (adjoin_class D a) R)" finite_sub)
				(h #"∀ z (related R a z → z = b) → finite (yg_image D R) → finite (yg_image (adjoin_class D a) R)" (by taut s f r))
				(e #"∃ b ∀ z (related R a z → z = b) → finite (yg_image D R) → finite (yg_image (adjoin_class D a) R)" (!! eex b h))
				(w #"yg_partial (adjoin_class D a) R → ∃ b ∀ z (related R a z → z = b)" (!! yg_bound b z))
				(p #"yg_partial (adjoin_class D a) R → yg_partial D R" yg_partial_drop)
				(by taut e w p)))
		(theorem F yg_image_congr ((D E R class))
			#"D = E → ((yg_partial D R → finite (yg_image D R)) ↔ (yg_partial E R → finite (yg_image E R)))" (proof (by congr)))
		(theorem F yg_finite_image ((D R class)) #"finite D → yg_partial D R → finite (yg_image D R)"
			(proof
				(b #"T. → yg_partial empty_class R → finite (yg_image empty_class R)" (La1i (La1i yg_image_empty)))
				(r #"(yg_partial y R → finite (yg_image y R)) → yg_partial (adjoin_class y a) R → finite (yg_image (adjoin_class y a) R)" yg_image_adjoin)
				(s #"T. ∧ (¬ a ∈ y ∧ (yg_partial y R → finite (yg_image y R))) → yg_partial (adjoin_class y a) R → finite (yg_image (adjoin_class y a) R)" (by taut r))
				(ax_mp tru (!! finite_ind x y a z yg_image_congr yg_image_congr yg_image_congr yg_image_congr yg_image_congr b s))))
		# The graph of a function is a relation on its domain together with its image
		(theorem F yg_function_partial ((D F class)) #"function_on D F → yg_partial D F"
			(proof
				(v #"function_on D F → x ∈ D → value_defined F x" function_on_at)
				(a #"value_defined F x → (related F x y ↔ value F x = y)" value_at)
				(b #"value_defined F x → (related F x z ↔ value F x = z)" value_at)
				(e #"value F x = y → value F x = z → y = z" Teqtr3)
				(h #"function_on D F → x ∈ D ∧ related F x y ∧ related F x z → y = z" (by taut v a b e))
				(!! yg_partial_of x y z h)))
		(theorem F yg_relation_on ((D F class)) #"domain_in D F → relation_on (union_class D (yg_image D F)) F"
			(proof
				(d #"domain_in D F → p ∈ F → ∃ x ∃ y (p = pair x y ∧ x ∈ D)" (by inst (domain_in D F) p))
				(c #"p = pair x y → (p ∈ F ↔ pair x y ∈ F)" (by congr))
				(i #"x ∈ D ∧ pair x y ∈ F → y ∈ yg_image D F" yg_image_of)
				(a #"x ∈ union_class D (yg_image D F) ↔ x ∈ D ∨ x ∈ yg_image D F" in_union)
				(b #"y ∈ union_class D (yg_image D F) ↔ y ∈ D ∨ y ∈ yg_image D F" in_union)
				(h #"p ∈ F ∧ (p = pair x y ∧ x ∈ D) → p = pair x y ∧ x ∈ union_class D (yg_image D F) ∧ y ∈ union_class D (yg_image D F)" (by taut c i a b))
				(k #"p ∈ F ∧ (p = pair x y ∧ x ∈ D) → ∃ u ∃ v (p = pair u v ∧ u ∈ union_class D (yg_image D F) ∧ v ∈ union_class D (yg_image D F))" (by exi h x y))
				(r #"p ∈ F → ∃ x ∃ y (p = pair x y ∧ x ∈ D) → ∃ u ∃ v (p = pair u v ∧ u ∈ union_class D (yg_image D F) ∧ v ∈ union_class D (yg_image D F))" (!! opsElim x (!! opsElim y (exp k))))
				(l #"domain_in D F → p ∈ F → ∃ u ∃ v (p = pair u v ∧ u ∈ union_class D (yg_image D F) ∧ v ∈ union_class D (yg_image D F))" (by taut d r))
				(!! iald p l)))
		(theorem F yg_function_set ((D F class)) #"finite D → function_on D F ∧ domain_in D F → is_set F"
			(proof
				(p #"function_on D F → yg_partial D F" yg_function_partial)
				(i #"finite D → yg_partial D F → finite (yg_image D F)" yg_finite_image)
				(s #"finite D ∧ finite (yg_image D F) → is_set (union_class D (yg_image D F))" (Lsyl finite_is_set finite_union))
				(r #"domain_in D F → relation_on (union_class D (yg_image D F)) F" yg_relation_on)
				(f #"is_set (union_class D (yg_image D F)) → relation_on (union_class D (yg_image D F)) F → is_set F" relation_on_is_set)
				(by taut p i s r f)))
	))
