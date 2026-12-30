(define-library (logic relation within)
	(import (owl toplevel)
		(core file)
		(prefix (only (logic relation closure) F) logic/relation/closure:))
	(export F)
	(begin
		(define F (unit "logic/relation/within"))
		(import-unit F logic/relation/closure:F)
		(theorem F pub within_weak ((G wff) (R T class) (a b set) (r #"G → related R a b → related T a b"))
			#"G → related R a b → a = b ∨ related T a b" (proof (by taut r)))
		(theorem F pub within_union ((G Q wff) (R S class) (a b set) (r #"G → related R a b → Q") (s #"G → related S a b → Q"))
			#"G → related (union_class R S) a b → Q"
			(proof
				(u #"related (union_class R S) a b ↔ related R a b ∨ related S a b" related_union)
				(by taut r s u)))
		(theorem F pub within_inter ((G Q wff) (R S class) (a b set) (r #"G → related R a b → Q")) #"G → related (inter_class R S) a b → Q"
			(proof
				(u #"related (inter_class R S) a b ↔ related R a b ∧ related S a b" related_inter)
				(by taut r u)))
		(theorem F pub within_chain ((G Q wff) (R S class) (a b set) (bound z set) (r #"G → related R a z → related S z b → Q"))
			#"G → related (compose R S) a b → Q"
			(proof
				(k #"G → (related R a z ∧ related S z b → Q)" (by taut r))
				(e #"G → (∃ z (related R a z ∧ related S z b) → Q)" (!! opsElim z k))
				(u #"related (compose R S) a b ↔ ∃ z (related R a z ∧ related S z b)" (!! related_compose z))
				(by taut e u)))
		(theorem F within_join ((T class) (a b c set)) #"transitive T → a = b ∨ related T a b → b = c ∨ related T b c → (a = c ∨ related T a c) ∧ (related T a b ∨ related T b c → related T a c)"
			(proof
				(t #"transitive T → related T a b ∧ related T b c → related T a c" transitive_at)
				(l #"a = b → (related T a c ↔ related T b c)" (by congr))
				(r #"b = c → (related T a b ↔ related T a c)" (by congr))
				(e #"a = b → (a = c ↔ b = c)" (by congr))
				(by taut t l r e)))
		(theorem F pub within_both ((G wff) (R S T class) (a b set) (bound z set) (t #"G → transitive T")
				(r #"G → related R a z → a = z ∨ related T a z") (s #"G → related S z b → z = b ∨ related T z b"))
			#"G → related (compose R S) a b → a = b ∨ related T a b"
			(proof
				(j #"transitive T → a = z ∨ related T a z → z = b ∨ related T z b → (a = b ∨ related T a b) ∧ (related T a z ∨ related T z b → related T a b)" within_join)
				(k #"G → related R a z → related S z b → a = b ∨ related T a b" (by taut t r s j))
				(!! within_chain z k)))
		(theorem F pub within_left ((G wff) (R S T class) (a b set) (bound z set) (t #"G → transitive T")
				(r #"G → related R a z → related T a z") (s #"G → related S z b → z = b ∨ related T z b"))
			#"G → related (compose R S) a b → related T a b"
			(proof
				(j #"transitive T → a = z ∨ related T a z → z = b ∨ related T z b → (a = b ∨ related T a b) ∧ (related T a z ∨ related T z b → related T a b)" within_join)
				(k #"G → related R a z → related S z b → related T a b" (by taut t r s j))
				(!! within_chain z k)))
		(theorem F pub within_right ((G wff) (R S T class) (a b set) (bound z set) (t #"G → transitive T")
				(r #"G → related R a z → a = z ∨ related T a z") (s #"G → related S z b → related T z b"))
			#"G → related (compose R S) a b → related T a b"
			(proof
				(j #"transitive T → a = z ∨ related T a z → z = b ∨ related T z b → (a = b ∨ related T a b) ∧ (related T a z ∨ related T z b → related T a b)" within_join)
				(k #"G → related R a z → related S z b → related T a b" (by taut t r s j))
				(!! within_chain z k)))
		(theorem F pub within_closure ((G wff) (R T class) (a b set) (bound x y set) (t #"G → transitive T")
				(r #"G → related R x y → related T x y"))
			#"G → related (closure R) a b → related T a b"
			(proof
				(g #"G → ∀ x ∀ y (related R x y → related T x y)" (!! iald x (!! iald y r)))
				(c #"∀ x ∀ y (related R x y → related T x y) → transitive T → related (closure R) a b → related T a b" (!! closure_least_at x y))
				(by taut g t c)))
		(theorem F pub reaches_closure ((R class) (a b set)) #"reaches R a b → a = b ∨ related (closure R) a b"
			(proof
				(m #"z ∈ {y | a = y ∨ related (closure R) a y} ↔ a = z ∨ related (closure R) a z" (!! in_abs y (by subst)))
				(n #"w ∈ {y | a = y ∨ related (closure R) a y} ↔ a = w ∨ related (closure R) a w" (!! in_abs y (by subst)))
				(ma #"a ∈ {y | a = y ∨ related (closure R) a y} ↔ a = a ∨ related (closure R) a a" (!! in_abs y (by subst)))
				(mb #"b ∈ {y | a = y ∨ related (closure R) a y} ↔ a = b ∨ related (closure R) a b" (!! in_abs y (by subst)))
				(i #"a = a" mEqId)
				(s #"related (closure R) a z ∧ related R z w → related (closure R) a w" related_closure_step)
				(ba #"related R z w → related (closure R) z w" related_closure_base)
				(c #"a = z → (related (closure R) a w ↔ related (closure R) z w)" (by congr))
				(k #"z ∈ {y | a = y ∨ related (closure R) a y} ∧ related R z w → w ∈ {y | a = y ∨ related (closure R) a y}" (by taut m n s ba c))
				(g #"∀ z ∀ w (z ∈ {y | a = y ∨ related (closure R) a y} ∧ related R z w → w ∈ {y | a = y ∨ related (closure R) a y})"
					(!! ax_gen z (!! ax_gen w k)))
				(r #"a ∈ {y | a = y ∨ related (closure R) a y} → ∀ z ∀ w (z ∈ {y | a = y ∨ related (closure R) a y} ∧ related R z w → w ∈ {y | a = y ∨ related (closure R) a y}) → reaches R a b → b ∈ {y | a = y ∨ related (closure R) a y}" (!! reaches_induction z w))
				(by taut ma mb i g r)))))
