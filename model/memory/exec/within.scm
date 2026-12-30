(define-library (model memory exec within)
	(import (owl toplevel)
		(core file)
		(prefix (only (logic relation within) F) logic/relation/within:)
		(prefix (only (model memory exec derived) F) model/memory/exec/derived:))
	(export F)
	(begin
		(define F (unit "model/memory/exec/within"))
		(import-unit F logic/relation/within:F)
		(import-unit F model/memory/exec/derived:F)
		(theorem F pub within_identity ((G wff) (C T class) (a b set)) #"G → related (identity_on C) a b → a = b ∨ related T a b"
			(proof (i #"related (identity_on C) a b ↔ a ∈ C ∧ a = b" related_identity_on) (by taut i)))
		(theorem F pub within_optional ((G wff) (R T class) (a b set) (r #"G → related R a b → related T a b"))
			#"G → related (optional R) a b → a = b ∨ related T a b"
			(proof (i #"related (optional R) a b ↔ a = b ∨ related R a b" related_optional) (by taut i r)))
		(theorem F pub within_star ((G wff) (R T class) (a b set) (bound x y set) (t #"G → transitive T")
				(r #"G → related R x y → x = y ∨ related T x y"))
			#"G → related (star R) a b → a = b ∨ related T a b"
			(proof
				(m #"x ∈ {z | a = z ∨ related T a z} ↔ a = x ∨ related T a x" (!! in_abs z (by subst)))
				(n #"y ∈ {z | a = z ∨ related T a z} ↔ a = y ∨ related T a y" (!! in_abs z (by subst)))
				(ma #"a ∈ {z | a = z ∨ related T a z} ↔ a = a ∨ related T a a" (!! in_abs z (by subst)))
				(mb #"b ∈ {z | a = z ∨ related T a z} ↔ a = b ∨ related T a b" (!! in_abs z (by subst)))
				(i #"a = a" mEqId)
				(j #"transitive T → a = x ∨ related T a x → x = y ∨ related T x y → (a = y ∨ related T a y) ∧ (related T a x ∨ related T x y → related T a y)"
					within_join)
				(k #"G → (x ∈ {z | a = z ∨ related T a z} ∧ related R x y → y ∈ {z | a = z ∨ related T a z})" (by taut m n t r j))
				(g #"G → ∀ x ∀ y (x ∈ {z | a = z ∨ related T a z} ∧ related R x y → y ∈ {z | a = z ∨ related T a z})" (!! iald x (!! iald y k)))
				(e #"a ∈ {z | a = z ∨ related T a z} → ∀ x ∀ y (x ∈ {z | a = z ∨ related T a z} ∧ related R x y → y ∈ {z | a = z ∨ related T a z}) → reaches R a b → b ∈ {z | a = z ∨ related T a z}"
					(!! reaches_induction x y))
				(s #"related (star R) a b ↔ reaches R a b" related_star)
				(by taut ma mb i g e s)))
		(theorem F pub within_po_loc ((G wff) (H class) (a b set)) #"G → related (ex_po_loc H) a b → related (ex_po H) a b"
			(proof (i #"related (ex_po_loc H) a b ↔ related (ex_po H) a b ∧ related (ex_same_loc H) a b" related_ex_po_loc) (by taut i)))))
