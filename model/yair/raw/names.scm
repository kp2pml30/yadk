(define-library (model yair raw names)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw bodies) F) model/yair/raw/bodies:)
		(prefix (only (model yair raw cases) F) model/yair/raw/cases:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/names"))
		(import-unit F model/yair/raw/bodies:F)
		(import-unit F model/yair/raw/cases:F)

		(theorem F yn_in ((G X V class) (a w set)) #"pr a w ∈ yb_set G X V ↔ (a = X ∧ w = V ∨ ¬ a = X ∧ pr a w ∈ G)"
			(proof
				(q1 #"i = a ∧ z = w → ((i = X ∧ z = V ∨ ¬ i = X ∧ pr i z ∈ G) ↔ (a = X ∧ w = V ∨ ¬ a = X ∧ pr a w ∈ G))" (by congr))
				(!! ym_rel_class i z q1)))
		(theorem F pub yn_new ((G X V class) (hx #"is_set X") (hv #"is_set V")) #"pr X V ∈ yb_set G X V"
			(proof
				(m #"pr a w ∈ yb_set G X V ↔ (a = X ∧ w = V ∨ ¬ a = X ∧ pr a w ∈ G)" yn_in)
				(c #"a = X ∧ w = V → (pr a w ∈ yb_set G X V ↔ pr X V ∈ yb_set G X V)" (by congr))
				(k #"a = X → w = V → pr X V ∈ yb_set G X V" (by taut m c))
				(k1 #"w = V → a = X → pr X V ∈ yb_set G X V" (by taut k))
				(k2 #"a = X → pr X V ∈ yb_set G X V" (ax_mp hv (!! yi_val0 w k1)))
				(ax_mp hx (!! yi_val0 a k2))))
		(theorem F pub yn_old ((G X V A W class) (ha #"is_set A") (hw #"is_set W")) #"¬ A = X → pr A W ∈ G → pr A W ∈ yb_set G X V"
			(proof
				(m #"pr a w ∈ yb_set G X V ↔ (a = X ∧ w = V ∨ ¬ a = X ∧ pr a w ∈ G)" yn_in)
				(c #"a = A ∧ w = W → (pr a w ∈ yb_set G X V ↔ pr A W ∈ yb_set G X V)" (by congr))
				(d #"a = A ∧ w = W → (pr a w ∈ G ↔ pr A W ∈ G)" (by congr))
				(e #"a = A → (a = X ↔ A = X)" (by congr))
				(k1 #"w = W → a = A → ¬ A = X → pr A W ∈ G → pr A W ∈ yb_set G X V" (by taut m c d e))
				(k2 #"a = A → ¬ A = X → pr A W ∈ G → pr A W ∈ yb_set G X V" (ax_mp hw (!! yi_val0 w k1)))
				(ax_mp ha (!! yi_val0 a k2))))
		# --Arguments
		(theorem F yn_ok_of ((G A class) (H wff) (bound i x y v set) (h1 #"H → pr i x ∈ A → ∃ v pr x v ∈ G") (h2 #"H → pr i x ∈ A → pr i y ∈ A → x = y")) #"H → yb_argsOk G A"
			(proof
				(a #"H → ∀ i ∀ x (pr i x ∈ A → ∃ v pr x v ∈ G)" (!! iald i (!! iald x h1)))
				(b #"H → ∀ i ∀ x ∀ y (pr i x ∈ A → pr i y ∈ A → x = y)" (!! iald i (!! iald x (!! iald y h2))))
				(c #"H → ∀ i ∀ x (pr i x ∈ A → ∃ v pr x v ∈ G) ∧ ∀ i ∀ x ∀ y (pr i x ∈ A → pr i y ∈ A → x = y)" (iand a b))
				c))
		(theorem F yn_ok_has ((G A class) (i x set) (bound v set)) #"yb_argsOk G A → pr i x ∈ A → ∃ v pr x v ∈ G"
			(proof
				(a #"yb_argsOk G A → ∀ i1 ∀ x1 (pr i1 x1 ∈ A → ∃ v pr x1 v ∈ G) ∧ ∀ i1 ∀ x1 ∀ y1 (pr i1 x1 ∈ A → pr i1 y1 ∈ A → x1 = y1)" Lid)
				(b #"yb_argsOk G A → ∀ i1 ∀ x1 (pr i1 x1 ∈ A → ∃ v pr x1 v ∈ G)" (by taut a))
				(by inst b i x)))
		(theorem F yn_ok_one ((G A class) (i x y set)) #"yb_argsOk G A → pr i x ∈ A → pr i y ∈ A → x = y"
			(proof
				(a #"yb_argsOk G A → ∀ i1 ∀ x1 (pr i1 x1 ∈ A → ∃ v pr x1 v ∈ G) ∧ ∀ i1 ∀ x1 ∀ y1 (pr i1 x1 ∈ A → pr i1 y1 ∈ A → x1 = y1)" Lid)
				(b #"yb_argsOk G A → ∀ i1 ∀ x1 ∀ y1 (pr i1 x1 ∈ A → pr i1 y1 ∈ A → x1 = y1)" (by taut a))
				(by inst b i x y)))
		(theorem F pub yn_ok_none ((G class)) #"yb_argsOk G mz"
			(proof
				(n1 #"pr i x ∈ mz → ∃ v pr x v ∈ G" yi_no_el)
				(n2 #"pr i x ∈ mz → pr i y ∈ mz → x = y" yi_no_el)
				(k #"T. → yb_argsOk G mz" (!! yn_ok_of i x y v (La1i n1) (La1i n2)))
				(by taut k)))
		(theorem F yn_ok_set_at ((G A I class) (n u set)) #"yb_argsOk G A → pr n u ∈ G → yb_argsOk G (yb_set A I n)"
			(proof
				(m1 #"pr i x ∈ yb_set A I n ↔ (i = I ∧ x = n ∨ ¬ i = I ∧ pr i x ∈ A)" yn_in)
				(m2 #"pr i y ∈ yb_set A I n ↔ (i = I ∧ y = n ∨ ¬ i = I ∧ pr i y ∈ A)" yn_in)
				(h1 #"yb_argsOk G A → pr i x ∈ A → ∃ v pr x v ∈ G" (!! yn_ok_has v))
				(h2 #"yb_argsOk G A → pr i x ∈ A → pr i y ∈ A → x = y" yn_ok_one)
				(e #"x = n ∧ y = n → x = y" (mEqTrd anl (opsSym anr)))
				(c #"x = n → (pr x u ∈ G ↔ pr n u ∈ G)" (by congr))
				(g #"pr x u ∈ G → pr x u ∈ G" Lid)
				(g1 #"pr x u ∈ G → ∃ v pr x v ∈ G" (by exi g u))
				(k1 #"yb_argsOk G A ∧ pr n u ∈ G → pr i x ∈ yb_set A I n → ∃ v pr x v ∈ G" (by taut m1 h1 c g1))
				(k2 #"yb_argsOk G A ∧ pr n u ∈ G → pr i x ∈ yb_set A I n → pr i y ∈ yb_set A I n → x = y" (by taut m1 m2 h2 e))
				(exp (!! yn_ok_of i x y v k1 k2))))
		(theorem F pub yn_ok_set ((G A I X V class) (hx #"is_set X") (hv #"is_set V")) #"yb_argsOk G A → pr X V ∈ G → yb_argsOk G (yb_set A I X)"
			(proof
				(a #"yb_argsOk G A → pr n u ∈ G → yb_argsOk G (yb_set A I n)" yn_ok_set_at)
				(c #"n = X ∧ u = V → (pr n u ∈ G ↔ pr X V ∈ G)" (by congr))
				(d #"n = X → (yb_argsOk G (yb_set A I n) ↔ yb_argsOk G (yb_set A I X))" (by congr))
				(k1 #"u = V → n = X → yb_argsOk G A → pr X V ∈ G → yb_argsOk G (yb_set A I X)" (by taut a c d))
				(k2 #"n = X → yb_argsOk G A → pr X V ∈ G → yb_argsOk G (yb_set A I X)" (ax_mp hv (!! yi_val0 u k1)))
				(ax_mp hx (!! yi_val0 n k2))))
		(theorem F pub yn_args_none ((G class)) #"yb_args G mz = mz"
			'(!! ax_gen t (ibii (Lsyl (!! eex i (!! eex v (Lsyl (!! eex x (Lsyl yi_no_el anl)) anr))) (bi1i relationBit)) (sylc absurd (La1i mNoBits) Lid))))
		(theorem F yn_args_pairs ((G A class)) #"yi_pairs (yb_args G A)"
			(proof (a #"yi_pairs (relationClass i v (∃ x (pr i x ∈ A ∧ pr x v ∈ G)))" (!! yi_rel_pairs i v)) a))
		(theorem F yn_args_set_at ((G A I class) (n u set)) #"yi_env G ∧ pr n u ∈ G → yb_args G (yb_set A I n) = yb_set (yb_args G A) I u"
			(proof
				(m1 #"pr i v ∈ yb_args G (yb_set A I n) ↔ ∃ y (pr i y ∈ yb_set A I n ∧ pr y v ∈ G)" (!! yi_args_at y))
				(m2 #"pr i v ∈ yb_set (yb_args G A) I u ↔ (i = I ∧ v = u ∨ ¬ i = I ∧ pr i v ∈ yb_args G A)" yn_in)
				(m3 #"pr i v ∈ yb_args G A ↔ ∃ x (pr i x ∈ A ∧ pr x v ∈ G)" (!! yi_args_at x))
				(m4 #"pr i x ∈ yb_set A I n ↔ (i = I ∧ x = n ∨ ¬ i = I ∧ pr i x ∈ A)" yn_in)
				(m7 #"pr i y ∈ yb_set A I n ↔ (i = I ∧ y = n ∨ ¬ i = I ∧ pr i y ∈ A)" yn_in)
				(c #"y = n → (pr y v ∈ G ↔ pr n v ∈ G)" (by congr))
				(e #"yi_env G → pr n v ∈ G ∧ pr n u ∈ G → v = u" yi_env_at)
				(w0 #"pr i y ∈ A ∧ pr y v ∈ G → pr i y ∈ A ∧ pr y v ∈ G" Lid)
				(w1 #"pr i y ∈ A ∧ pr y v ∈ G → ∃ x (pr i x ∈ A ∧ pr x v ∈ G)" (by exi w0 y))
				(r1 #"pr i y ∈ yb_set A I n ∧ pr y v ∈ G → yi_env G ∧ pr n u ∈ G → (i = I ∧ v = u ∨ ¬ i = I ∧ pr i v ∈ yb_args G A)" (by taut m3 m7 c e w1))
				(r2 #"(∃ y (pr i y ∈ yb_set A I n ∧ pr y v ∈ G)) → yi_env G ∧ pr n u ∈ G → (i = I ∧ v = u ∨ ¬ i = I ∧ pr i v ∈ yb_args G A)" (!! eex y r1))
				(m5 #"pr i n ∈ yb_set A I n ↔ (i = I ∧ n = n ∨ ¬ i = I ∧ pr i n ∈ A)" yn_in)
				(m6 #"n = n" mEqId)
				(c2 #"v = u → (pr n v ∈ G ↔ pr n u ∈ G)" (by congr))
				(l1 #"(i = I ∧ v = u) ∧ pr n u ∈ G → pr i n ∈ yb_set A I n ∧ pr n v ∈ G" (by taut m5 m6 c2))
				(l2 #"(i = I ∧ v = u) ∧ pr n u ∈ G → ∃ y (pr i y ∈ yb_set A I n ∧ pr y v ∈ G)" (by exi l1 n))
				(l0 #"pr i x ∈ yb_set A I n ∧ pr x v ∈ G → pr i x ∈ yb_set A I n ∧ pr x v ∈ G" Lid)
				(l3 #"pr i x ∈ yb_set A I n ∧ pr x v ∈ G → ∃ y (pr i y ∈ yb_set A I n ∧ pr y v ∈ G)" (by exi l0 x))
				(l4 #"pr i x ∈ A ∧ pr x v ∈ G → ¬ i = I → ∃ y (pr i y ∈ yb_set A I n ∧ pr y v ∈ G)" (by taut l3 m4))
				(l5 #"(∃ x (pr i x ∈ A ∧ pr x v ∈ G)) → ¬ i = I → ∃ y (pr i y ∈ yb_set A I n ∧ pr y v ∈ G)" (!! eex x l4))
				(b1 #"pair i v ∈ yb_args G (yb_set A I n) ↔ pr i v ∈ yb_args G (yb_set A I n)" Lbiid)
				(b2 #"pair i v ∈ yb_set (yb_args G A) I u ↔ pr i v ∈ yb_set (yb_args G A) I u" Lbiid)
				(k #"yi_env G ∧ pr n u ∈ G → (pair i v ∈ yb_args G (yb_set A I n) ↔ pair i v ∈ yb_set (yb_args G A) I u)" (by taut m1 m2 m3 r2 l2 l5 b1 b2))
				(z #"yi_pairs (yb_args G (yb_set A I n)) ∧ yi_pairs (yb_set (yb_args G A) I u) → yi_env G ∧ pr n u ∈ G → yb_args G (yb_set A I n) = yb_set (yb_args G A) I u" (!! yi_pairs_eq i v k))
				(p1 #"yi_pairs (yb_args G (yb_set A I n))" yn_args_pairs)
				(p2 #"yi_pairs (yb_set (yb_args G A) I u)" (!! yi_rel_pairs i v))
				(by taut z p1 p2)))
		(theorem F pub yn_args_set ((G A I X V class) (hx #"is_set X") (hv #"is_set V")) #"yi_env G → pr X V ∈ G → yb_args G (yb_set A I X) = yb_set (yb_args G A) I V"
			(proof
				(a #"yi_env G ∧ pr n u ∈ G → yb_args G (yb_set A I n) = yb_set (yb_args G A) I u" yn_args_set_at)
				(c #"n = X ∧ u = V → (pr n u ∈ G ↔ pr X V ∈ G)" (by congr))
				(d #"n = X ∧ u = V → (yb_args G (yb_set A I n) = yb_set (yb_args G A) I u ↔ yb_args G (yb_set A I X) = yb_set (yb_args G A) I V)" (by congr))
				(k1 #"u = V → n = X → yi_env G → pr X V ∈ G → yb_args G (yb_set A I X) = yb_set (yb_args G A) I V" (by taut a c d))
				(k2 #"n = X → yi_env G → pr X V ∈ G → yb_args G (yb_set A I X) = yb_set (yb_args G A) I V" (ax_mp hv (!! yi_val0 u k1)))
				(ax_mp hx (!! yi_val0 n k2))))
		# --Types
		(theorem F pub yn_types_none () #"yb_types mz = mz" (proof yi_types_mz))
		(theorem F yn_type_at ((G class) (i t set) (bound x set)) #"pr i t ∈ yb_types G ↔ ∃ x yb_at G i t x" (proof (by member)))
		(theorem F yn_types_pairs ((G class)) #"yi_pairs (yb_types G)"
			(proof (a #"yi_pairs (relationClass i t (∃ x yb_at G i t x))" (!! yi_rel_pairs i t)) a))
		(theorem F yn_types_set_at ((G I class) (s u set)) #"yb_types (yb_set G I (pr s u)) = yb_set (yb_types G) I s"
			(proof
				(m1 #"pr i t ∈ yb_types (yb_set G I (pr s u)) ↔ ∃ y yb_at (yb_set G I (pr s u)) i t y" (!! yn_type_at y))
				(m2 #"pr i t ∈ yb_set (yb_types G) I s ↔ (i = I ∧ t = s ∨ ¬ i = I ∧ pr i t ∈ yb_types G)" yn_in)
				(m3 #"pr i t ∈ yb_types G ↔ ∃ x yb_at G i t x" (!! yn_type_at x))
				(m4 #"pr i w ∈ yb_set G I (pr s u) ↔ (i = I ∧ w = pr s u ∨ ¬ i = I ∧ pr i w ∈ G)" yn_in)
				(c1 #"w = pr t x → (pr i w ∈ yb_set G I (pr s u) ↔ pr i (pr t x) ∈ yb_set G I (pr s u))" (by congr))
				(c2 #"w = pr t x → (w = pr s u ↔ pr t x = pr s u)" (by congr))
				(c3 #"w = pr t x → (pr i w ∈ G ↔ pr i (pr t x) ∈ G)" (by congr))
				(b3 #"yb_at (yb_set G I (pr s u)) i t x ↔ pr i (pr t x) ∈ yb_set G I (pr s u)" Lbiid)
				(b4 #"yb_at G i t x ↔ pr i (pr t x) ∈ G" Lbiid)
				(m5a #"w = pr t x → (yb_at (yb_set G I (pr s u)) i t x ↔ (i = I ∧ pr t x = pr s u ∨ ¬ i = I ∧ yb_at G i t x))" (by taut m4 c1 c2 c3 b3 b4))
				(m5 #"yb_at (yb_set G I (pr s u)) i t x ↔ (i = I ∧ pr t x = pr s u ∨ ¬ i = I ∧ yb_at G i t x)" (ax_mp ym_pair_set (!! yi_val0 w m5a)))
				(i1 #"pr t x = pr s u → t = s" (by cases))
				(w1 #"yb_at G i t x → ∃ x yb_at G i t x" (!! iex x))
				(r1 #"yb_at (yb_set G I (pr s u)) i t x → (i = I ∧ t = s ∨ ¬ i = I ∧ pr i t ∈ yb_types G)" (by taut m5 m3 i1 w1))
				(r3 #"x = y → (yb_at (yb_set G I (pr s u)) i t x ↔ yb_at (yb_set G I (pr s u)) i t y)" (by congr))
				(r4 #"x = y → yb_at (yb_set G I (pr s u)) i t y → (i = I ∧ t = s ∨ ¬ i = I ∧ pr i t ∈ yb_types G)" (by taut r1 r3))
				(r5 #"yb_at (yb_set G I (pr s u)) i t y → (i = I ∧ t = s ∨ ¬ i = I ∧ pr i t ∈ yb_types G)" (ax_mp set_is_set (!! yi_val0 x r4)))
				(r2 #"(∃ y yb_at (yb_set G I (pr s u)) i t y) → (i = I ∧ t = s ∨ ¬ i = I ∧ pr i t ∈ yb_types G)" (!! eex y r5))
				(e1 #"x = u ∧ t = s → pr t x = pr s u" (by congr))
				(w3 #"yb_at (yb_set G I (pr s u)) i t x → yb_at (yb_set G I (pr s u)) i t x" Lid)
				(w2 #"yb_at (yb_set G I (pr s u)) i t x → ∃ y yb_at (yb_set G I (pr s u)) i t y" (by exi w3 x))
				(l1 #"x = u → i = I ∧ t = s → ∃ y yb_at (yb_set G I (pr s u)) i t y" (by taut m5 e1 w2))
				(l2 #"i = I ∧ t = s → ∃ y yb_at (yb_set G I (pr s u)) i t y" (ax_mp set_is_set (!! yi_val0 x l1)))
				(l3 #"yb_at G i t x → ¬ i = I → ∃ y yb_at (yb_set G I (pr s u)) i t y" (by taut m5 w2))
				(l4 #"(∃ x yb_at G i t x) → ¬ i = I → ∃ y yb_at (yb_set G I (pr s u)) i t y" (!! eex x l3))
				(b1 #"pair i t ∈ yb_types (yb_set G I (pr s u)) ↔ pr i t ∈ yb_types (yb_set G I (pr s u))" Lbiid)
				(b2 #"pair i t ∈ yb_set (yb_types G) I s ↔ pr i t ∈ yb_set (yb_types G) I s" Lbiid)
				(k #"T. → (pair i t ∈ yb_types (yb_set G I (pr s u)) ↔ pair i t ∈ yb_set (yb_types G) I s)" (by taut m1 m2 m3 r2 l2 l4 b1 b2))
				(z #"yi_pairs (yb_types (yb_set G I (pr s u))) ∧ yi_pairs (yb_set (yb_types G) I s) → T. → yb_types (yb_set G I (pr s u)) = yb_set (yb_types G) I s" (!! yi_pairs_eq i t k))
				(p1 #"yi_pairs (yb_types (yb_set G I (pr s u)))" yn_types_pairs)
				(p2 #"yi_pairs (yb_set (yb_types G) I s)" (!! yi_rel_pairs i t))
				(by taut z p1 p2)))
		(theorem F pub yn_types_set ((G I T V class) (ht #"is_set T") (hv #"is_set V")) #"yb_types (yb_set G I (pr T V)) = yb_set (yb_types G) I T"
			(proof
				(a #"yb_types (yb_set G I (pr s u)) = yb_set (yb_types G) I s" yn_types_set_at)
				(d #"s = T ∧ u = V → (yb_types (yb_set G I (pr s u)) = yb_set (yb_types G) I s ↔ yb_types (yb_set G I (pr T V)) = yb_set (yb_types G) I T)" (by congr))
				(k1 #"u = V → s = T → yb_types (yb_set G I (pr T V)) = yb_set (yb_types G) I T" (by taut a d))
				(k2 #"s = T → yb_types (yb_set G I (pr T V)) = yb_set (yb_types G) I T" (ax_mp hv (!! yi_val0 u k1)))
				(ax_mp ht (!! yi_val0 s k2))))
		# --A set for each environment
		(theorem F pub yn_next ((C wff) (P L I F G X V K M H class) (bound x set) (h #"C → x = yb_set G X V → yi_body P L I F x K M H")) #"C → yi_body P L I F (yb_set G X V) K M H"
			(proof
				(c #"x = yb_set G X V → (yi_body P L I F x K M H ↔ yi_body P L I F (yb_set G X V) K M H)" (by congr))
				(a #"x = yb_set G X V → C → yi_body P L I F (yb_set G X V) K M H" (by taut h c))
				(b #"is_set (yb_set G X V) → C → yi_body P L I F (yb_set G X V) K M H" (!! yi_val0 x a))
				(n #"¬ (is_set (yb_set G X V) ∧ (is_set M ∧ is_set H)) → yi_body P L I F (yb_set G X V) K M H" yi_none_of)
				(by taut b n)))
		(theorem F pub yn_here ((G X T W Y class) (hx #"is_set X")) #"Y = yb_set G X (pr T W) → yb_at Y X T W"
			(proof
				(a #"pr X (pr T W) ∈ yb_set G X (pr T W)" (yn_new hx ym_pair_set))
				(c #"Y = yb_set G X (pr T W) → (yb_at Y X T W ↔ yb_at (yb_set G X (pr T W)) X T W)" (by congr))
				(d #"yb_at (yb_set G X (pr T W)) X T W" a)
				(by taut c d)))
		(theorem F pub yn_keep ((G X V A T W Y class) (ha #"is_set A")) #"¬ A = X → Y = yb_set G X V → yb_at G A T W → yb_at Y A T W"
			(proof
				(a #"¬ A = X → pr A (pr T W) ∈ G → pr A (pr T W) ∈ yb_set G X V" (yn_old ha ym_pair_set))
				(d #"¬ A = X → yb_at G A T W → yb_at (yb_set G X V) A T W" a)
				(c #"Y = yb_set G X V → (yb_at Y A T W ↔ yb_at (yb_set G X V) A T W)" (by congr))
				(by taut c d)))
		(theorem F pub yn_number ((N class)) #"pNat N → is_set N" (proof (!! eximi x anr)))
		(theorem F pub yn_memory ((C wff) (P L I F G K M H class) (bound x set) (h #"C → x = M → yi_body P L I F G K x H")) #"C → yi_body P L I F G K M H"
			(proof
				(c #"x = M → (yi_body P L I F G K x H ↔ yi_body P L I F G K M H)" (by congr))
				(a #"x = M → C → yi_body P L I F G K M H" (by taut h c))
				(b #"is_set M → C → yi_body P L I F G K M H" (!! yi_val0 x a))
				(n #"¬ (is_set G ∧ (is_set M ∧ is_set H)) → yi_body P L I F G K M H" yi_none_of)
				(by taut b n)))
		(theorem F pub yn_set_set ((G X V class)) #"is_set G → is_set (yb_set G X V)"
			(proof
				(m #"pr i b ∈ yb_set G X V ↔ (i = X ∧ b = V ∨ ¬ i = X ∧ pr i b ∈ G)" yn_in)
				(p0 #"yi_pairs (relationClass i b (i = X ∧ b = V ∨ ¬ i = X ∧ pr i b ∈ G))" (!! yi_rel_pairs i b))
				(p1 #"yi_pairs (yb_set G X V)" p0)
				(p2 #"yi_pairs (yb_set G X V) → t ∈ yb_set G X V → ∃ i ∃ b t = pair i b" (!! yi_pairs_at i b))
				(c0 #"i = X ∧ b = V → pr i b = pr X V" (by congr))
				(c1 #"t = pr i b → (t ∈ yb_set G X V ↔ pr i b ∈ yb_set G X V)" (by congr))
				(c2 #"t = pr i b → (t ∈ G ↔ pr i b ∈ G)" (by congr))
				(c3 #"(t = pr i b ∧ pr i b = pr X V) ∧ p = pr X V → t = p" (mEqTrd anll (mEqTrd anlr (opsSym anr))))
				(a #"t ∈ adjoin_class G p ↔ t ∈ G ∨ t = p" in_adjoin)
				(bi #"t = pair i b ↔ t = pr i b" Lbiid)
				(k #"t = pair i b → p = pr X V → t ∈ yb_set G X V → t ∈ adjoin_class G p" (by taut m c0 c1 c2 c3 a bi))
				(k1 #"(∃ i ∃ b t = pair i b) → p = pr X V → t ∈ yb_set G X V → t ∈ adjoin_class G p" (!! eex i (!! eex b k)))
				(k2 #"p = pr X V → t ∈ yb_set G X V → t ∈ adjoin_class G p" (by taut p1 p2 k1))
				(k3 #"p = pr X V → ∀ t (t ∈ yb_set G X V → t ∈ adjoin_class G p)" (!! iald t k2))
				(k4 #"p = pr X V → yb_set G X V ⊆ adjoin_class G p" k3)
				(s #"is_set (adjoin_class G p) → yb_set G X V ⊆ adjoin_class G p → is_set (yb_set G X V)" sub_is_set)
				(j #"is_set G → is_set (adjoin_class G p)" adjoin_is_set)
				(z #"p = pr X V → is_set G → is_set (yb_set G X V)" (by taut k4 s j))
				(ax_mp ym_pair_set (!! yi_val0 p z))))
		))
