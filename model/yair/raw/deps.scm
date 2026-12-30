(define-library (model yair raw deps)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(prefix (only (model yair raw reach) F) model/yair/raw/reach:)
		(prefix (only (model yair bottom example) F) model/yair/bottom/example:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/deps"))
		(import-unit F model/yair/raw/reach:F)
		(import-unit F model/yair/bottom/example:F)
		(def F ym_of_kind ((Z K class) (dummy m x q y set)) wff #"∃ m ∃ x ∃ q ∃ y Z = ym_action (pair K m) x q y")
		(def F ym_loads ((T class) (dummy i z set)) class #"{i | ∃ z (bytes_at T i z ∧ ym_of_kind z kind_read)}")
		(def F ym_before ((T I class) (dummy j set)) class #"{j | j ∈ ym_loads T ∧ paLT j I}")
		(def F ym_ctrl ((Z class) (dummy j l x q y set)) class #"{j | ∃ l ∃ x ∃ q ∃ y (Z = ym_action l x q y ∧ j ∈ y)}")
		(def F ym_action_ok ((Z B C class) (dummy k m x q y set)) wff
			#"∃ k ∃ m ∃ x ∃ q ∃ y (Z = ym_action (pair k m) x q y ∧ ((k = kind_read ∧ x = empty_class) ∨ k = kind_write) ∧ ((x ⊆ B ∧ q ⊆ B) ∧ (y ⊆ B ∧ y ⊆ C)))")
		(def F ym_deps_ok ((D C S N class) (dummy i j y z set)) wff
			#"seq_of S N seq_univ ∧ (range_class D ⊆ ym_loads S ∧ C ⊆ ym_loads S) ∧ ∀ i ∀ z (bytes_at S i z → ym_action_ok z (ym_before S i) C) ∧ ∀ i ∀ j ∀ y ∀ z (bytes_at S i y ∧ bytes_at S j z ∧ paLT i j → ym_ctrl y ⊆ ym_ctrl z)")
		(def F ym_inv ((U class) (dummy g d c e t n k set)) wff
			#"∀ g ∀ d ∀ c ∀ e ∀ t ∀ n ∀ k (U = ym_state g d c e t n k → ym_deps_ok d c t n)")
		(define F
			(congr-lemmas F
				'((ym_action 4 #false) (ym_state 7 #false) (ym_of_kind 2 #true) (ym_loads 1 #false) (ym_before 2 #false) (ym_ctrl 1 #false)
					(ym_action_ok 3 #true) (seq_of 3 #true) (ym_deps_ok 4 #true) (ym_inv 1 #true))))
		# A pair is a set, whatever its parts are, and gives its 1st part where that of an equal pair is a set
		(theorem F ym_adjoin_set ((C B class)) #"is_set C → is_set (adjoin_class C B)"
			(proof
				(a #"is_set C → is_set (adjoin_class C b)" adjoin_is_set)
				(e #"b = B → adjoin_class C b = adjoin_class C B" (by congr))
				(e2 #"b = B → (is_set (adjoin_class C b) ↔ is_set (adjoin_class C B))" (by congr))
				(k #"b = B → (is_set C → is_set (adjoin_class C B))" (by taut a e2))
				(y #"is_set B → (is_set C → is_set (adjoin_class C B))" (!! eex b k))
				(i #"x = B → is_set B" (!! iex x))
				(m #"x ∈ adjoin_class C B ↔ x ∈ C ∨ x = B" in_adjoin)
				(f #"¬ is_set B → (x ∈ adjoin_class C B → x ∈ C)" (by taut i m))
				(g #"¬ is_set B → adjoin_class C B ⊆ C" (!! iald x f))
				(s #"is_set C → adjoin_class C B ⊆ C → is_set (adjoin_class C B)" sub_is_set)
				(by taut y g s)))
		(theorem F ym_pair_set ((A B class)) #"is_set (pair A B)"
			(proof
				(m #"s ∈_class pair A B ↔ ∀ y (y ∈_set s ↔ y = A) ∨ ∀ y (y ∈_set s ↔ (y = A ∨ y = B))" (!! pair_mem y))
				(sm #"s ∈ pair A B ↔ s ∈_class pair A B" set_mem)
				(i1 #"∀ y (y ∈_set s ↔ y = A) → (x ∈_set s ↔ x = A)" (!! xSingleC y))
				(i2 #"∀ y (y ∈_set s ↔ (y = A ∨ y = B)) → (x ∈_set s ↔ (x = A ∨ x = B))" (!! xDoubleC y))
				(a1 #"x ∈ adjoin_class (adjoin_class empty_class A) B ↔ x ∈ adjoin_class empty_class A ∨ x = B" in_adjoin)
				(a2 #"x ∈ adjoin_class empty_class A ↔ x ∈ empty_class ∨ x = A" in_adjoin)
				(xm #"x ∈ s ↔ x ∈_set s" (bitr set_mem mMember))
				(f #"s ∈ pair A B → (x ∈ s → x ∈ adjoin_class (adjoin_class empty_class A) B)" (by taut m sm i1 i2 a1 a2 xm))
				(g #"s ∈ pair A B → s ⊆ adjoin_class (adjoin_class empty_class A) B" (!! iald x f))
				(p #"s ∈ parts_class (adjoin_class (adjoin_class empty_class A) B) ↔ s ⊆ adjoin_class (adjoin_class empty_class A) B" in_parts)
				(h #"s ∈ pair A B → s ∈ parts_class (adjoin_class (adjoin_class empty_class A) B)" (by taut g p))
				(w #"pair A B ⊆ parts_class (adjoin_class (adjoin_class empty_class A) B)" (!! ax_gen s h))
				(z #"is_set (parts_class (adjoin_class (adjoin_class empty_class A) B))" (ax_mp (ax_mp (ax_mp empty_is_set ym_adjoin_set) ym_adjoin_set) parts_is_set))
				(ax_mp w (ax_mp z sub_is_set))))
		(theorem F ym_no_left ((A B D class) (c set)) #"¬ is_set A → ¬ pair A B = pair c D"
			(proof
				(n #"e ∈_class pair A B ↔ ∀ y (y ∈_set e ↔ y = A) ∨ ∀ y (y ∈_set e ↔ (y = A ∨ y = B))" (!! pair_mem y))
				(m #"e ∈_class pair c D ↔ ∀ y (y ∈_set e ↔ y = c) ∨ ∀ y (y ∈_set e ↔ (y = c ∨ y = D))" (!! pair_mem y))
				(q #"pair A B = pair c D → (e ∈_class pair A B ↔ e ∈_class pair c D)" bCEval)
				(z #"zEmpty e → ¬ c ∈_set e" (by inst (zEmpty e) c))
				(zy #"zEmpty e → ¬ y ∈_set e" (by inst (zEmpty e) y))
				(i #"y = A → is_set A" (!! iex y))
				(g #"zEmpty e ∧ ¬ is_set A → (y ∈_set e ↔ y = A)" (by taut zy i))
				(h #"zEmpty e ∧ ¬ is_set A → ∀ y (y ∈_set e ↔ y = A)" (!! iald y g))
				(i1 #"∀ y (y ∈_set e ↔ y = c) → (c ∈_set e ↔ c = c)" (!! xSingleC y))
				(i2 #"∀ y (y ∈_set e ↔ (y = c ∨ y = D)) → (c ∈_set e ↔ (c = c ∨ c = D))" (!! xDoubleC y))
				(r #"c = c" mEqId)
				(k #"zEmpty e → (¬ is_set A → ¬ pair A B = pair c D)" (by taut n m q z h i1 i2 r))
				(ax_mp emptySet (!! eex e k))))
		(theorem F ym_pair_left ((A B D class) (c set)) #"pair A B = pair c D → A = c"
			(proof
				(f #"pr a B = pr c D → a = c" (xFst xSetS xSetS))
				(f2 #"pair a B = pair c D → a = c" f)
				(e #"a = A → pair a B = pair A B" pair_eq1)
				(t #"pair a B = pair A B → pair A B = pair c D → pair a B = pair c D" Teqtr)
				(t2 #"a = A → a = c → A = c" (exp (mEqTrd (opsSym anl) anr)))
				(k #"a = A → (pair A B = pair c D → A = c)" (by taut f2 e t t2))
				(s #"is_set A → (pair A B = pair c D → A = c)" (!! eex a k))
				(n #"¬ is_set A → ¬ pair A B = pair c D" ym_no_left)
				(by taut s n)))
		(theorem F ym_pair_sets ((A B D class) (c set) (b #"is_set B") (d #"is_set D")) #"pair A B = pair c D → A = c ∧ B = D"
			(proof
				(l #"pair A B = pair c D → A = c" ym_pair_left)
				(e #"pair A B = pair c D → pair c B = pair c D" (mEqTrd (opsSym (Lsyl pair_eq1 l)) Lid))
				(i #"pair A B = pair c D → c = c ∧ B = D" (pair_injd (La1i set_is_set) (La1i b) (La1i set_is_set) (La1i d) e))
				(by taut l i)))
		(theorem F ym_state_sets ((G D C E S N K class) (g d c e t n k set) (h #"is_set K"))
			#"ym_state G D C E S N K = ym_state g d c e t n k → ((D = d ∧ C = c) ∧ (S = t ∧ N = n)) ∧ K = k"
			(proof
				(q #"ym_state G D C E S N K = ym_state g d c e t n k → pair G (pair D (pair C (pair E (pair S (pair N K))))) = pair g (pair d (pair c (pair e (pair t (pair n k)))))" Lid)
				(p0 #"pair G (pair D (pair C (pair E (pair S (pair N K))))) = pair g (pair d (pair c (pair e (pair t (pair n k))))) → G = g ∧ pair D (pair C (pair E (pair S (pair N K)))) = pair d (pair c (pair e (pair t (pair n k))))" (ym_pair_sets ym_pair_set ym_pair_set))
				(p1 #"pair D (pair C (pair E (pair S (pair N K)))) = pair d (pair c (pair e (pair t (pair n k)))) → D = d ∧ pair C (pair E (pair S (pair N K))) = pair c (pair e (pair t (pair n k)))" (ym_pair_sets ym_pair_set ym_pair_set))
				(p2 #"pair C (pair E (pair S (pair N K))) = pair c (pair e (pair t (pair n k))) → C = c ∧ pair E (pair S (pair N K)) = pair e (pair t (pair n k))" (ym_pair_sets ym_pair_set ym_pair_set))
				(p3 #"pair E (pair S (pair N K)) = pair e (pair t (pair n k)) → E = e ∧ pair S (pair N K) = pair t (pair n k)" (ym_pair_sets ym_pair_set ym_pair_set))
				(p4 #"pair S (pair N K) = pair t (pair n k) → S = t ∧ pair N K = pair n k" (ym_pair_sets ym_pair_set ym_pair_set))
				(p5 #"pair N K = pair n k → N = n ∧ K = k" (ym_pair_sets h set_is_set))
				(by taut q p0 p1 p2 p3 p4 p5)))
		(theorem F ym_inv_of ((G D C E S N K class) (u set) (h #"is_set K")) #"ym_deps_ok D C S N ∧ u = ym_state G D C E S N K → ym_inv u"
			(proof
				(s #"ym_state G D C E S N K = ym_state g d c e t n k → ((D = d ∧ C = c) ∧ (S = t ∧ N = n)) ∧ K = k" (ym_state_sets h))
				(t0 #"u = ym_state G D C E S N K → u = ym_state g d c e t n k → ym_state G D C E S N K = ym_state g d c e t n k" Teqtr3)
				(c0 #"((D = d ∧ C = c) ∧ (S = t ∧ N = n)) ∧ K = k → (ym_deps_ok D C S N ↔ ym_deps_ok d c t n)" (by congr))
				(l #"ym_deps_ok D C S N ∧ u = ym_state G D C E S N K → (u = ym_state g d c e t n k → ym_deps_ok d c t n)" (by taut s t0 c0))
				(!! iald g (!! iald d (!! iald c (!! iald e (!! iald t (!! iald n (!! iald k l)))))))))
		(theorem F pub ym_inv_at ((s g d c e t n k set)) #"ym_inv s → s = ym_state g d c e t n k → ym_deps_ok d c t n"
			(proof (by inst (ym_inv s) g d c e t n k)))
		# What the names of a state were made from
		(theorem F ym_rel_class ((bound x y set) (a b set) (q wff) (P (wff x y)) (h #"x = a ∧ y = b → (P ↔ q)")) #"pair a b ∈ relationClass x y P ↔ q"
			(proof
				(e #"iterEdge a b (relationClass x y P) ↔ pr a b ∈ relationClass x y P" xEdge)
				(e2 #"iterEdge a b (relationClass x y P) ↔ pair a b ∈ relationClass x y P" e)
				(r #"iterEdge a b (relationClass x y P) ↔ q" (!! relationAt x y (exp (Lsyl h (anim (bi2i mSetEq) (bi2i mSetEq))))))
				(by taut e2 r)))
		(theorem F ym_name_range ((D class) (a i set)) #"pair a i ∈ D → i ∈ range_class D"
			(proof
				(m #"i ∈ range_class D ↔ ∃ x related D x i" (!! in_range_class x))
				(r #"pair a i ∈ D → related D a i" Lid)
				(e #"pair a i ∈ D → ∃ x related D x i" (by exi r a))
				(by taut m e)))
		(theorem F ym_range_sub ((bound a i set) (G wff) (D B class) (h #"G → (pair a i ∈ D → i ∈ B)")) #"G → range_class D ⊆ B"
			(proof
				(m #"i ∈ range_class D ↔ ∃ a related D a i" (!! in_range_class a))
				(r #"G → (related D a i → i ∈ B)" h)
				(e #"G → (∃ a related D a i → i ∈ B)" (!! opsElim a r))
				(k #"G → (i ∈ range_class D → i ∈ B)" (by taut m e))
				(!! iald i k)))
		(theorem F ym_deps_range ((D class) (a set)) #"ym_deps D a ⊆ range_class D"
			(proof
				(c #"j = i → (pair a j ∈ D ↔ pair a i ∈ D)" (by congr))
				(m #"i ∈ ym_deps D a ↔ pair a i ∈ D" (!! in_abs j c))
				(e #"pair a i ∈ D → i ∈ range_class D" ym_name_range)
				(k #"i ∈ ym_deps D a → i ∈ range_class D" (by taut m e))
				(!! ax_gen i k)))
		(theorem F ym_set_range ((D R B class) (x set)) #"range_class D ⊆ B ∧ R ⊆ B → range_class (ym_deps_set D x R) ⊆ B"
			(proof
				(c #"b = a ∧ j = i → ((b = x ∧ j ∈ R) ∨ (¬ b = x ∧ pair b j ∈ D) ↔ (a = x ∧ i ∈ R) ∨ (¬ a = x ∧ pair a i ∈ D))" (by subst))
				(m #"pair a i ∈ ym_deps_set D x R ↔ (a = x ∧ i ∈ R) ∨ (¬ a = x ∧ pair a i ∈ D)" (!! ym_rel_class b j c))
				(n #"pair a i ∈ D → i ∈ range_class D" ym_name_range)
				(s1 #"range_class D ⊆ B → i ∈ range_class D → i ∈ B" sub_mem)
				(s2 #"R ⊆ B → i ∈ R → i ∈ B" sub_mem)
				(k #"range_class D ⊆ B ∧ R ⊆ B → (pair a i ∈ ym_deps_set D x R → i ∈ B)" (by taut m n s1 s2))
				(!! ym_range_sub a i k)))
		(theorem F ym_args_range ((D A class)) #"range_class (ym_deps_args D A) ⊆ range_class D"
			(proof
				(c #"b = a ∧ j = i → (∃ x (pr b x ∈ A ∧ pair x j ∈ D) ↔ ∃ x (pr a x ∈ A ∧ pair x i ∈ D))" (by subst))
				(m #"pair a i ∈ ym_deps_args D A ↔ ∃ x (pr a x ∈ A ∧ pair x i ∈ D)" (!! ym_rel_class b j c))
				(n #"pair x i ∈ D → i ∈ range_class D" ym_name_range)
				(e #"pr a x ∈ A ∧ pair x i ∈ D → i ∈ range_class D" (by taut n))
				(f #"∃ x (pr a x ∈ A ∧ pair x i ∈ D) → i ∈ range_class D" (!! eex x e))
				(k #"T. → (pair a i ∈ ym_deps_args D A → i ∈ range_class D)" (by taut m f))
				(ax_mp tru (!! ym_range_sub a i k))))
		(theorem F ym_names_range ((D class) (bound a i set) (p (wff a))) #"{i | ∃ a (p ∧ pair a i ∈ D)} ⊆ range_class D"
			(proof
				(c #"i = j → (∃ a (p ∧ pair a i ∈ D) ↔ ∃ a (p ∧ pair a j ∈ D))" (by congr))
				(m #"j ∈ {i | ∃ a (p ∧ pair a i ∈ D)} ↔ ∃ a (p ∧ pair a j ∈ D)" (!! in_abs i c))
				(n #"pair a j ∈ D → j ∈ range_class D" ym_name_range)
				(e #"p ∧ pair a j ∈ D → j ∈ range_class D" (by taut n))
				(f #"∃ a (p ∧ pair a j ∈ D) → j ∈ range_class D" (!! eex a e))
				(k #"j ∈ {i | ∃ a (p ∧ pair a i ∈ D)} → j ∈ range_class D" (by taut m f))
				(!! ax_gen j k)))
		(theorem F ym_sub_eq ((A B C class)) #"B ⊆ C → A = B → A ⊆ C"
			(proof
				(c #"A = B → (A ⊆ C ↔ B ⊆ C)" (by congr))
				(by taut c)))
		(theorem F ym_pure_range ((P L F G D v r class)) #"ym_pure P L F G D v r → r ⊆ range_class D"
			(proof
				(h #"ym_pure P L F G D v r → (∃ n ∃ x (F = yb_const n x ∧ (yb_bits n x ∧ v = pr (yb_bv n) x)) ∧ r = empty_class) ∨ (∃ b ∃ s ∃ k ∃ w (F = yb_addr b ∧ ((pr b (pr s k) ∈ P ∧ pr b w ∈ L) ∧ v = pr (yb_code s) w)) ∧ r = empty_class) ∨ (yb_int F G v ∧ r = {i | ∃ a (ym_int_name F a ∧ pair a i ∈ D)}) ∨ (code_ptr_op P L F G v ∧ r = {i | ∃ a (ym_ptr_name F a ∧ pair a i ∈ D)})" Lid)
				(e0 #"r = empty_class → r ⊆ range_class D" (ax_mp empty_sub ym_sub_eq))
				(e1 #"r = {i | ∃ a (ym_int_name F a ∧ pair a i ∈ D)} → r ⊆ range_class D" (ax_mp (!! ym_names_range a i) ym_sub_eq))
				(e2 #"r = {i | ∃ a (ym_ptr_name F a ∧ pair a i ∈ D)} → r ⊆ range_class D" (ax_mp (!! ym_names_range a i) ym_sub_eq))
				(by taut h e0 e1 e2)))
		# `u` has all that the members of `d` have. The names of 1 load each are in 2 such steps from `d`
		(def F local ym_union_in ((u d set) (dummy x z set)) wff #"∀ x (∃ z (x ∈_set z ∧ z ∈_set d) → x ∈_set u)")
		(theorem F ym_union_at ((u d x z set)) #"ym_union_in u d → x ∈_set z ∧ z ∈_set d → x ∈_set u"
			(proof
				(i #"ym_union_in u d → (∃ y (x ∈_set y ∧ y ∈_set d) → x ∈_set u)" (by inst (ym_union_in u d) x))
				(l #"x ∈_set z ∧ z ∈_set d → x ∈_set z ∧ z ∈_set d" Lid)
				(e #"x ∈_set z ∧ z ∈_set d → ∃ y (x ∈_set y ∧ y ∈_set d)" (by exi l z))
				(by taut i e)))
		(theorem F ym_deps_set_is_set ((d a set)) #"is_set (ym_deps d a)"
			(proof
				(c #"j = i → (pair a j ∈ d ↔ pair a i ∈ d)" (by congr))
				(m #"i ∈ ym_deps d a ↔ pair a i ∈ d" (!! in_abs j c))
				(q0 #"p = pair a i → (p ∈ d ↔ pair a i ∈ d)" (by congr))
				(pm #"p ∈ d ↔ p ∈_set d" (bitr set_mem mMember))
				(o #"s ∈_class pair a i ↔ upair a a s ∨ upair a i s" pair_at)
				(oe #"p = pair a i → (s ∈_class p ↔ s ∈_class pair a i)" bCEval)
				(om #"s ∈_class p ↔ s ∈_set p" mMember)
				(ur #"upair a i s → i ∈_set s" upRight)
				(u1 #"ym_union_in u d → s ∈_set p ∧ p ∈_set d → s ∈_set u" ym_union_at)
				(u2 #"ym_union_in v u → i ∈_set s ∧ s ∈_set u → i ∈_set v" ym_union_at)
				(k1 #"upair a i s → p = pair a i → ym_union_in u d ∧ ym_union_in v u → pair a i ∈ d → i ∈_set v" (by taut q0 pm o oe om ur u1 u2))
				(k2 #"p = pair a i → ym_union_in u d ∧ ym_union_in v u → pair a i ∈ d → i ∈_set v" (ax_mp pairExists (!! eex s k1)))
				(k3 #"ym_union_in u d ∧ ym_union_in v u → pair a i ∈ d → i ∈_set v" (!! pair_name p k2))
				(vm #"i ∈ v ↔ i ∈_set v" (bitr set_mem mMember))
				(k4 #"ym_union_in u d ∧ ym_union_in v u → (i ∈ ym_deps d a → i ∈ v)" (by taut m k3 vm))
				(k5 #"ym_union_in u d ∧ ym_union_in v u → ym_deps d a ⊆ v" (!! iald i k4))
				(k6 #"ym_union_in u d → ym_union_in v u → is_set (ym_deps d a)" (exp (Lsyl (ax_mp set_is_set sub_is_set) k5)))
				(k7 #"ym_union_in u d → is_set (ym_deps d a)" (!! opsUse v (La1i (!! ax_un v x z)) (imp k6)))
				(ax_mp (!! ax_un u x z) (!! eex u k7))))
		# The parts of the invariant
		(theorem F ym_ok_seq ((D C S N class)) #"ym_deps_ok D C S N → seq_of S N seq_univ ∧ (range_class D ⊆ ym_loads S ∧ C ⊆ ym_loads S)"
			(proof
				(h #"ym_deps_ok D C S N → seq_of S N seq_univ ∧ (range_class D ⊆ ym_loads S ∧ C ⊆ ym_loads S) ∧ ∀ i ∀ z (bytes_at S i z → ym_action_ok z (ym_before S i) C) ∧ ∀ i ∀ j ∀ y ∀ z (bytes_at S i y ∧ bytes_at S j z ∧ paLT i j → ym_ctrl y ⊆ ym_ctrl z)" Lid)
				(by taut h)))
		(theorem F ym_ok_acts ((D C S N class) (bound i j y z set)) #"ym_deps_ok D C S N → ∀ i ∀ z (bytes_at S i z → ym_action_ok z (ym_before S i) C) ∧ ∀ i ∀ j ∀ y ∀ z (bytes_at S i y ∧ bytes_at S j z ∧ paLT i j → ym_ctrl y ⊆ ym_ctrl z)"
			(proof
				(h #"ym_deps_ok D C S N → seq_of S N seq_univ ∧ (range_class D ⊆ ym_loads S ∧ C ⊆ ym_loads S) ∧ ∀ i ∀ z (bytes_at S i z → ym_action_ok z (ym_before S i) C) ∧ ∀ i ∀ j ∀ y ∀ z (bytes_at S i y ∧ bytes_at S j z ∧ paLT i j → ym_ctrl y ⊆ ym_ctrl z)" Lid)
				(by taut h)))
		(theorem F ym_ok_action ((D C S N class) (i z set)) #"ym_deps_ok D C S N → bytes_at S i z → ym_action_ok z (ym_before S i) C"
			(proof
				(h #"ym_deps_ok D C S N → ∀ j ∀ y (bytes_at S j y → ym_action_ok y (ym_before S j) C) ∧ ∀ j ∀ k ∀ x ∀ y (bytes_at S j x ∧ bytes_at S k y ∧ paLT j k → ym_ctrl x ⊆ ym_ctrl y)" (!! ym_ok_acts j k x y))
				(l #"ym_deps_ok D C S N → ∀ j ∀ y (bytes_at S j y → ym_action_ok y (ym_before S j) C)" (by taut h))
				(by inst l i z)))
		(theorem F ym_ok_ctrl ((D C S N class) (i j y z set)) #"ym_deps_ok D C S N → bytes_at S i y ∧ bytes_at S j z ∧ paLT i j → ym_ctrl y ⊆ ym_ctrl z"
			(proof
				(h #"ym_deps_ok D C S N → ∀ l ∀ w (bytes_at S l w → ym_action_ok w (ym_before S l) C) ∧ ∀ l ∀ k ∀ x ∀ w (bytes_at S l x ∧ bytes_at S k w ∧ paLT l k → ym_ctrl x ⊆ ym_ctrl w)" (!! ym_ok_acts l k x w))
				(f #"ym_deps_ok D C S N → ∀ l ∀ k ∀ x ∀ w (bytes_at S l x ∧ bytes_at S k w ∧ paLT l k → ym_ctrl x ⊆ ym_ctrl w)" (by taut h))
				(by inst f i j y z)))
		(theorem F ym_ok_of ((bound i j y z set) (G wff) (D C S N class) (s #"G → seq_of S N seq_univ ∧ (range_class D ⊆ ym_loads S ∧ C ⊆ ym_loads S)")
				(a #"G → (bytes_at S i z → ym_action_ok z (ym_before S i) C)")
				(c #"G → (bytes_at S i y ∧ bytes_at S j z ∧ paLT i j → ym_ctrl y ⊆ ym_ctrl z)"))
			#"G → ym_deps_ok D C S N"
			(proof
				(a2 #"G → ∀ i ∀ z (bytes_at S i z → ym_action_ok z (ym_before S i) C)" (!! iald i (!! iald z a)))
				(c2 #"G → ∀ i ∀ j ∀ y ∀ z (bytes_at S i y ∧ bytes_at S j z ∧ paLT i j → ym_ctrl y ⊆ ym_ctrl z)" (!! iald i (!! iald j (!! iald y (!! iald z c)))))
				(e #"seq_of S N seq_univ ∧ (range_class D ⊆ ym_loads S ∧ C ⊆ ym_loads S) ∧ ∀ i ∀ z (bytes_at S i z → ym_action_ok z (ym_before S i) C) ∧ ∀ i ∀ j ∀ y ∀ z (bytes_at S i y ∧ bytes_at S j z ∧ paLT i j → ym_ctrl y ⊆ ym_ctrl z) → ym_deps_ok D C S N" Lid)
				(by taut s a2 c2 e)))
		(theorem F ym_action_ok_mono ((B C E H class) (z set)) #"B ⊆ E ∧ C ⊆ H → ym_action_ok z B C → ym_action_ok z E H"
			(proof
				(b #"x ⊆ B ∧ B ⊆ E → x ⊆ E" sub_trans)
				(q #"p ⊆ B ∧ B ⊆ E → p ⊆ E" sub_trans)
				(y #"r ⊆ B ∧ B ⊆ E → r ⊆ E" sub_trans)
				(w #"r ⊆ C ∧ C ⊆ H → r ⊆ H" sub_trans)
				(l #"(B ⊆ E ∧ C ⊆ H) ∧ (z = ym_action (pair k m) x p r ∧ ((k = kind_read ∧ x = empty_class) ∨ k = kind_write) ∧ ((x ⊆ B ∧ p ⊆ B) ∧ (r ⊆ B ∧ r ⊆ C))) → z = ym_action (pair k m) x p r ∧ ((k = kind_read ∧ x = empty_class) ∨ k = kind_write) ∧ ((x ⊆ E ∧ p ⊆ E) ∧ (r ⊆ E ∧ r ⊆ H))" (by taut b q y w))
				(e #"(B ⊆ E ∧ C ⊆ H) ∧ (z = ym_action (pair k m) x p r ∧ ((k = kind_read ∧ x = empty_class) ∨ k = kind_write) ∧ ((x ⊆ B ∧ p ⊆ B) ∧ (r ⊆ B ∧ r ⊆ C))) → ym_action_ok z E H" (by exi l k m x p r))
				(!! opsElim k (!! opsElim m (!! opsElim x (!! opsElim p (!! opsElim r (exp e))))))))
		# A step that adds no action
		(theorem F ym_quiet ((D C S N E H class)) #"ym_deps_ok D C S N ∧ ((range_class E ⊆ ym_loads S ∧ H ⊆ ym_loads S) ∧ C ⊆ H) → ym_deps_ok E H S N"
			(proof
				(s #"ym_deps_ok D C S N → seq_of S N seq_univ ∧ (range_class D ⊆ ym_loads S ∧ C ⊆ ym_loads S)" ym_ok_seq)
				(a #"ym_deps_ok D C S N → bytes_at S i z → ym_action_ok z (ym_before S i) C" ym_ok_action)
				(r #"ym_before S i ⊆ ym_before S i" sub_refl)
				(m #"ym_before S i ⊆ ym_before S i ∧ C ⊆ H → ym_action_ok z (ym_before S i) C → ym_action_ok z (ym_before S i) H" ym_action_ok_mono)
				(c #"ym_deps_ok D C S N → bytes_at S i y ∧ bytes_at S j z ∧ paLT i j → ym_ctrl y ⊆ ym_ctrl z" ym_ok_ctrl)
				(s2 #"ym_deps_ok D C S N ∧ ((range_class E ⊆ ym_loads S ∧ H ⊆ ym_loads S) ∧ C ⊆ H) → seq_of S N seq_univ ∧ (range_class E ⊆ ym_loads S ∧ H ⊆ ym_loads S)" (by taut s))
				(a2 #"ym_deps_ok D C S N ∧ ((range_class E ⊆ ym_loads S ∧ H ⊆ ym_loads S) ∧ C ⊆ H) → (bytes_at S i z → ym_action_ok z (ym_before S i) H)" (by taut a r m))
				(c2 #"ym_deps_ok D C S N ∧ ((range_class E ⊆ ym_loads S ∧ H ⊆ ym_loads S) ∧ C ⊆ H) → (bytes_at S i y ∧ bytes_at S j z ∧ paLT i j → ym_ctrl y ⊆ ym_ctrl z)" (by taut c))
				(!! ym_ok_of i j y z s2 a2 c2)))
		# The actions of 1 access: a sequence, all with the same kind and dependencies
		(theorem F ym_action_set ((L D A C class)) #"is_set (ym_action L D A C)" (proof (s #"is_set (pair L (pair D (pair A C)))" ym_pair_set) s))
		(theorem F ym_label_some ((T L O X D A C class) (z set) (bound r set)) #"z = ym_action (ym_label T L O X) D A C → ∃ r z = ym_action (pair T r) D A C"
			(proof
				(s #"is_set (pair L (pair O (pair X excl_no)))" ym_pair_set)
				(c #"q = pair L (pair O (pair X excl_no)) → ym_action (pair T q) D A C = ym_action (pair T (pair L (pair O (pair X excl_no)))) D A C" (by congr))
				(c2 #"q = pair L (pair O (pair X excl_no)) → ym_action (pair T q) D A C = ym_action (ym_label T L O X) D A C" c)
				(e #"z = ym_action (ym_label T L O X) D A C ∧ q = pair L (pair O (pair X excl_no)) → z = ym_action (pair T q) D A C" (mEqTrd anl (opsSym (Lsyl c2 anr))))
				(i #"z = ym_action (ym_label T L O X) D A C ∧ q = pair L (pair O (pair X excl_no)) → ∃ r z = ym_action (pair T r) D A C" (by exi e q))
				(!! opsUse q (La1i s) i)))
		(def F local ym_octets ((T P K O Y D A C class) (dummy i v b x set)) class
			#"relationClass i v (word_below K i ∧ ∃ b ∃ x (x = Y ∧ word_octet x i b ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) O b) D A C))")
		(theorem F ym_octets_raw ((T P K O D A C class) (y i v set) (bound b x set))
			#"bytes_at (ym_octets T P K O y D A C) i v ↔ word_below K i ∧ ∃ b ∃ x (x = y ∧ word_octet x i b ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) O b) D A C)"
			(proof
				(c #"j = i ∧ w = v → (word_below K j ∧ ∃ b ∃ x (x = y ∧ word_octet x j b ∧ w = ym_action (ym_label T (ym_octet (pAdd P j)) O b) D A C) ↔ word_below K i ∧ ∃ b ∃ x (x = y ∧ word_octet x i b ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) O b) D A C))" (by subst))
				(!! relationAt j w (exp (Lsyl c (anim (bi2i mSetEq) (bi2i mSetEq)))))))
		(theorem F ym_octets_at ((T P K O D A C class) (y i v set) (bound e set))
			#"bytes_at (ym_octets T P K O y D A C) i v ↔ word_below K i ∧ ∃ e (word_octet y i e ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) O e) D A C)"
			(proof
				(r #"bytes_at (ym_octets T P K O y D A C) i v ↔ word_below K i ∧ ∃ e ∃ x (x = y ∧ word_octet x i e ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) O e) D A C)" (!! ym_octets_raw e x))
				(c1 #"x = y → (word_octet x i e ↔ word_octet y i e)" (by subst))
				(f #"x = y ∧ word_octet x i e ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) O e) D A C → word_octet y i e ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) O e) D A C" (by taut c1))
				(f2 #"∃ x (x = y ∧ word_octet x i e ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) O e) D A C) → word_octet y i e ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) O e) D A C" (!! eex x f))
				(r0 #"y = y" mEqId)
				(g #"word_octet y i e ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) O e) D A C → y = y ∧ word_octet y i e ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) O e) D A C" (by taut r0))
				(g2 #"word_octet y i e ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) O e) D A C → ∃ x (x = y ∧ word_octet x i e ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) O e) D A C)" (by exi g y))
				(h #"∃ x (x = y ∧ word_octet x i e ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) O e) D A C) ↔ word_octet y i e ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) O e) D A C" (by taut f2 g2))
				(k #"∃ e ∃ x (x = y ∧ word_octet x i e ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) O e) D A C) ↔ ∃ e (word_octet y i e ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) O e) D A C)" (!! exeqi e h))
				(by taut r k)))
		(theorem F ym_octets_one ((T P K O D A C class) (y i v w set)) #"bytes_at (ym_octets T P K O y D A C) i v → bytes_at (ym_octets T P K O y D A C) i w → v =s w"
			(proof
				(a1 #"bytes_at (ym_octets T P K O y D A C) i v ↔ word_below K i ∧ ∃ e (word_octet y i e ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) O e) D A C)" (!! ym_octets_at e))
				(a2 #"bytes_at (ym_octets T P K O y D A C) i w ↔ word_below K i ∧ ∃ f (word_octet y i f ∧ w = ym_action (ym_label T (ym_octet (pAdd P i)) O f) D A C)" (!! ym_octets_at f))
				(u0 #"word_octet y j e ∧ word_octet y j f → e =s f" (!! xOctetOne j))
				(uc #"j = i → ((word_octet y j e ∧ word_octet y j f → e =s f) ↔ (word_octet y i e ∧ word_octet y i f → e =s f))" (by subst))
				(u1 #"j = i → (word_octet y i e ∧ word_octet y i f → e =s f)" (by taut u0 uc))
				(u #"word_octet y i e ∧ word_octet y i f → e =s f" (ax_mp set_is_set (!! eex j u1)))
				(m #"e = f ↔ e =s f" mSetEq)
				(c #"e = f → ym_action (ym_label T (ym_octet (pAdd P i)) O e) D A C = ym_action (ym_label T (ym_octet (pAdd P i)) O f) D A C" (by congr))
				(t #"v = ym_action (ym_label T (ym_octet (pAdd P i)) O e) D A C → ym_action (ym_label T (ym_octet (pAdd P i)) O e) D A C = ym_action (ym_label T (ym_octet (pAdd P i)) O f) D A C → w = ym_action (ym_label T (ym_octet (pAdd P i)) O f) D A C → v = w"
					(exp (exp (mEqTrd anll (mEqTrd anlr (opsSym anr))))))
				(n #"v = w ↔ v =s w" mSetEq)
				(k #"word_octet y i e ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) O e) D A C → (word_octet y i f ∧ w = ym_action (ym_label T (ym_octet (pAdd P i)) O f) D A C → v =s w)" (by taut u m c t n))
				(k2 #"word_octet y i e ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) O e) D A C → (∃ f (word_octet y i f ∧ w = ym_action (ym_label T (ym_octet (pAdd P i)) O f) D A C) → v =s w)" (!! opsElim f k))
				(k3 #"∃ e (word_octet y i e ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) O e) D A C) → (∃ f (word_octet y i f ∧ w = ym_action (ym_label T (ym_octet (pAdd P i)) O f) D A C) → v =s w)" (!! eex e k2))
				(by taut a1 a2 k3)))
		(theorem F ym_octets_some ((T P K O D A C class) (y i set) (bound v set)) #"pNat y → word_below K i → ∃ v bytes_at (ym_octets T P K O y D A C) i v"
			(proof
				(o0 #"finiteNat y ∧ finiteNat j → ∃ e word_octet y j e" (!! xOctet j e))
				(oc #"j = i → ((finiteNat y ∧ finiteNat j → ∃ e word_octet y j e) ↔ (finiteNat y ∧ finiteNat i → ∃ e word_octet y i e))" (by subst))
				(o1 #"j = i → (finiteNat y ∧ finiteNat i → ∃ e word_octet y i e)" (by taut o0 oc))
				(o #"finiteNat y ∧ finiteNat i → ∃ e word_octet y i e" (ax_mp set_is_set (!! eex j o1)))
				(fy #"pNat y → finiteNat y" lit_fin)
				(fi #"word_below K i → finiteNat i" anl)
				(a #"bytes_at (ym_octets T P K O y D A C) i w ↔ word_below K i ∧ ∃ f (word_octet y i f ∧ w = ym_action (ym_label T (ym_octet (pAdd P i)) O f) D A C)" (!! ym_octets_at f))
				(g #"(word_below K i ∧ word_octet y i e) ∧ w = ym_action (ym_label T (ym_octet (pAdd P i)) O e) D A C → word_octet y i e ∧ w = ym_action (ym_label T (ym_octet (pAdd P i)) O e) D A C" (by taut))
				(g2 #"(word_below K i ∧ word_octet y i e) ∧ w = ym_action (ym_label T (ym_octet (pAdd P i)) O e) D A C → ∃ f (word_octet y i f ∧ w = ym_action (ym_label T (ym_octet (pAdd P i)) O f) D A C)" (by exi g e))
				(g3 #"(word_below K i ∧ word_octet y i e) ∧ w = ym_action (ym_label T (ym_octet (pAdd P i)) O e) D A C → bytes_at (ym_octets T P K O y D A C) i w" (by taut g2 a))
				(g4 #"(word_below K i ∧ word_octet y i e) ∧ w = ym_action (ym_label T (ym_octet (pAdd P i)) O e) D A C → ∃ v bytes_at (ym_octets T P K O y D A C) i v" (by exi g3 w))
				(g5 #"word_below K i ∧ word_octet y i e → ∃ v bytes_at (ym_octets T P K O y D A C) i v" (!! opsUse w (La1i ym_action_set) g4))
				(g6 #"word_below K i → (∃ e word_octet y i e → ∃ v bytes_at (ym_octets T P K O y D A C) i v)" (!! opsElim e (exp g5)))
				(by taut o fy fi g6)))
		(theorem F ym_octets_seq ((T P K O D A C class) (y set)) #"pNat K ∧ pNat y → seq_of (ym_octets T P K O y D A C) K seq_univ"
			(proof
				(s0 #"t ∈_class relationClass i b (word_below K i ∧ ∃ g ∃ x (x = y ∧ word_octet x i g ∧ b = ym_action (ym_label T (ym_octet (pAdd P i)) O g) D A C)) → ∃ i ∃ b zOp i b t" (!! lit_relPairs i b))
				(s1 #"t ∈_class ym_octets T P K O y D A C → ∃ i ∃ b zOp i b t" s0)
				(s2 #"pNat K ∧ pNat y → ∀ t (t ∈_class ym_octets T P K O y D A C → ∃ i ∃ b zOp i b t)" (La1i (!! ax_gen t s1)))
				(o #"pNat y → word_below K i → ∃ b bytes_at (ym_octets T P K O y D A C) i b" (!! ym_octets_some b))
				(o1 #"pNat K ∧ pNat y → (word_below K i → ∃ b bytes_at (ym_octets T P K O y D A C) i b)" (by taut o))
				(o2 #"pNat K ∧ pNat y → ∀ i (word_below K i → ∃ b bytes_at (ym_octets T P K O y D A C) i b)" (!! iald i o1))
				(a #"bytes_at (ym_octets T P K O y D A C) i b ↔ word_below K i ∧ ∃ f (word_octet y i f ∧ b = ym_action (ym_label T (ym_octet (pAdd P i)) O f) D A C)" (!! ym_octets_at f))
				(v #"b ∈_class seq_univ" seq_univAt)
				(b1 #"pNat K ∧ pNat y → (bytes_at (ym_octets T P K O y D A C) i b → word_below K i ∧ b ∈_class seq_univ)" (by taut a v))
				(b2 #"pNat K ∧ pNat y → ∀ i ∀ b (bytes_at (ym_octets T P K O y D A C) i b → word_below K i ∧ b ∈_class seq_univ)" (!! iald i (!! iald b b1)))
				(u #"pNat K ∧ pNat y → (bytes_at (ym_octets T P K O y D A C) i b → bytes_at (ym_octets T P K O y D A C) i c → b =s c)" (La1i ym_octets_one))
				(u2 #"pNat K ∧ pNat y → ∀ i ∀ b ∀ c (bytes_at (ym_octets T P K O y D A C) i b → bytes_at (ym_octets T P K O y D A C) i c → b =s c)" (!! iald i (!! iald b (!! iald c u))))
				(e #"pNat K ∧ ∀ t (t ∈_class ym_octets T P K O y D A C → ∃ i ∃ b zOp i b t) ∧ ∀ i (word_below K i → ∃ b bytes_at (ym_octets T P K O y D A C) i b) ∧ ∀ i ∀ b (bytes_at (ym_octets T P K O y D A C) i b → word_below K i ∧ b ∈_class seq_univ) ∧ ∀ i ∀ b ∀ c (bytes_at (ym_octets T P K O y D A C) i b → bytes_at (ym_octets T P K O y D A C) i c → b =s c) → seq_of (ym_octets T P K O y D A C) K seq_univ" Lid)
				(by taut s2 o2 b2 u2 e)))
		# The sequence `W` of `M` actions of the kind `K`, which all have the dependencies `X`, `Q` and `C`
		(def F local ym_adds ((W M K X Q C class) (dummy i z r set)) wff
			#"seq_of W M seq_univ ∧ ∀ i ∀ z (bytes_at W i z → ∃ r z = ym_action (pair K r) X Q C)")
		(theorem F ym_adds_at ((W M K X Q C class) (i z set) (bound r set)) #"ym_adds W M K X Q C → seq_of W M seq_univ ∧ (bytes_at W i z → ∃ r z = ym_action (pair K r) X Q C)"
			(proof
				(h #"ym_adds W M K X Q C → seq_of W M seq_univ ∧ ∀ j ∀ y (bytes_at W j y → ∃ r y = ym_action (pair K r) X Q C)" Lid)
				(s #"ym_adds W M K X Q C → ∀ j ∀ y (bytes_at W j y → ∃ r y = ym_action (pair K r) X Q C)" (by taut h))
				(e #"ym_adds W M K X Q C → (bytes_at W i z → ∃ r z = ym_action (pair K r) X Q C)" (by inst s i z))
				(by taut h e)))
		(theorem F ym_adds_of ((bound i z r set) (G wff) (W M K X Q C class) (s #"G → seq_of W M seq_univ") (a #"G → (bytes_at W i z → ∃ r z = ym_action (pair K r) X Q C)"))
			#"G → ym_adds W M K X Q C"
			(proof
				(b #"G → ∀ i ∀ z (bytes_at W i z → ∃ r z = ym_action (pair K r) X Q C)" (!! iald i (!! iald z a)))
				(e #"seq_of W M seq_univ ∧ ∀ i ∀ z (bytes_at W i z → ∃ r z = ym_action (pair K r) X Q C) → ym_adds W M K X Q C" Lid)
				(by taut s b e)))
		(theorem F ym_adds_octets ((T P K O X Q C class) (y set)) #"pNat K ∧ pNat y → ym_adds (ym_octets T P K O y X Q C) K T X Q C"
			(proof
				(s #"pNat K ∧ pNat y → seq_of (ym_octets T P K O y X Q C) K seq_univ" ym_octets_seq)
				(a #"bytes_at (ym_octets T P K O y X Q C) i z ↔ word_below K i ∧ ∃ f (word_octet y i f ∧ z = ym_action (ym_label T (ym_octet (pAdd P i)) O f) X Q C)" (!! ym_octets_at f))
				(l #"z = ym_action (ym_label T (ym_octet (pAdd P i)) O f) X Q C → ∃ r z = ym_action (pair T r) X Q C" (!! ym_label_some r))
				(m #"word_octet y i f ∧ z = ym_action (ym_label T (ym_octet (pAdd P i)) O f) X Q C → ∃ r z = ym_action (pair T r) X Q C" (by taut l))
				(n #"∃ f (word_octet y i f ∧ z = ym_action (ym_label T (ym_octet (pAdd P i)) O f) X Q C) → ∃ r z = ym_action (pair T r) X Q C" (!! eex f m))
				(b #"pNat K ∧ pNat y → (bytes_at (ym_octets T P K O y X Q C) i z → ∃ r z = ym_action (pair T r) X Q C)" (by taut a n))
				(!! ym_adds_of i z r s b)))
		(theorem F ym_adds_one ((T L O Y X Q C class)) #"ym_adds (bytes_one (ym_action (ym_label T L O Y) X Q C)) u1 T X Q C"
			(proof
				(w #"v ∈_class seq_univ → seq_of (bytes_one v) (ms mz) seq_univ" seq_oneSeq)
				(o #"ms mz = u1" (Tsuceq (Teqcom (Tadd01 pZeroNat))))
				(o2 #"v = ym_action (ym_label T L O Y) X Q C → ms mz = u1" (La1i o))
				(c #"v = ym_action (ym_label T L O Y) X Q C → (seq_of (bytes_one v) (ms mz) seq_univ ↔ seq_of (bytes_one (ym_action (ym_label T L O Y) X Q C)) u1 seq_univ)" (by congr))
				(u #"v ∈_class seq_univ" seq_univAt)
				(s0 #"v = ym_action (ym_label T L O Y) X Q C → seq_of (bytes_one (ym_action (ym_label T L O Y) X Q C)) u1 seq_univ" (by taut w c u))
				(s #"T. → seq_of (bytes_one (ym_action (ym_label T L O Y) X Q C)) u1 seq_univ" (La1i (ax_mp ym_action_set (!! eex v s0))))
				(a #"bytes_at (bytes_one (ym_action (ym_label T L O Y) X Q C)) i z ↔ i = mz ∧ z = ym_action (ym_label T L O Y) X Q C" bytes_oneAt)
				(l #"z = ym_action (ym_label T L O Y) X Q C → ∃ r z = ym_action (pair T r) X Q C" (!! ym_label_some r))
				(b #"T. → (bytes_at (bytes_one (ym_action (ym_label T L O Y) X Q C)) i z → ∃ r z = ym_action (pair T r) X Q C)" (by taut a l))
				(ax_mp tru (!! ym_adds_of i z r s b))))
		(theorem F ym_adds_actions ((T P K O X Q C W N class) (y set)) #"ym_actions T P K O y X Q C W N → pNat K ∧ pNat y → ym_adds W N T X Q C"
			(proof
				(h #"ym_actions T P K O y X Q C W N → (O = ord_na ∧ N = K ∧ W = ym_octets T P K O y X Q C) ∨ (¬ O = ord_na ∧ N = u1 ∧ W = bytes_one (ym_action (ym_label T (ym_word P K) O y) X Q C))" Lid)
				(c1 #"N = K ∧ W = ym_octets T P K O y X Q C → (ym_adds W N T X Q C ↔ ym_adds (ym_octets T P K O y X Q C) K T X Q C)" (by congr))
				(c2 #"N = u1 ∧ W = bytes_one (ym_action (ym_label T (ym_word P K) O y) X Q C) → (ym_adds W N T X Q C ↔ ym_adds (bytes_one (ym_action (ym_label T (ym_word P K) O y) X Q C)) u1 T X Q C)" (by congr))
				(a1 #"pNat K ∧ pNat y → ym_adds (ym_octets T P K O y X Q C) K T X Q C" ym_adds_octets)
				(a2 #"ym_adds (bytes_one (ym_action (ym_label T (ym_word P K) O y) X Q C)) u1 T X Q C" ym_adds_one)
				(by taut h c1 c2 a1 a2)))
		# The loads of a thread, with the actions `W` after the `N` that it has
		(theorem F ym_loads_at ((T class) (i set) (bound z set)) #"i ∈ ym_loads T ↔ ∃ z (bytes_at T i z ∧ ym_of_kind z kind_read)"
			(proof (c #"j = i → (∃ z (bytes_at T j z ∧ ym_of_kind z kind_read) ↔ ∃ z (bytes_at T i z ∧ ym_of_kind z kind_read))" (by subst)) (!! in_abs j c)))
		(theorem F ym_before_at ((T I class) (i set)) #"i ∈ ym_before T I ↔ i ∈ ym_loads T ∧ paLT i I"
			(proof (c #"j = i → (j ∈ ym_loads T ∧ paLT j I ↔ i ∈ ym_loads T ∧ paLT i I)" (by congr)) (!! in_abs j c)))
		(theorem F ym_loads_cat ((S N W class)) #"ym_loads S ⊆ ym_loads (bytes_cat S N W)"
			(proof
				(a #"i ∈ ym_loads S ↔ ∃ z (bytes_at S i z ∧ ym_of_kind z kind_read)" (!! ym_loads_at z))
				(b #"i ∈ ym_loads (bytes_cat S N W) ↔ ∃ z (bytes_at (bytes_cat S N W) i z ∧ ym_of_kind z kind_read)" (!! ym_loads_at z))
				(l #"bytes_at S i z → bytes_at (bytes_cat S N W) i z" bytes_catL)
				(m #"bytes_at S i z ∧ ym_of_kind z kind_read → bytes_at (bytes_cat S N W) i z ∧ ym_of_kind z kind_read" (by taut l))
				(n #"∃ z (bytes_at S i z ∧ ym_of_kind z kind_read) → ∃ z (bytes_at (bytes_cat S N W) i z ∧ ym_of_kind z kind_read)" (!! eximi z m))
				(k #"i ∈ ym_loads S → i ∈ ym_loads (bytes_cat S N W)" (by taut a b n))
				(!! ax_gen i k)))
		(theorem F ym_before_cat ((S N W I class)) #"ym_before S I ⊆ ym_before (bytes_cat S N W) I"
			(proof
				(a #"i ∈ ym_before S I ↔ i ∈ ym_loads S ∧ paLT i I" ym_before_at)
				(b #"i ∈ ym_before (bytes_cat S N W) I ↔ i ∈ ym_loads (bytes_cat S N W) ∧ paLT i I" ym_before_at)
				(l #"ym_loads S ⊆ ym_loads (bytes_cat S N W) → i ∈ ym_loads S → i ∈ ym_loads (bytes_cat S N W)" sub_mem)
				(m #"ym_loads S ⊆ ym_loads (bytes_cat S N W)" ym_loads_cat)
				(k #"i ∈ ym_before S I → i ∈ ym_before (bytes_cat S N W) I" (by taut a b l m))
				(!! ax_gen i k)))
		(theorem F ym_before_new ((S N W M class) (i j z set))
			#"(seq_of S N seq_univ ∧ seq_of W M seq_univ) ∧ (bytes_at W j z ∧ pAdd N j = i) → ym_loads S ⊆ ym_before (bytes_cat S N W) i"
			(proof
				(a #"p ∈ ym_loads S ↔ ∃ y (bytes_at S p y ∧ ym_of_kind y kind_read)" (!! ym_loads_at y))
				(b #"p ∈ ym_before (bytes_cat S N W) i ↔ p ∈ ym_loads (bytes_cat S N W) ∧ paLT p i" ym_before_at)
				(l #"ym_loads S ⊆ ym_loads (bytes_cat S N W) → p ∈ ym_loads S → p ∈ ym_loads (bytes_cat S N W)" sub_mem)
				(m #"ym_loads S ⊆ ym_loads (bytes_cat S N W)" ym_loads_cat)
				(o1 #"seq_of S N seq_univ → bytes_at S p y → word_below N p ∧ y ∈_class seq_univ" seq_bound)
				(o2 #"seq_of W M seq_univ → bytes_at W j z → word_below M j ∧ z ∈_class seq_univ" seq_bound)
				(q1 #"word_below N p → pNat p" (word_belowNat Lid))
				(q2 #"word_below M j → pNat j" (word_belowNat Lid))
				(q3 #"word_below N p → paLT p N" anr)
				(t #"(pNat j ∧ pNat p) ∧ paLT p N → paLT p (pAdd N j)" (bytes_catBoundA anll anlr anr))
				(c #"pAdd N j = i → (paLT p (pAdd N j) ↔ paLT p i)" ordLtCongR)
				(e #"bytes_at S p y ∧ ym_of_kind y kind_read → ((seq_of S N seq_univ ∧ seq_of W M seq_univ) ∧ (bytes_at W j z ∧ pAdd N j = i) → paLT p i)" (by taut o1 o2 q1 q2 q3 t c))
				(f #"∃ y (bytes_at S p y ∧ ym_of_kind y kind_read) → ((seq_of S N seq_univ ∧ seq_of W M seq_univ) ∧ (bytes_at W j z ∧ pAdd N j = i) → paLT p i)" (!! eex y e))
				(k #"(seq_of S N seq_univ ∧ seq_of W M seq_univ) ∧ (bytes_at W j z ∧ pAdd N j = i) → (p ∈ ym_loads S → p ∈ ym_before (bytes_cat S N W) i)" (by taut a b l m f))
				(!! iald p k)))
		(theorem F ym_new_loads ((S N W M class) (x q c set)) #"ym_adds W M kind_read x q c → ym_new N M ⊆ ym_loads (bytes_cat S N W)"
			(proof
				(nc #"p = i → (∃ j (word_below M j ∧ p = pAdd N j) ↔ ∃ j (word_below M j ∧ i = pAdd N j))" (by subst))
				(a #"i ∈ ym_new N M ↔ ∃ j (word_below M j ∧ i = pAdd N j)" (!! in_abs p nc))
				(b #"i ∈ ym_loads (bytes_cat S N W) ↔ ∃ z (bytes_at (bytes_cat S N W) i z ∧ ym_of_kind z kind_read)" (!! ym_loads_at z))
				(d #"ym_adds W M kind_read x q c → seq_of W M seq_univ ∧ (bytes_at W j z → ∃ r z = ym_action (pair kind_read r) x q c)" (!! ym_adds_at r))
				(t #"seq_of W M seq_univ → word_below M j → ∃ z bytes_at W j z" (!! seq_total z))
				(f0 #"z = ym_action (pair kind_read r) x q c → z = ym_action (pair kind_read r) x q c" Lid)
				(f1 #"z = ym_action (pair kind_read r) x q c → ym_of_kind z kind_read" (by exi f0 r x q c))
				(f #"∃ r z = ym_action (pair kind_read r) x q c → ym_of_kind z kind_read" (!! eex r f1))
				(g #"bytes_at W j z → pAdd N j = i → bytes_at (bytes_cat S N W) i z" bytes_catAtR)
				(s #"i = pAdd N j → pAdd N j = i" Teqcom)
				(l #"(ym_adds W M kind_read x q c ∧ i = pAdd N j) ∧ bytes_at W j z → bytes_at (bytes_cat S N W) i z ∧ ym_of_kind z kind_read" (by taut d f g s))
				(m #"(ym_adds W M kind_read x q c ∧ i = pAdd N j) ∧ bytes_at W j z → ∃ y (bytes_at (bytes_cat S N W) i y ∧ ym_of_kind y kind_read)" (by exi l z))
				(n #"ym_adds W M kind_read x q c ∧ i = pAdd N j → (∃ z bytes_at W j z → i ∈ ym_loads (bytes_cat S N W))" (!! opsElim z (exp (Lsyl (bi2i (!! ym_loads_at y)) m))))
				(d2 #"ym_adds W M kind_read x q c → seq_of W M seq_univ" (by taut d))
				(u #"ym_adds W M kind_read x q c → (word_below M j ∧ i = pAdd N j → i ∈ ym_loads (bytes_cat S N W))" (by taut d2 t n))
				(v #"ym_adds W M kind_read x q c → (∃ j (word_below M j ∧ i = pAdd N j) → i ∈ ym_loads (bytes_cat S N W))" (!! opsElim j u))
				(k #"ym_adds W M kind_read x q c → (i ∈ ym_new N M → i ∈ ym_loads (bytes_cat S N W))" (by taut a v))
				(!! iald i k)))
		# What the being there of an action depends on
		(theorem F ym_action_ctrl ((L D A C class) (l x q y set) (h #"is_set C")) #"ym_action L D A C = ym_action l x q y → C = y"
			(proof
				(d #"ym_action L D A C = ym_action l x q y → pair L (pair D (pair A C)) = pair l (pair x (pair q y))" Lid)
				(p0 #"pair L (pair D (pair A C)) = pair l (pair x (pair q y)) → L = l ∧ pair D (pair A C) = pair x (pair q y)" (ym_pair_sets ym_pair_set ym_pair_set))
				(p1 #"pair D (pair A C) = pair x (pair q y) → D = x ∧ pair A C = pair q y" (ym_pair_sets ym_pair_set ym_pair_set))
				(p2 #"pair A C = pair q y → A = q ∧ C = y" (ym_pair_sets h set_is_set))
				(by taut d p0 p1 p2)))
		(theorem F ym_ctrl_is ((z l x q y set)) #"z = ym_action l x q y → ym_ctrl z = y"
			(proof
				(c #"i = j → (∃ m ∃ p ∃ r ∃ w (z = ym_action m p r w ∧ i ∈ w) ↔ ∃ m ∃ p ∃ r ∃ w (z = ym_action m p r w ∧ j ∈ w))" (by congr))
				(a #"j ∈ ym_ctrl z ↔ ∃ m ∃ p ∃ r ∃ w (z = ym_action m p r w ∧ j ∈ w)" (!! in_abs i c))
				(t #"z = ym_action l x q y → z = ym_action m p r w → ym_action l x q y = ym_action m p r w" Teqtr3)
				(n #"ym_action l x q y = ym_action m p r w → y = w" (ym_action_ctrl set_is_set))
				(e #"y = w → (j ∈ y ↔ j ∈ w)" (by congr))
				(f #"z = ym_action l x q y → (z = ym_action m p r w ∧ j ∈ w → j ∈ y)" (by taut t n e))
				(g #"z = ym_action l x q y → (∃ m ∃ p ∃ r ∃ w (z = ym_action m p r w ∧ j ∈ w) → j ∈ y)" (!! opsElim m (!! opsElim p (!! opsElim r (!! opsElim w f)))))
				(b0 #"z = ym_action l x q y ∧ j ∈ y → z = ym_action l x q y ∧ j ∈ y" Lid)
				(b #"z = ym_action l x q y ∧ j ∈ y → ∃ m ∃ p ∃ r ∃ w (z = ym_action m p r w ∧ j ∈ w)" (by exi b0 l x q y))
				(k #"z = ym_action l x q y → (j ∈ ym_ctrl z ↔ j ∈ y)" (by taut a g b))
				(!! eq_of_mem j k)))
		(theorem F ym_ctrl_label ((L class) (z x q y set)) #"z = ym_action L x q y → is_set L → ym_ctrl z = y"
			(proof
				(c #"l = L → ym_action l x q y = ym_action L x q y" (by congr))
				(t #"z = ym_action L x q y → ym_action l x q y = ym_action L x q y → z = ym_action l x q y" (exp (mEqTrd anl (opsSym anr))))
				(i #"z = ym_action l x q y → ym_ctrl z = y" ym_ctrl_is)
				(k #"l = L → (z = ym_action L x q y → ym_ctrl z = y)" (by taut c t i))
				(s #"is_set L → (z = ym_action L x q y → ym_ctrl z = y)" (!! eex l k))
				(by taut s)))
		(theorem F ym_ctrl_adds ((W M K class) (x q c i z set)) #"ym_adds W M K x q c → bytes_at W i z → ym_ctrl z = c"
			(proof
				(d #"ym_adds W M K x q c → seq_of W M seq_univ ∧ (bytes_at W i z → ∃ r z = ym_action (pair K r) x q c)" (!! ym_adds_at r))
				(l #"z = ym_action (pair K r) x q c → is_set (pair K r) → ym_ctrl z = c" ym_ctrl_label)
				(s #"is_set (pair K r)" ym_pair_set)
				(m #"z = ym_action (pair K r) x q c → ym_ctrl z = c" (by taut l s))
				(n #"∃ r z = ym_action (pair K r) x q c → ym_ctrl z = c" (!! eex r m))
				(by taut d n)))
		(theorem F ym_ctrl_ok ((B C class) (z set)) #"ym_action_ok z B C → ym_ctrl z ⊆ C"
			(proof
				(l #"z = ym_action (pair k m) x q y → is_set (pair k m) → ym_ctrl z = y" ym_ctrl_label)
				(s #"is_set (pair k m)" ym_pair_set)
				(e #"y ⊆ C → ym_ctrl z = y → ym_ctrl z ⊆ C" ym_sub_eq)
				(f #"z = ym_action (pair k m) x q y ∧ ((k = kind_read ∧ x = empty_class) ∨ k = kind_write) ∧ ((x ⊆ B ∧ q ⊆ B) ∧ (y ⊆ B ∧ y ⊆ C)) → ym_ctrl z ⊆ C" (by taut l s e))
				(!! eex k (!! eex m (!! eex x (!! eex q (!! eex y f)))))))
		# A step that adds the actions of 1 access
		(theorem F ym_new_late ((S N W M class) (i j p y z set))
			#"(seq_of S N seq_univ ∧ seq_of W M seq_univ) ∧ (bytes_at W p y ∧ pAdd N p = i) → bytes_at S j z → ¬ paLT i j"
			(proof
				(o1 #"seq_of S N seq_univ → bytes_at S j z → word_below N j ∧ z ∈_class seq_univ" seq_bound)
				(o2 #"seq_of W M seq_univ → bytes_at W p y → word_below M p ∧ y ∈_class seq_univ" seq_bound)
				(q1 #"seq_of S N seq_univ → pNat N" seq_nat)
				(q2 #"word_below M p → pNat p" (word_belowNat Lid))
				(q3 #"word_below N j → paLT j N" anr)
				(f #"(pNat N ∧ pNat p) ∧ pAdd N p = i → pNat i" (Lsyl indNatCv (bytes_catFin (sylc pAddNat anll anlr) anr)))
				(t #"pNat i → paLT i j → paLT j N → paLT i N" ordTrans)
				(u #"((pNat i ∧ pNat p) ∧ paLT i N) ∧ pAdd N p = i → ¬ paLT i j" (word_noUp an3l anllr anlr anr))
				(by taut o1 o2 q1 q2 q3 f t u)))
		(theorem F ym_append ((D S N W M E class) (k x q c set))
			#"(ym_deps_ok D c S N ∧ ym_adds W M k x q c) ∧ (((k = kind_read ∧ x = empty_class) ∨ k = kind_write) ∧ ((x ⊆ range_class D ∧ q ⊆ range_class D) ∧ range_class E ⊆ ym_loads (bytes_cat S N W))) → ym_deps_ok E c (bytes_cat S N W) (pAdd N M)"
			(proof
				(s1 #"ym_deps_ok D c S N → seq_of S N seq_univ ∧ (range_class D ⊆ ym_loads S ∧ c ⊆ ym_loads S)" ym_ok_seq)
				(s2 #"ym_adds W M k x q c → seq_of W M seq_univ ∧ (bytes_at W j z → ∃ r z = ym_action (pair k r) x q c)" (!! ym_adds_at r))
				(s3 #"seq_of S N seq_univ → seq_of W M seq_univ → seq_of (bytes_cat S N W) (pAdd N M) seq_univ" seq_catSeq)
				(lc #"ym_loads S ⊆ ym_loads (bytes_cat S N W)" ym_loads_cat)
				(lt #"c ⊆ ym_loads S ∧ ym_loads S ⊆ ym_loads (bytes_cat S N W) → c ⊆ ym_loads (bytes_cat S N W)" sub_trans)
				(s #"(ym_deps_ok D c S N ∧ ym_adds W M k x q c) ∧ (((k = kind_read ∧ x = empty_class) ∨ k = kind_write) ∧ ((x ⊆ range_class D ∧ q ⊆ range_class D) ∧ range_class E ⊆ ym_loads (bytes_cat S N W))) → seq_of (bytes_cat S N W) (pAdd N M) seq_univ ∧ (range_class E ⊆ ym_loads (bytes_cat S N W) ∧ c ⊆ ym_loads (bytes_cat S N W))" (by taut s1 s2 s3 lc lt))
				(sp #"bytes_at (bytes_cat S N W) i z ↔ bytes_at S i z ∨ ∃ j (bytes_at W j z ∧ pAdd N j = i)" (!! bytes_catAt j))
				(a1 #"ym_deps_ok D c S N → bytes_at S i z → ym_action_ok z (ym_before S i) c" ym_ok_action)
				(a2 #"ym_before S i ⊆ ym_before (bytes_cat S N W) i" ym_before_cat)
				(a3 #"c ⊆ c" sub_refl)
				(a4 #"ym_before S i ⊆ ym_before (bytes_cat S N W) i ∧ c ⊆ c → ym_action_ok z (ym_before S i) c → ym_action_ok z (ym_before (bytes_cat S N W) i) c" ym_action_ok_mono)
				(b1 #"(seq_of S N seq_univ ∧ seq_of W M seq_univ) ∧ (bytes_at W j z ∧ pAdd N j = i) → ym_loads S ⊆ ym_before (bytes_cat S N W) i" ym_before_new)
				(b2 #"x ⊆ range_class D ∧ range_class D ⊆ ym_loads S → x ⊆ ym_loads S" sub_trans)
				(b3 #"q ⊆ range_class D ∧ range_class D ⊆ ym_loads S → q ⊆ ym_loads S" sub_trans)
				(b4 #"x ⊆ ym_loads S ∧ ym_loads S ⊆ ym_before (bytes_cat S N W) i → x ⊆ ym_before (bytes_cat S N W) i" sub_trans)
				(b5 #"q ⊆ ym_loads S ∧ ym_loads S ⊆ ym_before (bytes_cat S N W) i → q ⊆ ym_before (bytes_cat S N W) i" sub_trans)
				(b6 #"c ⊆ ym_loads S ∧ ym_loads S ⊆ ym_before (bytes_cat S N W) i → c ⊆ ym_before (bytes_cat S N W) i" sub_trans)
				(b7 #"(((k = kind_read ∧ x = empty_class) ∨ k = kind_write) ∧ ((x ⊆ ym_before (bytes_cat S N W) i ∧ q ⊆ ym_before (bytes_cat S N W) i) ∧ c ⊆ ym_before (bytes_cat S N W) i)) ∧ z = ym_action (pair k r) x q c → z = ym_action (pair k r) x q c ∧ ((k = kind_read ∧ x = empty_class) ∨ k = kind_write) ∧ ((x ⊆ ym_before (bytes_cat S N W) i ∧ q ⊆ ym_before (bytes_cat S N W) i) ∧ (c ⊆ ym_before (bytes_cat S N W) i ∧ c ⊆ c))" (by taut a3))
				(b8 #"(((k = kind_read ∧ x = empty_class) ∨ k = kind_write) ∧ ((x ⊆ ym_before (bytes_cat S N W) i ∧ q ⊆ ym_before (bytes_cat S N W) i) ∧ c ⊆ ym_before (bytes_cat S N W) i)) ∧ z = ym_action (pair k r) x q c → ym_action_ok z (ym_before (bytes_cat S N W) i) c" (by exi b7 k r x q c))
				(b9 #"((k = kind_read ∧ x = empty_class) ∨ k = kind_write) ∧ ((x ⊆ ym_before (bytes_cat S N W) i ∧ q ⊆ ym_before (bytes_cat S N W) i) ∧ c ⊆ ym_before (bytes_cat S N W) i) → (∃ r z = ym_action (pair k r) x q c → ym_action_ok z (ym_before (bytes_cat S N W) i) c)" (!! opsElim r (exp b8)))
				(b #"(ym_deps_ok D c S N ∧ ym_adds W M k x q c) ∧ (((k = kind_read ∧ x = empty_class) ∨ k = kind_write) ∧ ((x ⊆ range_class D ∧ q ⊆ range_class D) ∧ range_class E ⊆ ym_loads (bytes_cat S N W))) → (bytes_at W j z ∧ pAdd N j = i → ym_action_ok z (ym_before (bytes_cat S N W) i) c)" (by taut s1 s2 b1 b2 b3 b4 b5 b6 b9))
				(bb #"(ym_deps_ok D c S N ∧ ym_adds W M k x q c) ∧ (((k = kind_read ∧ x = empty_class) ∨ k = kind_write) ∧ ((x ⊆ range_class D ∧ q ⊆ range_class D) ∧ range_class E ⊆ ym_loads (bytes_cat S N W))) → (∃ j (bytes_at W j z ∧ pAdd N j = i) → ym_action_ok z (ym_before (bytes_cat S N W) i) c)" (!! opsElim j b))
				(a #"(ym_deps_ok D c S N ∧ ym_adds W M k x q c) ∧ (((k = kind_read ∧ x = empty_class) ∨ k = kind_write) ∧ ((x ⊆ range_class D ∧ q ⊆ range_class D) ∧ range_class E ⊆ ym_loads (bytes_cat S N W))) → (bytes_at (bytes_cat S N W) i z → ym_action_ok z (ym_before (bytes_cat S N W) i) c)" (by taut sp a1 a2 a3 a4 bb))
				(sy #"bytes_at (bytes_cat S N W) i y ↔ bytes_at S i y ∨ ∃ p (bytes_at W p y ∧ pAdd N p = i)" (!! bytes_catAt p))
				(sz #"bytes_at (bytes_cat S N W) j z ↔ bytes_at S j z ∨ ∃ p (bytes_at W p z ∧ pAdd N p = j)" (!! bytes_catAt p))
				(y1 #"ym_deps_ok D c S N → bytes_at S i y → ym_action_ok y (ym_before S i) c" ym_ok_action)
				(y2 #"ym_action_ok y (ym_before S i) c → ym_ctrl y ⊆ c" ym_ctrl_ok)
				(y3 #"ym_adds W M k x q c → bytes_at W p y → ym_ctrl y = c" ym_ctrl_adds)
				(y4 #"ym_ctrl y = c → ym_ctrl y ⊆ c" sub_of_eq)
				(y5 #"ym_adds W M k x q c → (bytes_at W p y ∧ pAdd N p = i → ym_ctrl y ⊆ c)" (by taut y3 y4))
				(y6 #"ym_adds W M k x q c → (∃ p (bytes_at W p y ∧ pAdd N p = i) → ym_ctrl y ⊆ c)" (!! opsElim p y5))
				(ay #"ym_deps_ok D c S N ∧ ym_adds W M k x q c → (bytes_at (bytes_cat S N W) i y → ym_ctrl y ⊆ c)" (by taut sy y1 y2 y6))
				(o #"ym_deps_ok D c S N → bytes_at S i y ∧ bytes_at S j z ∧ paLT i j → ym_ctrl y ⊆ ym_ctrl z" ym_ok_ctrl)
				(n0 #"ym_adds W M k x q c → bytes_at W p z → ym_ctrl z = c" ym_ctrl_adds)
				(n1 #"ym_adds W M k x q c → (bytes_at W p z ∧ pAdd N p = j → ym_ctrl z = c)" (by taut n0))
				(n2 #"ym_adds W M k x q c → (∃ p (bytes_at W p z ∧ pAdd N p = j) → ym_ctrl z = c)" (!! opsElim p n1))
				(n3 #"ym_ctrl z = c → (ym_ctrl y ⊆ ym_ctrl z ↔ ym_ctrl y ⊆ c)" (by congr))
				(r0 #"(seq_of S N seq_univ ∧ seq_of W M seq_univ) ∧ (bytes_at W p y ∧ pAdd N p = i) → bytes_at S j z → ¬ paLT i j" ym_new_late)
				(r1 #"seq_of S N seq_univ ∧ seq_of W M seq_univ → (bytes_at W p y ∧ pAdd N p = i → bytes_at S j z → ¬ paLT i j)" (by taut r0))
				(r2 #"seq_of S N seq_univ ∧ seq_of W M seq_univ → (∃ p (bytes_at W p y ∧ pAdd N p = i) → bytes_at S j z → ¬ paLT i j)" (!! opsElim p r1))
				(s4 #"ym_adds W M k x q c → seq_of W M seq_univ" (by taut s2))
				(d #"(ym_deps_ok D c S N ∧ ym_adds W M k x q c) ∧ (((k = kind_read ∧ x = empty_class) ∨ k = kind_write) ∧ ((x ⊆ range_class D ∧ q ⊆ range_class D) ∧ range_class E ⊆ ym_loads (bytes_cat S N W))) → (bytes_at (bytes_cat S N W) i y ∧ bytes_at (bytes_cat S N W) j z ∧ paLT i j → ym_ctrl y ⊆ ym_ctrl z)" (by taut s1 s4 sy sz ay o n2 n3 r2))
				(!! ym_ok_of i j y z s a d)))
		(theorem F ym_append_sets ((D S N W M E K X Q class) (c set) (hk #"is_set K") (hx #"is_set X") (hq #"is_set Q"))
			#"(ym_deps_ok D c S N ∧ ym_adds W M K X Q c) ∧ (((K = kind_read ∧ X = empty_class) ∨ K = kind_write) ∧ ((X ⊆ range_class D ∧ Q ⊆ range_class D) ∧ range_class E ⊆ ym_loads (bytes_cat S N W))) → ym_deps_ok E c (bytes_cat S N W) (pAdd N M)"
			(proof
				(a #"(ym_deps_ok D c S N ∧ ym_adds W M k x q c) ∧ (((k = kind_read ∧ x = empty_class) ∨ k = kind_write) ∧ ((x ⊆ range_class D ∧ q ⊆ range_class D) ∧ range_class E ⊆ ym_loads (bytes_cat S N W))) → ym_deps_ok E c (bytes_cat S N W) (pAdd N M)" ym_append)
				(e #"(k = K ∧ x = X) ∧ q = Q → ((ym_deps_ok D c S N ∧ ym_adds W M k x q c) ∧ (((k = kind_read ∧ x = empty_class) ∨ k = kind_write) ∧ ((x ⊆ range_class D ∧ q ⊆ range_class D) ∧ range_class E ⊆ ym_loads (bytes_cat S N W))) ↔ (ym_deps_ok D c S N ∧ ym_adds W M K X Q c) ∧ (((K = kind_read ∧ X = empty_class) ∨ K = kind_write) ∧ ((X ⊆ range_class D ∧ Q ⊆ range_class D) ∧ range_class E ⊆ ym_loads (bytes_cat S N W))))" (by congr))
				(f #"(k = K ∧ x = X) ∧ q = Q → ((ym_deps_ok D c S N ∧ ym_adds W M K X Q c) ∧ (((K = kind_read ∧ X = empty_class) ∨ K = kind_write) ∧ ((X ⊆ range_class D ∧ Q ⊆ range_class D) ∧ range_class E ⊆ ym_loads (bytes_cat S N W))) → ym_deps_ok E c (bytes_cat S N W) (pAdd N M))" (by taut a e))
				(ax_mp hk (!! eex k (!! opsUse x (La1i hx) (!! opsUse q (La1i hq) f))))))
		(theorem F ym_new_sets ((S N W M X Q class) (c set) (hx #"is_set X") (hq #"is_set Q")) #"ym_adds W M kind_read X Q c → ym_new N M ⊆ ym_loads (bytes_cat S N W)"
			(proof
				(a #"ym_adds W M kind_read x q c → ym_new N M ⊆ ym_loads (bytes_cat S N W)" ym_new_loads)
				(e #"x = X ∧ q = Q → (ym_adds W M kind_read x q c ↔ ym_adds W M kind_read X Q c)" (by congr))
				(f #"x = X ∧ q = Q → (ym_adds W M kind_read X Q c → ym_new N M ⊆ ym_loads (bytes_cat S N W))" (by taut a e))
				(ax_mp hx (!! eex x (!! opsUse q (La1i hq) f)))))
		# The kinds of steps
		(theorem F ym_size_nat ((K class)) #"ym_size K → pNat K"
			(proof
				(c1 #"K = u1 → (pNat K ↔ pNat u1)" (by congr))
				(c2 #"K = u2 → (pNat K ↔ pNat u2)" (by congr))
				(c4 #"K = u4 → (pNat K ↔ pNat u4)" (by congr))
				(c8 #"K = u8 → (pNat K ↔ pNat u8)" (by congr))
				(n1 #"pNat u1" tu1)
				(n2 #"pNat u2" tu2)
				(n4 #"pNat u4" tu4)
				(n8 #"pNat u8" tu8)
				(by taut (ym_size K) c1 c2 c4 c8 n1 n2 n4 n8)))
		(theorem F ym_access_nat ((P K L O class)) #"ym_access P K L O → pNat K"
			(proof
				(h #"ym_access P K L O → (ym_size K ∧ ym_size L) ∧ (¬ O = ord_na → L = K) ∧ ∃ n (finiteNat n ∧ P = pMul L n) ∧ ¬ paLT word_mod64 (pAdd P K)" Lid)
				(s #"ym_size K → pNat K" ym_size_nat)
				(by taut h s)))
		(theorem F ym_read_set () #"is_set kind_read" (proof (s #"xSet mz" (xSetN pZeroNat)) s))
		(theorem F ym_write_set () #"is_set kind_write" (proof (s #"xSet (ms mz)" (xSetN (pSuccNat pZeroNat))) s))
		(theorem F ym_let_quiet ((R G E class) (u d c t n x j set)) #"ym_deps_ok d c t n → R ⊆ range_class d ∧ u = ym_state G (ym_deps_set d x R) c E t n j → ym_inv u"
			(proof
				(s #"ym_deps_ok d c t n → seq_of t n seq_univ ∧ (range_class d ⊆ ym_loads t ∧ c ⊆ ym_loads t)" ym_ok_seq)
				(r #"R ⊆ range_class d ∧ range_class d ⊆ ym_loads t → R ⊆ ym_loads t" sub_trans)
				(m #"range_class d ⊆ ym_loads t ∧ R ⊆ ym_loads t → range_class (ym_deps_set d x R) ⊆ ym_loads t" ym_set_range)
				(c0 #"c ⊆ c" sub_refl)
				(q #"ym_deps_ok d c t n ∧ ((range_class (ym_deps_set d x R) ⊆ ym_loads t ∧ c ⊆ ym_loads t) ∧ c ⊆ c) → ym_deps_ok (ym_deps_set d x R) c t n" ym_quiet)
				(i #"ym_deps_ok (ym_deps_set d x R) c t n ∧ u = ym_state G (ym_deps_set d x R) c E t n j → ym_inv u" (ym_inv_of set_is_set))
				(by taut s r m c0 q i)))
		(theorem F ym_let_load ((G class) (u d c e t n x j a p k o y w m l set))
			#"ym_deps_ok d c t n → ym_access p k l o → yb_bits (pMul u8 k) y ∧ ym_actions kind_read p k o y empty_class (ym_deps d a) c w m ∧ u = ym_state G (ym_deps_set d x (ym_new n m)) c e (bytes_cat t n w) (pAdd n m) j → ym_inv u"
			(proof
				(nk #"ym_access p k l o → pNat k" ym_access_nat)
				(b #"ym_actions kind_read p k o y empty_class (ym_deps d a) c w m → pNat k ∧ pNat y → ym_adds w m kind_read empty_class (ym_deps d a) c" ym_adds_actions)
				(s #"ym_deps_ok d c t n → seq_of t n seq_univ ∧ (range_class d ⊆ ym_loads t ∧ c ⊆ ym_loads t)" ym_ok_seq)
				(lc #"ym_loads t ⊆ ym_loads (bytes_cat t n w)" ym_loads_cat)
				(lt #"range_class d ⊆ ym_loads t ∧ ym_loads t ⊆ ym_loads (bytes_cat t n w) → range_class d ⊆ ym_loads (bytes_cat t n w)" sub_trans)
				(nw #"ym_adds w m kind_read empty_class (ym_deps d a) c → ym_new n m ⊆ ym_loads (bytes_cat t n w)" (ym_new_sets empty_is_set ym_deps_set_is_set))
				(r #"range_class d ⊆ ym_loads (bytes_cat t n w) ∧ ym_new n m ⊆ ym_loads (bytes_cat t n w) → range_class (ym_deps_set d x (ym_new n m)) ⊆ ym_loads (bytes_cat t n w)" ym_set_range)
				(e1 #"empty_class ⊆ range_class d" empty_sub)
				(e2 #"ym_deps d a ⊆ range_class d" ym_deps_range)
				(k0 #"kind_read = kind_read" mEqId)
				(k1 #"empty_class = empty_class" mEqId)
				(f #"(ym_deps_ok d c t n ∧ ym_adds w m kind_read empty_class (ym_deps d a) c) ∧ (((kind_read = kind_read ∧ empty_class = empty_class) ∨ kind_read = kind_write) ∧ ((empty_class ⊆ range_class d ∧ ym_deps d a ⊆ range_class d) ∧ range_class (ym_deps_set d x (ym_new n m)) ⊆ ym_loads (bytes_cat t n w))) → ym_deps_ok (ym_deps_set d x (ym_new n m)) c (bytes_cat t n w) (pAdd n m)" (ym_append_sets ym_read_set empty_is_set ym_deps_set_is_set))
				(i #"ym_deps_ok (ym_deps_set d x (ym_new n m)) c (bytes_cat t n w) (pAdd n m) ∧ u = ym_state G (ym_deps_set d x (ym_new n m)) c e (bytes_cat t n w) (pAdd n m) j → ym_inv u" (ym_inv_of set_is_set))
				(by taut nk (yb_bits (pMul u8 k) y) b s lc lt nw r e1 e2 k0 k1 f i)))
		(theorem F ym_do_store ((u g d c e t n j a b p k o y w m l set))
			#"ym_deps_ok d c t n → ym_access p k l o → yb_bits (pMul u8 k) y → ym_actions kind_write p k o y (ym_deps d b) (ym_deps d a) c w m ∧ u = ym_state g d c e (bytes_cat t n w) (pAdd n m) j → ym_inv u"
			(proof
				(nk #"ym_access p k l o → pNat k" ym_access_nat)
				(b0 #"ym_actions kind_write p k o y (ym_deps d b) (ym_deps d a) c w m → pNat k ∧ pNat y → ym_adds w m kind_write (ym_deps d b) (ym_deps d a) c" ym_adds_actions)
				(s #"ym_deps_ok d c t n → seq_of t n seq_univ ∧ (range_class d ⊆ ym_loads t ∧ c ⊆ ym_loads t)" ym_ok_seq)
				(lc #"ym_loads t ⊆ ym_loads (bytes_cat t n w)" ym_loads_cat)
				(lt #"range_class d ⊆ ym_loads t ∧ ym_loads t ⊆ ym_loads (bytes_cat t n w) → range_class d ⊆ ym_loads (bytes_cat t n w)" sub_trans)
				(e1 #"ym_deps d b ⊆ range_class d" ym_deps_range)
				(e2 #"ym_deps d a ⊆ range_class d" ym_deps_range)
				(k0 #"kind_write = kind_write" mEqId)
				(f #"(ym_deps_ok d c t n ∧ ym_adds w m kind_write (ym_deps d b) (ym_deps d a) c) ∧ (((kind_write = kind_read ∧ ym_deps d b = empty_class) ∨ kind_write = kind_write) ∧ ((ym_deps d b ⊆ range_class d ∧ ym_deps d a ⊆ range_class d) ∧ range_class d ⊆ ym_loads (bytes_cat t n w))) → ym_deps_ok d c (bytes_cat t n w) (pAdd n m)" (ym_append_sets ym_write_set ym_deps_set_is_set ym_deps_set_is_set))
				(i #"ym_deps_ok d c (bytes_cat t n w) (pAdd n m) ∧ u = ym_state g d c e (bytes_cat t n w) (pAdd n m) j → ym_inv u" (ym_inv_of set_is_set))
				(by taut nk (yb_bits (pMul u8 k) y) b0 s lc lt e1 e2 k0 f i)))
		(theorem F ym_end_quiet ((G D C class) (u d c e t n x j set))
			#"ym_deps_ok d c t n → range_class D ⊆ range_class d ∧ (C = c ∨ C = union_class c (ym_deps d x)) ∧ u = ym_state G D C e t n j → ym_inv u"
			(proof
				(s #"ym_deps_ok d c t n → seq_of t n seq_univ ∧ (range_class d ⊆ ym_loads t ∧ c ⊆ ym_loads t)" ym_ok_seq)
				(r #"range_class D ⊆ range_class d ∧ range_class d ⊆ ym_loads t → range_class D ⊆ ym_loads t" sub_trans)
				(x0 #"ym_deps d x ⊆ range_class d" ym_deps_range)
				(x1 #"ym_deps d x ⊆ range_class d ∧ range_class d ⊆ ym_loads t → ym_deps d x ⊆ ym_loads t" sub_trans)
				(x2 #"c ⊆ ym_loads t ∧ ym_deps d x ⊆ ym_loads t → union_class c (ym_deps d x) ⊆ ym_loads t" union_sub)
				(x3 #"c ⊆ union_class c (ym_deps d x)" sub_union_left)
				(c0 #"c ⊆ c" sub_refl)
				(c1 #"C = c → (C ⊆ ym_loads t ↔ c ⊆ ym_loads t)" (by congr))
				(c2 #"C = c → (c ⊆ C ↔ c ⊆ c)" (by congr))
				(c3 #"C = union_class c (ym_deps d x) → (C ⊆ ym_loads t ↔ union_class c (ym_deps d x) ⊆ ym_loads t)" (by congr))
				(c4 #"C = union_class c (ym_deps d x) → (c ⊆ C ↔ c ⊆ union_class c (ym_deps d x))" (by congr))
				(q #"ym_deps_ok d c t n ∧ ((range_class D ⊆ ym_loads t ∧ C ⊆ ym_loads t) ∧ c ⊆ C) → ym_deps_ok D C t n" ym_quiet)
				(i #"ym_deps_ok D C t n ∧ u = ym_state G D C e t n j → ym_inv u" (ym_inv_of set_is_set))
				(by taut s r x0 x1 x2 x3 c0 c1 c2 c3 c4 q i)))
		(theorem F ym_inv_let ((P L M class) (g d c e t n x f j u set)) #"ym_deps_ok d c t n → ym_let_step P L M g d c e t n x f j u → ym_inv u"
			(proof
				(h #"ym_let_step P L M g d c e t n x f j u → ∃ v ∃ r (ym_pure P L f g d v r ∧ u = ym_state (yb_set g x v) (ym_deps_set d x r) c e t n j) ∨ ∃ v ∃ r (ym_false P L f g v ∧ r = {i | ∃ a ((ym_int_name f a ∨ ym_ptr_name f a) ∧ pair a i ∈ d)} ∧ u = ym_state (yb_set g x v) (ym_deps_set d x r) c u1 t n j) ∨ ∃ a ∃ k ∃ l ∃ o ∃ p ((f = ym_load a k l o ∧ yb_at g a (yb_bv u40) p) ∧ (ym_access p k l o ∧ ym_mapped M p k ∧ ym_load_order o) ∧ ∃ y ∃ w ∃ m (yb_bits (pMul u8 k) y ∧ ym_actions kind_read p k o y empty_class (ym_deps d a) c w m ∧ u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new n m)) c e (bytes_cat t n w) (pAdd n m) j))" Lid)
				(a1 #"ym_pure P L f g d v r → r ⊆ range_class d" ym_pure_range)
				(a2 #"ym_deps_ok d c t n → r ⊆ range_class d ∧ u = ym_state (yb_set g x v) (ym_deps_set d x r) c e t n j → ym_inv u" ym_let_quiet)
				(a3 #"ym_deps_ok d c t n → (ym_pure P L f g d v r ∧ u = ym_state (yb_set g x v) (ym_deps_set d x r) c e t n j → ym_inv u)" (by taut a1 a2))
				(a4 #"ym_deps_ok d c t n → (∃ v ∃ r (ym_pure P L f g d v r ∧ u = ym_state (yb_set g x v) (ym_deps_set d x r) c e t n j) → ym_inv u)" (!! opsElim v (!! opsElim r a3)))
				(b1 #"r = {i | ∃ a ((ym_int_name f a ∨ ym_ptr_name f a) ∧ pair a i ∈ d)} → r ⊆ range_class d" (ax_mp (!! ym_names_range a i) ym_sub_eq))
				(b2 #"ym_deps_ok d c t n → r ⊆ range_class d ∧ u = ym_state (yb_set g x v) (ym_deps_set d x r) c u1 t n j → ym_inv u" ym_let_quiet)
				(b3 #"ym_deps_ok d c t n → (ym_false P L f g v ∧ r = {i | ∃ a ((ym_int_name f a ∨ ym_ptr_name f a) ∧ pair a i ∈ d)} ∧ u = ym_state (yb_set g x v) (ym_deps_set d x r) c u1 t n j → ym_inv u)" (by taut b1 b2))
				(b4 #"ym_deps_ok d c t n → (∃ v ∃ r (ym_false P L f g v ∧ r = {i | ∃ a ((ym_int_name f a ∨ ym_ptr_name f a) ∧ pair a i ∈ d)} ∧ u = ym_state (yb_set g x v) (ym_deps_set d x r) c u1 t n j) → ym_inv u)" (!! opsElim v (!! opsElim r b3)))
				(c1 #"ym_deps_ok d c t n → ym_access p k l o → yb_bits (pMul u8 k) y ∧ ym_actions kind_read p k o y empty_class (ym_deps d a) c w m ∧ u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new n m)) c e (bytes_cat t n w) (pAdd n m) j → ym_inv u" ym_let_load)
				(c2 #"ym_deps_ok d c t n ∧ ym_access p k l o → (yb_bits (pMul u8 k) y ∧ ym_actions kind_read p k o y empty_class (ym_deps d a) c w m ∧ u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new n m)) c e (bytes_cat t n w) (pAdd n m) j → ym_inv u)" (by taut c1))
				(c3 #"ym_deps_ok d c t n ∧ ym_access p k l o → (∃ y ∃ w ∃ m (yb_bits (pMul u8 k) y ∧ ym_actions kind_read p k o y empty_class (ym_deps d a) c w m ∧ u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new n m)) c e (bytes_cat t n w) (pAdd n m) j) → ym_inv u)" (!! opsElim y (!! opsElim w (!! opsElim m c2))))
				(c4 #"ym_deps_ok d c t n → ((f = ym_load a k l o ∧ yb_at g a (yb_bv u40) p) ∧ (ym_access p k l o ∧ ym_mapped M p k ∧ ym_load_order o) ∧ ∃ y ∃ w ∃ m (yb_bits (pMul u8 k) y ∧ ym_actions kind_read p k o y empty_class (ym_deps d a) c w m ∧ u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new n m)) c e (bytes_cat t n w) (pAdd n m) j) → ym_inv u)" (by taut c3))
				(c5 #"ym_deps_ok d c t n → (∃ a ∃ k ∃ l ∃ o ∃ p ((f = ym_load a k l o ∧ yb_at g a (yb_bv u40) p) ∧ (ym_access p k l o ∧ ym_mapped M p k ∧ ym_load_order o) ∧ ∃ y ∃ w ∃ m (yb_bits (pMul u8 k) y ∧ ym_actions kind_read p k o y empty_class (ym_deps d a) c w m ∧ u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new n m)) c e (bytes_cat t n w) (pAdd n m) j)) → ym_inv u)" (!! opsElim a (!! opsElim k (!! opsElim l (!! opsElim o (!! opsElim p c4))))))
				(by taut h a4 b4 c5)))
		(theorem F ym_inv_do ((M class) (g d c e t n f j u set)) #"ym_deps_ok d c t n → ym_do_step M g d c e t n f j u → ym_inv u"
			(proof
				(h #"ym_do_step M g d c e t n f j u → ∃ a ∃ k ∃ l ∃ b ∃ o ∃ p ∃ y ((f = ym_store a k l b o ∧ yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv (pMul u8 k)) y ∧ yb_bits (pMul u8 k) y) ∧ (ym_access p k l o ∧ ym_mapped M p k ∧ ym_store_order o) ∧ ∃ w ∃ m (ym_actions kind_write p k o y (ym_deps d b) (ym_deps d a) c w m ∧ u = ym_state g d c e (bytes_cat t n w) (pAdd n m) j))" Lid)
				(c1 #"ym_deps_ok d c t n → ym_access p k l o → yb_bits (pMul u8 k) y → ym_actions kind_write p k o y (ym_deps d b) (ym_deps d a) c w m ∧ u = ym_state g d c e (bytes_cat t n w) (pAdd n m) j → ym_inv u" ym_do_store)
				(c2 #"(ym_deps_ok d c t n ∧ ym_access p k l o) ∧ yb_bits (pMul u8 k) y → (ym_actions kind_write p k o y (ym_deps d b) (ym_deps d a) c w m ∧ u = ym_state g d c e (bytes_cat t n w) (pAdd n m) j → ym_inv u)" (by taut c1))
				(c3 #"(ym_deps_ok d c t n ∧ ym_access p k l o) ∧ yb_bits (pMul u8 k) y → (∃ w ∃ m (ym_actions kind_write p k o y (ym_deps d b) (ym_deps d a) c w m ∧ u = ym_state g d c e (bytes_cat t n w) (pAdd n m) j) → ym_inv u)" (!! opsElim w (!! opsElim m c2)))
				(c4 #"ym_deps_ok d c t n → ((f = ym_store a k l b o ∧ yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv (pMul u8 k)) y ∧ yb_bits (pMul u8 k) y) ∧ (ym_access p k l o ∧ ym_mapped M p k ∧ ym_store_order o) ∧ ∃ w ∃ m (ym_actions kind_write p k o y (ym_deps d b) (ym_deps d a) c w m ∧ u = ym_state g d c e (bytes_cat t n w) (pAdd n m) j) → ym_inv u)" (by taut c3))
				(c5 #"ym_deps_ok d c t n → (∃ a ∃ k ∃ l ∃ b ∃ o ∃ p ∃ y ((f = ym_store a k l b o ∧ yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv (pMul u8 k)) y ∧ yb_bits (pMul u8 k) y) ∧ (ym_access p k l o ∧ ym_mapped M p k ∧ ym_store_order o) ∧ ∃ w ∃ m (ym_actions kind_write p k o y (ym_deps d b) (ym_deps d a) c w m ∧ u = ym_state g d c e (bytes_cat t n w) (pAdd n m) j)) → ym_inv u)"
					(!! opsElim a (!! opsElim k (!! opsElim l (!! opsElim b (!! opsElim o (!! opsElim p (!! opsElim y c4))))))))
				(by taut h c5)))
		(theorem F ym_inv_branch ((g d c e t n k u set) (bound x i j z set))
			#"ym_deps_ok d c t n → (∃ x ∃ i ∃ j (k = yb_branch x i j ∧ ∃ z ((yb_at g x (yb_bv u1) u1 ∧ z = i ∨ yb_at g x (yb_bv u1) mz ∧ z = j) ∧ u = ym_state g d (union_class c (ym_deps d x)) e t n z)) → ym_inv u)"
			(proof
				(q #"ym_deps_ok d c t n → range_class d ⊆ range_class d ∧ (union_class c (ym_deps d x) = c ∨ union_class c (ym_deps d x) = union_class c (ym_deps d x)) ∧ u = ym_state g d (union_class c (ym_deps d x)) e t n z → ym_inv u" ym_end_quiet)
				(r #"range_class d ⊆ range_class d" sub_refl)
				(r2 #"union_class c (ym_deps d x) = union_class c (ym_deps d x)" mEqId)
				(a #"ym_deps_ok d c t n → ((yb_at g x (yb_bv u1) u1 ∧ z = i ∨ yb_at g x (yb_bv u1) mz ∧ z = j) ∧ u = ym_state g d (union_class c (ym_deps d x)) e t n z → ym_inv u)" (by taut q r r2))
				(b #"ym_deps_ok d c t n → (∃ z ((yb_at g x (yb_bv u1) u1 ∧ z = i ∨ yb_at g x (yb_bv u1) mz ∧ z = j) ∧ u = ym_state g d (union_class c (ym_deps d x)) e t n z) → ym_inv u)" (!! opsElim z a))
				(f #"ym_deps_ok d c t n → (k = yb_branch x i j ∧ ∃ z ((yb_at g x (yb_bv u1) u1 ∧ z = i ∨ yb_at g x (yb_bv u1) mz ∧ z = j) ∧ u = ym_state g d (union_class c (ym_deps d x)) e t n z) → ym_inv u)" (by taut b))
				(!! opsElim x (!! opsElim i (!! opsElim j f)))))
		(theorem F ym_inv_jump ((P L class) (g d c e t n k u set) (bound x a b w j set))
			#"ym_deps_ok d c t n → (∃ a ∃ j (yb_argsOk g a ∧ (∃ b (k = yb_jump b a ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P ∧ u = ym_state (yb_args g a) (ym_deps_args d a) c e t n j) ∨ ∃ x ∃ w (k = yb_jumpInd x a ∧ (yb_at g x (yb_code (yb_types (yb_args g a))) w ∧ yb_blockAt P L (yb_types (yb_args g a)) w j) ∧ u = ym_state (yb_args g a) (ym_deps_args d a) (union_class c (ym_deps d x)) e t n j))) → ym_inv u)"
			(proof
				(r #"range_class (ym_deps_args d a) ⊆ range_class d" ym_args_range)
				(r1 #"c = c" mEqId)
				(r2 #"union_class c (ym_deps d x) = union_class c (ym_deps d x)" mEqId)
				(q1 #"ym_deps_ok d c t n → range_class (ym_deps_args d a) ⊆ range_class d ∧ (c = c ∨ c = union_class c (ym_deps d x)) ∧ u = ym_state (yb_args g a) (ym_deps_args d a) c e t n j → ym_inv u" ym_end_quiet)
				(q2 #"ym_deps_ok d c t n → range_class (ym_deps_args d a) ⊆ range_class d ∧ (union_class c (ym_deps d x) = c ∨ union_class c (ym_deps d x) = union_class c (ym_deps d x)) ∧ u = ym_state (yb_args g a) (ym_deps_args d a) (union_class c (ym_deps d x)) e t n j → ym_inv u" ym_end_quiet)
				(a1 #"ym_deps_ok d c t n → (k = yb_jump b a ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P ∧ u = ym_state (yb_args g a) (ym_deps_args d a) c e t n j → ym_inv u)" (by taut r r1 q1))
				(a2 #"ym_deps_ok d c t n → (∃ b (k = yb_jump b a ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P ∧ u = ym_state (yb_args g a) (ym_deps_args d a) c e t n j) → ym_inv u)" (!! opsElim b a1))
				(b1 #"ym_deps_ok d c t n → (k = yb_jumpInd x a ∧ (yb_at g x (yb_code (yb_types (yb_args g a))) w ∧ yb_blockAt P L (yb_types (yb_args g a)) w j) ∧ u = ym_state (yb_args g a) (ym_deps_args d a) (union_class c (ym_deps d x)) e t n j → ym_inv u)" (by taut r r2 q2))
				(b2 #"ym_deps_ok d c t n → (∃ x ∃ w (k = yb_jumpInd x a ∧ (yb_at g x (yb_code (yb_types (yb_args g a))) w ∧ yb_blockAt P L (yb_types (yb_args g a)) w j) ∧ u = ym_state (yb_args g a) (ym_deps_args d a) (union_class c (ym_deps d x)) e t n j) → ym_inv u)" (!! opsElim x (!! opsElim w b1)))
				(f #"ym_deps_ok d c t n → (yb_argsOk g a ∧ (∃ b (k = yb_jump b a ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P ∧ u = ym_state (yb_args g a) (ym_deps_args d a) c e t n j) ∨ ∃ x ∃ w (k = yb_jumpInd x a ∧ (yb_at g x (yb_code (yb_types (yb_args g a))) w ∧ yb_blockAt P L (yb_types (yb_args g a)) w j) ∧ u = ym_state (yb_args g a) (ym_deps_args d a) (union_class c (ym_deps d x)) e t n j)) → ym_inv u)" (by taut a2 b2))
				(!! opsElim a (!! opsElim j f))))
		(theorem F ym_inv_step ((P L M class) (s u set)) #"ym_inv s ∧ related (ym_step P L M) s u → ym_inv u"
			(proof
				(m0 #"related (relation p q (∃ g ∃ d ∃ c ∃ e ∃ t ∃ n ∃ k (p = ym_state g d c e t n k ∧ (∃ x ∃ f ∃ j (k = yb_let x f j ∧ ym_let_step P L M g d c e t n x f j q) ∨ ∃ f ∃ j (k = yb_do f j ∧ ym_do_step M g d c e t n f j q) ∨ ∃ x ∃ i ∃ j (k = yb_branch x i j ∧ ∃ z ((yb_at g x (yb_bv u1) u1 ∧ z = i ∨ yb_at g x (yb_bv u1) mz ∧ z = j) ∧ q = ym_state g d (union_class c (ym_deps d x)) e t n z)) ∨ ∃ a ∃ j (yb_argsOk g a ∧ (∃ b (k = yb_jump b a ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P ∧ q = ym_state (yb_args g a) (ym_deps_args d a) c e t n j) ∨ ∃ x ∃ w (k = yb_jumpInd x a ∧ (yb_at g x (yb_code (yb_types (yb_args g a))) w ∧ yb_blockAt P L (yb_types (yb_args g a)) w j) ∧ q = ym_state (yb_args g a) (ym_deps_args d a) (union_class c (ym_deps d x)) e t n j))))))) s u ↔ ∃ p ∃ q (pair s u = pair p q ∧ ∃ g ∃ d ∃ c ∃ e ∃ t ∃ n ∃ k (p = ym_state g d c e t n k ∧ (∃ x ∃ f ∃ j (k = yb_let x f j ∧ ym_let_step P L M g d c e t n x f j q) ∨ ∃ f ∃ j (k = yb_do f j ∧ ym_do_step M g d c e t n f j q) ∨ ∃ x ∃ i ∃ j (k = yb_branch x i j ∧ ∃ z ((yb_at g x (yb_bv u1) u1 ∧ z = i ∨ yb_at g x (yb_bv u1) mz ∧ z = j) ∧ q = ym_state g d (union_class c (ym_deps d x)) e t n z)) ∨ ∃ a ∃ j (yb_argsOk g a ∧ (∃ b (k = yb_jump b a ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P ∧ q = ym_state (yb_args g a) (ym_deps_args d a) c e t n j) ∨ ∃ x ∃ w (k = yb_jumpInd x a ∧ (yb_at g x (yb_code (yb_types (yb_args g a))) w ∧ yb_blockAt P L (yb_types (yb_args g a)) w j) ∧ q = ym_state (yb_args g a) (ym_deps_args d a) (union_class c (ym_deps d x)) e t n j))))))"
					(ax_mp ym_pair_set (!! in_relation p q)))
				(m #"related (ym_step P L M) s u → ∃ p ∃ q (pair s u = pair p q ∧ ∃ g ∃ d ∃ c ∃ e ∃ t ∃ n ∃ k (p = ym_state g d c e t n k ∧ (∃ x ∃ f ∃ j (k = yb_let x f j ∧ ym_let_step P L M g d c e t n x f j q) ∨ ∃ f ∃ j (k = yb_do f j ∧ ym_do_step M g d c e t n f j q) ∨ ∃ x ∃ i ∃ j (k = yb_branch x i j ∧ ∃ z ((yb_at g x (yb_bv u1) u1 ∧ z = i ∨ yb_at g x (yb_bv u1) mz ∧ z = j) ∧ q = ym_state g d (union_class c (ym_deps d x)) e t n z)) ∨ ∃ a ∃ j (yb_argsOk g a ∧ (∃ b (k = yb_jump b a ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P ∧ q = ym_state (yb_args g a) (ym_deps_args d a) c e t n j) ∨ ∃ x ∃ w (k = yb_jumpInd x a ∧ (yb_at g x (yb_code (yb_types (yb_args g a))) w ∧ yb_blockAt P L (yb_types (yb_args g a)) w j) ∧ q = ym_state (yb_args g a) (ym_deps_args d a) (union_class c (ym_deps d x)) e t n j))))))" (bi1i m0))
				(l1 #"ym_deps_ok d c t n → ym_let_step P L M g d c e t n x f j q → ym_inv q" ym_inv_let)
				(l2 #"ym_deps_ok d c t n → (k = yb_let x f j ∧ ym_let_step P L M g d c e t n x f j q → ym_inv q)" (by taut l1))
				(l3 #"ym_deps_ok d c t n → (∃ x ∃ f ∃ j (k = yb_let x f j ∧ ym_let_step P L M g d c e t n x f j q) → ym_inv q)" (!! opsElim x (!! opsElim f (!! opsElim j l2))))
				(o1 #"ym_deps_ok d c t n → ym_do_step M g d c e t n f j q → ym_inv q" ym_inv_do)
				(o2 #"ym_deps_ok d c t n → (k = yb_do f j ∧ ym_do_step M g d c e t n f j q → ym_inv q)" (by taut o1))
				(o3 #"ym_deps_ok d c t n → (∃ f ∃ j (k = yb_do f j ∧ ym_do_step M g d c e t n f j q) → ym_inv q)" (!! opsElim f (!! opsElim j o2)))
				(b3 #"ym_deps_ok d c t n → (∃ x ∃ i ∃ j (k = yb_branch x i j ∧ ∃ z ((yb_at g x (yb_bv u1) u1 ∧ z = i ∨ yb_at g x (yb_bv u1) mz ∧ z = j) ∧ q = ym_state g d (union_class c (ym_deps d x)) e t n z)) → ym_inv q)" (!! ym_inv_branch x i j z))
				(j3 #"ym_deps_ok d c t n → (∃ a ∃ j (yb_argsOk g a ∧ (∃ b (k = yb_jump b a ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P ∧ q = ym_state (yb_args g a) (ym_deps_args d a) c e t n j) ∨ ∃ x ∃ w (k = yb_jumpInd x a ∧ (yb_at g x (yb_code (yb_types (yb_args g a))) w ∧ yb_blockAt P L (yb_types (yb_args g a)) w j) ∧ q = ym_state (yb_args g a) (ym_deps_args d a) (union_class c (ym_deps d x)) e t n j))) → ym_inv q)" (!! ym_inv_jump x a b w j))
				(at #"ym_inv p → p = ym_state g d c e t n k → ym_deps_ok d c t n" ym_inv_at)
				(k1 #"ym_inv p → (p = ym_state g d c e t n k ∧ (∃ x ∃ f ∃ j (k = yb_let x f j ∧ ym_let_step P L M g d c e t n x f j q) ∨ ∃ f ∃ j (k = yb_do f j ∧ ym_do_step M g d c e t n f j q) ∨ ∃ x ∃ i ∃ j (k = yb_branch x i j ∧ ∃ z ((yb_at g x (yb_bv u1) u1 ∧ z = i ∨ yb_at g x (yb_bv u1) mz ∧ z = j) ∧ q = ym_state g d (union_class c (ym_deps d x)) e t n z)) ∨ ∃ a ∃ j (yb_argsOk g a ∧ (∃ b (k = yb_jump b a ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P ∧ q = ym_state (yb_args g a) (ym_deps_args d a) c e t n j) ∨ ∃ x ∃ w (k = yb_jumpInd x a ∧ (yb_at g x (yb_code (yb_types (yb_args g a))) w ∧ yb_blockAt P L (yb_types (yb_args g a)) w j) ∧ q = ym_state (yb_args g a) (ym_deps_args d a) (union_class c (ym_deps d x)) e t n j)))) → ym_inv q)" (by taut at l3 o3 b3 j3))
				(k2 #"ym_inv p → (∃ g ∃ d ∃ c ∃ e ∃ t ∃ n ∃ k (p = ym_state g d c e t n k ∧ (∃ x ∃ f ∃ j (k = yb_let x f j ∧ ym_let_step P L M g d c e t n x f j q) ∨ ∃ f ∃ j (k = yb_do f j ∧ ym_do_step M g d c e t n f j q) ∨ ∃ x ∃ i ∃ j (k = yb_branch x i j ∧ ∃ z ((yb_at g x (yb_bv u1) u1 ∧ z = i ∨ yb_at g x (yb_bv u1) mz ∧ z = j) ∧ q = ym_state g d (union_class c (ym_deps d x)) e t n z)) ∨ ∃ a ∃ j (yb_argsOk g a ∧ (∃ b (k = yb_jump b a ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P ∧ q = ym_state (yb_args g a) (ym_deps_args d a) c e t n j) ∨ ∃ x ∃ w (k = yb_jumpInd x a ∧ (yb_at g x (yb_code (yb_types (yb_args g a))) w ∧ yb_blockAt P L (yb_types (yb_args g a)) w j) ∧ q = ym_state (yb_args g a) (ym_deps_args d a) (union_class c (ym_deps d x)) e t n j))))) → ym_inv q)"
					(!! opsElim g (!! opsElim d (!! opsElim c (!! opsElim e (!! opsElim t (!! opsElim n (!! opsElim k k1))))))))
				(pi #"pair s u = pair p q → s = p ∧ u = q" pair_inj_set)
				(c1 #"s = p → (ym_inv s ↔ ym_inv p)" (by congr))
				(c2 #"u = q → (ym_inv u ↔ ym_inv q)" (by congr))
				(k3 #"ym_inv s → (pair s u = pair p q ∧ ∃ g ∃ d ∃ c ∃ e ∃ t ∃ n ∃ k (p = ym_state g d c e t n k ∧ (∃ x ∃ f ∃ j (k = yb_let x f j ∧ ym_let_step P L M g d c e t n x f j q) ∨ ∃ f ∃ j (k = yb_do f j ∧ ym_do_step M g d c e t n f j q) ∨ ∃ x ∃ i ∃ j (k = yb_branch x i j ∧ ∃ z ((yb_at g x (yb_bv u1) u1 ∧ z = i ∨ yb_at g x (yb_bv u1) mz ∧ z = j) ∧ q = ym_state g d (union_class c (ym_deps d x)) e t n z)) ∨ ∃ a ∃ j (yb_argsOk g a ∧ (∃ b (k = yb_jump b a ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P ∧ q = ym_state (yb_args g a) (ym_deps_args d a) c e t n j) ∨ ∃ x ∃ w (k = yb_jumpInd x a ∧ (yb_at g x (yb_code (yb_types (yb_args g a))) w ∧ yb_blockAt P L (yb_types (yb_args g a)) w j) ∧ q = ym_state (yb_args g a) (ym_deps_args d a) (union_class c (ym_deps d x)) e t n j))))) → ym_inv u)" (by taut k2 pi c1 c2))
				(imp (Lcom12 (Lsyl (Lcom12 (!! opsElim p (!! opsElim q k3))) m)))))
		# The start of a thread
		(theorem F ym_inv_start ((k u set)) #"u = ym_start k → ym_inv u"
			(proof
				(e1 #"x ∈ empty_class ↔ x ∈_class empty_class" set_mem)
				(e2 #"x ∈ mz ↔ x ∈_class mz" set_mem)
				(e3 #"¬ x ∈ empty_class" in_empty)
				(e4 #"¬ x ∈_class mz" mNoBits)
				(e5 #"T. → (x ∈ mz ↔ x ∈ empty_class)" (by taut e2 e3 e4))
				(e6 #"mz = empty_class" (ax_mp tru (!! eq_of_mem x e5)))
				(e7 #"seq_of mz mz seq_univ" seq_emptySeq)
				(e8 #"mz = empty_class → (seq_of mz mz seq_univ ↔ seq_of empty_class mz seq_univ)" (by congr))
				(n1 #"¬ pair a i ∈ empty_class" not_in_empty)
				(n2 #"T. → (pair a i ∈ empty_class → i ∈ ym_loads empty_class)" (by taut n1))
				(r #"range_class empty_class ⊆ ym_loads empty_class" (ax_mp tru (!! ym_range_sub a i n2)))
				(r2 #"empty_class ⊆ ym_loads empty_class" empty_sub)
				(s #"T. → seq_of empty_class mz seq_univ ∧ (range_class empty_class ⊆ ym_loads empty_class ∧ empty_class ⊆ ym_loads empty_class)" (by taut e6 e7 e8 r r2))
				(b #"bytes_at empty_class i z ↔ pr i z ∈ empty_class" xEdge)
				(b2 #"¬ pr i z ∈ empty_class" not_in_empty)
				(c1 #"T. → (bytes_at empty_class i z → ym_action_ok z (ym_before empty_class i) empty_class)" (by taut b b2))
				(d #"bytes_at empty_class j z ↔ pr j z ∈ empty_class" xEdge)
				(d2 #"¬ pr j z ∈ empty_class" not_in_empty)
				(c2 #"T. → (bytes_at empty_class i y ∧ bytes_at empty_class j z ∧ paLT i j → ym_ctrl y ⊆ ym_ctrl z)" (by taut d d2))
				(o #"T. → ym_deps_ok empty_class empty_class empty_class mz" (!! ym_ok_of i j y z s c1 c2))
				(v #"ym_deps_ok empty_class empty_class empty_class mz ∧ u = ym_state empty_class empty_class empty_class mz empty_class mz k → ym_inv u" (ym_inv_of set_is_set))
				(h #"u = ym_start k → u = ym_state empty_class empty_class empty_class mz empty_class mz k" Lid)
				(by taut o v h)))
		(theorem F pub ym_at_deps ((P L M B class) (s set)) #"ym_at P L M B s → ym_inv s"
			(proof
				(c #"q = x → (ym_inv q ↔ ym_inv x)" (by congr))
				(mx #"x ∈ {q | ym_inv q} ↔ ym_inv x" (!! in_abs q c))
				(cy #"q = y → (ym_inv q ↔ ym_inv y)" (by congr))
				(my #"y ∈ {q | ym_inv q} ↔ ym_inv y" (!! in_abs q cy))
				(cs #"q = s → (ym_inv q ↔ ym_inv s)" (by congr))
				(ms #"s ∈ {q | ym_inv q} ↔ ym_inv s" (!! in_abs q cs))
				(cv #"q = v → (ym_inv q ↔ ym_inv v)" (by congr))
				(mv #"v ∈ {q | ym_inv q} ↔ ym_inv v" (!! in_abs q cv))
				(st #"v = ym_start k → ym_inv v" ym_inv_start)
				(a #"pr B (pr mz k) ∈ P ∧ v = ym_start k → v ∈ {q | ym_inv q}" (by taut st mv))
				(a2 #"∀ k ∀ v (pr B (pr mz k) ∈ P ∧ v = ym_start k → v ∈ {q | ym_inv q})" (!! ax_gen k (!! ax_gen v a)))
				(sp #"ym_inv x ∧ related (ym_step P L M) x y → ym_inv y" ym_inv_step)
				(b #"x ∈ {q | ym_inv q} ∧ related (ym_step P L M) x y → y ∈ {q | ym_inv q}" (by taut sp mx my))
				(b2 #"∀ x ∀ y (x ∈ {q | ym_inv q} ∧ related (ym_step P L M) x y → y ∈ {q | ym_inv q})" (!! ax_gen x (!! ax_gen y b)))
				(i #"∀ k ∀ v (pr B (pr mz k) ∈ P ∧ v = ym_start k → v ∈ {q | ym_inv q}) → ∀ x ∀ y (x ∈ {q | ym_inv q} ∧ related (ym_step P L M) x y → y ∈ {q | ym_inv q}) → ym_at P L M B s → s ∈ {q | ym_inv q}" (!! ym_at_induction k v x y))
				(by taut a2 b2 i ms)))))
