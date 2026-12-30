(define-library (model yair raw deps)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (model yair raw reach) F) model/yair/raw/reach:)
		(prefix (only (model yair bottom example) F) model/yair/bottom/example:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/deps"))
		(import-unit F model/yair/raw/reach:F)
		(import-unit F model/yair/bottom/example:F)
		(import-unit F logic/word/lia:F)
		(def F ym_of_kind ((Z K class) (dummy m x q y set)) wff #"∃ m ∃ x ∃ q ∃ y Z = ym_action (pair K m) x q y")
		(def F ym_loads ((T class) (dummy i z set)) class #"{i | ∃ z (bytes_at T i z ∧ ym_of_kind z kind_read)}")
		(def F ym_before ((T I class) (dummy j set)) class #"{j | j ∈ ym_loads T ∧ paLT j I}")
		(def F ym_ctrl ((Z class) (dummy j l x q y set)) class #"{j | ∃ l ∃ x ∃ q ∃ y (Z = ym_action l x q y ∧ j ∈ y)}")
		# What an action of the kind `K` with the exclusiveness `E` may have as its dependencies `X` and `Q`
		(def F local ym_shape ((K E X Q class)) wff
			#"(K = kind_read ∧ (X = empty_class ∨ E = excl_yes)) ∨ K = kind_write ∨ (K = kind_fence ∧ (X = empty_class ∧ Q = empty_class))")
		(def F ym_action_ok ((Z B C class) (dummy k l o v e x q y set)) wff
			#"∃ k ∃ l ∃ o ∃ v ∃ e ∃ x ∃ q ∃ y (Z = ym_action (pair k (pair l (pair o (pair v e)))) x q y ∧ ((k = kind_read ∧ (x = empty_class ∨ e = excl_yes)) ∨ k = kind_write ∨ (k = kind_fence ∧ (x = empty_class ∧ q = empty_class))) ∧ ((x ⊆ B ∧ q ⊆ B) ∧ (y ⊆ B ∧ y ⊆ C)))")
		(def F ym_deps_ok ((D C S N class) (dummy i j y z set)) wff
			#"seq_of S N seq_univ ∧ (range_class D ⊆ ym_loads S ∧ C ⊆ ym_loads S) ∧ ∀ i ∀ z (bytes_at S i z → ym_action_ok z (ym_before S i) C) ∧ ∀ i ∀ j ∀ y ∀ z (bytes_at S i y ∧ bytes_at S j z ∧ paLT i j → ym_ctrl y ⊆ ym_ctrl z)")
		(def F ym_inv ((U class) (dummy g d c e t n k set)) wff
			#"∀ g ∀ d ∀ c ∀ e ∀ t ∀ n ∀ k (U = ym_state g d c e t n k → ym_deps_ok d c t n)")
		# The steps of an op with a value, and of one without
		(def F local ym_lets ((P L M G D C E S N X F J U class)) wff
			#"(ym_let_step P L M G D C E S N X F J U ∨ ym_update_step M G D C E S N X F J U) ∨ (ym_mmap_step G D C E S N X F J U ∨ ym_munmap_step G D C E S N X F J U) ∨ (ym_read_step M G D C E S N X F J U ∨ ym_write_step M G D C E S N X F J U)")
		(def F local ym_dos ((M G D C E S N F J U class)) wff
			#"(ym_do_step M G D C E S N F J U ∨ ym_fence_step G D C E S N F J U) ∨ ym_forget_step M G D C E S N F J U")
		(define F
			(congr-lemmas F
				'((ym_action 4 #false) (ym_state 7 #false) (ym_of_kind 2 #true) (ym_loads 1 #false) (ym_before 2 #false) (ym_ctrl 1 #false)
					(ym_action_ok 3 #true) (ym_shape 4 #true) (seq_of 3 #true) (ym_deps_ok 4 #true) (ym_inv 1 #true))))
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
		(theorem F ym_deps_bound ((d a u v set)) #"ym_union_in u d ∧ ym_union_in v u → ym_deps d a ⊆ v"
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
				(!! iald i k4)))
		(theorem F ym_bound_set ((D class) (d set) (bound u v set) (h #"ym_union_in u d ∧ ym_union_in v u → D ⊆ v")) #"is_set D"
			(proof
				(k6 #"ym_union_in u d → ym_union_in v u → is_set D" (exp (Lsyl (ax_mp set_is_set sub_is_set) h)))
				(k7 #"ym_union_in u d → is_set D" (!! opsUse v (La1i (!! ax_un v x z)) (imp k6)))
				(ax_mp (!! ax_un u x z) (!! eex u k7))))
		(theorem F ym_deps_set_is_set ((d a set)) #"is_set (ym_deps d a)" '(!! ym_bound_set u v ym_deps_bound))
		(theorem F ym_deps_both_set ((d a b set)) #"is_set (union_class (ym_deps d a) (ym_deps d b))"
			(proof
				(ka #"ym_union_in u d ∧ ym_union_in v u → ym_deps d a ⊆ v" ym_deps_bound)
				(kb #"ym_union_in u d ∧ ym_union_in v u → ym_deps d b ⊆ v" ym_deps_bound)
				(s #"ym_deps d a ⊆ v ∧ ym_deps d b ⊆ v → union_class (ym_deps d a) (ym_deps d b) ⊆ v" union_sub)
				(k #"ym_union_in u d ∧ ym_union_in v u → union_class (ym_deps d a) (ym_deps d b) ⊆ v" (by taut ka kb s))
				(!! ym_bound_set u v k)))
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
		(theorem F ym_action_ok_of ((B C class) (z k l o v e x q y set))
			#"z = ym_action (pair k (pair l (pair o (pair v e)))) x q y ∧ ym_shape k e x q ∧ ((x ⊆ B ∧ q ⊆ B) ∧ (y ⊆ B ∧ y ⊆ C)) → ym_action_ok z B C"
			(proof
				(h #"z = ym_action (pair k (pair l (pair o (pair v e)))) x q y ∧ ym_shape k e x q ∧ ((x ⊆ B ∧ q ⊆ B) ∧ (y ⊆ B ∧ y ⊆ C)) → z = ym_action (pair k (pair l (pair o (pair v e)))) x q y ∧ ((k = kind_read ∧ (x = empty_class ∨ e = excl_yes)) ∨ k = kind_write ∨ (k = kind_fence ∧ (x = empty_class ∧ q = empty_class))) ∧ ((x ⊆ B ∧ q ⊆ B) ∧ (y ⊆ B ∧ y ⊆ C))" Lid)
				(by exi h k l o v e x q y)))
		(theorem F ym_action_ok_use ((bound k l o v e x q y set) (z set) (B C class) (p wff)
				(h #"z = ym_action (pair k (pair l (pair o (pair v e)))) x q y ∧ ym_shape k e x q ∧ ((x ⊆ B ∧ q ⊆ B) ∧ (y ⊆ B ∧ y ⊆ C)) → p"))
			#"ym_action_ok z B C → p"
			(proof
				(d #"ym_action_ok z B C → ∃ k ∃ l ∃ o ∃ v ∃ e ∃ x ∃ q ∃ y (z = ym_action (pair k (pair l (pair o (pair v e)))) x q y ∧ ym_shape k e x q ∧ ((x ⊆ B ∧ q ⊆ B) ∧ (y ⊆ B ∧ y ⊆ C)))" Lid)
				(f #"∃ k ∃ l ∃ o ∃ v ∃ e ∃ x ∃ q ∃ y (z = ym_action (pair k (pair l (pair o (pair v e)))) x q y ∧ ym_shape k e x q ∧ ((x ⊆ B ∧ q ⊆ B) ∧ (y ⊆ B ∧ y ⊆ C))) → p"
					(!! eex k (!! eex l (!! eex o (!! eex v (!! eex e (!! eex x (!! eex q (!! eex y h)))))))))
				(by taut d f)))
		(theorem F ym_action_ok_mono ((B C E H class) (z set)) #"B ⊆ E ∧ C ⊆ H → ym_action_ok z B C → ym_action_ok z E H"
			(proof
				(s1 #"x ⊆ B ∧ B ⊆ E → x ⊆ E" sub_trans)
				(s2 #"q ⊆ B ∧ B ⊆ E → q ⊆ E" sub_trans)
				(s3 #"y ⊆ B ∧ B ⊆ E → y ⊆ E" sub_trans)
				(s4 #"y ⊆ C ∧ C ⊆ H → y ⊆ H" sub_trans)
				(w #"z = ym_action (pair k (pair l (pair o (pair v e)))) x q y ∧ ym_shape k e x q ∧ ((x ⊆ E ∧ q ⊆ E) ∧ (y ⊆ E ∧ y ⊆ H)) → ym_action_ok z E H" ym_action_ok_of)
				(f #"z = ym_action (pair k (pair l (pair o (pair v e)))) x q y ∧ ym_shape k e x q ∧ ((x ⊆ B ∧ q ⊆ B) ∧ (y ⊆ B ∧ y ⊆ C)) → B ⊆ E ∧ C ⊆ H → ym_action_ok z E H" (by taut s1 s2 s3 s4 w))
				(g #"ym_action_ok z B C → B ⊆ E ∧ C ⊆ H → ym_action_ok z E H" (!! ym_action_ok_use k l o v e x q y f))
				(by taut g)))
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
		# The actions of 1 access that is no part of an update
		(theorem F ym_action_set ((L D A C class)) #"is_set (ym_action L D A C)" (proof (s #"is_set (pair L (pair D (pair A C)))" ym_pair_set) s))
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
		# An action that a step may add: all that it depends on is in `B`, and `C` is all that its being there depends on
		(def F local ym_good ((Z B C class)) wff #"ym_action_ok Z B C ∧ ym_ctrl Z = C")
		(theorem F ym_good_set ((B class) (z k l o v e x q c set))
			#"z = ym_action (pair k (pair l (pair o (pair v e)))) x q c ∧ (ym_shape k e x q ∧ ((x ⊆ B ∧ q ⊆ B) ∧ c ⊆ B)) → ym_good z B c"
			(proof
				(a #"z = ym_action (pair k (pair l (pair o (pair v e)))) x q c ∧ ym_shape k e x q ∧ ((x ⊆ B ∧ q ⊆ B) ∧ (c ⊆ B ∧ c ⊆ c)) → ym_action_ok z B c" ym_action_ok_of)
				(r #"c ⊆ c" sub_refl)
				(t #"z = ym_action (pair k (pair l (pair o (pair v e)))) x q c → is_set (pair k (pair l (pair o (pair v e)))) → ym_ctrl z = c" ym_ctrl_label)
				(s #"is_set (pair k (pair l (pair o (pair v e))))" ym_pair_set)
				(d #"ym_action_ok z B c ∧ ym_ctrl z = c → ym_good z B c" Lid)
				(by taut a r t s d)))
		(theorem F ym_good_of ((B K L O V E X Q class) (z c set)
				(hk #"is_set K") (hl #"is_set L") (ho #"is_set O") (hv #"is_set V") (he #"is_set E") (hx #"is_set X") (hq #"is_set Q"))
			#"ym_shape K E X Q ∧ ((X ⊆ B ∧ Q ⊆ B) ∧ c ⊆ B) → (z = ym_action (pair K (pair L (pair O (pair V E)))) X Q c → ym_good z B c)"
			(proof
				(a #"z = ym_action (pair k (pair l (pair o (pair v e)))) x q c ∧ (ym_shape k e x q ∧ ((x ⊆ B ∧ q ⊆ B) ∧ c ⊆ B)) → ym_good z B c" ym_good_set)
				(j #"((k = K ∧ l = L) ∧ (o = O ∧ v = V)) ∧ ((e = E ∧ x = X) ∧ q = Q) → (z = ym_action (pair k (pair l (pair o (pair v e)))) x q c ∧ (ym_shape k e x q ∧ ((x ⊆ B ∧ q ⊆ B) ∧ c ⊆ B)) ↔ z = ym_action (pair K (pair L (pair O (pair V E)))) X Q c ∧ (ym_shape K E X Q ∧ ((X ⊆ B ∧ Q ⊆ B) ∧ c ⊆ B)))" (by congr))
				(f #"q = Q → x = X → e = E → v = V → o = O → l = L → k = K → ym_shape K E X Q ∧ ((X ⊆ B ∧ Q ⊆ B) ∧ c ⊆ B) → (z = ym_action (pair K (pair L (pair O (pair V E)))) X Q c → ym_good z B c)" (by taut a j))
				(ax_mp hk (!! eex k (ax_mp hl (!! eex l (ax_mp ho (!! eex o (ax_mp hv (!! eex v (ax_mp he (!! eex e (ax_mp hx (!! eex x (ax_mp hq (!! eex q f))))))))))))))))
		(theorem F ym_no_set () #"is_set excl_no" (proof (s #"xSet mz" (xSetN pZeroNat)) s))
		(theorem F ym_yes_set () #"is_set excl_yes" (proof (s #"xSet (ms mz)" (xSetN (pSuccNat pZeroNat))) s))
		(theorem F ym_octet_set ((A class)) #"is_set (ym_octet A)" (proof (s #"is_set (pair mz A)" ym_pair_set) s))
		(theorem F ym_word_set ((A K class)) #"is_set (ym_word A K)" (proof (s #"is_set (pair (ms mz) (pair A K))" ym_pair_set) s))
		(theorem F ym_read_set () #"is_set kind_read" (proof (s #"xSet mz" (xSetN pZeroNat)) s))
		(theorem F ym_write_set () #"is_set kind_write" (proof (s #"xSet (ms mz)" (xSetN (pSuccNat pZeroNat))) s))
		(theorem F ym_fence_set () #"is_set kind_fence" (proof (s #"xSet (ms (ms mz))" (xSetN (pSuccNat (pSuccNat pZeroNat)))) s))
		(theorem F ym_good_label ((B T L X Q class) (z o v c set) (ht #"is_set T") (hl #"is_set L") (hx #"is_set X") (hq #"is_set Q"))
			#"ym_shape T excl_no X Q ∧ ((X ⊆ B ∧ Q ⊆ B) ∧ c ⊆ B) → (z = ym_action (ym_label T L o v) X Q c → ym_good z B c)"
			(proof
				(a #"ym_shape T excl_no X Q ∧ ((X ⊆ B ∧ Q ⊆ B) ∧ c ⊆ B) → (z = ym_action (pair T (pair L (pair o (pair v excl_no)))) X Q c → ym_good z B c)" (ym_good_of ht hl set_is_set set_is_set ym_no_set hx hq))
				a))
		(theorem F ym_good_label_ex ((B T L X Q class) (z o v c set) (ht #"is_set T") (hl #"is_set L") (hx #"is_set X") (hq #"is_set Q"))
			#"ym_shape T excl_yes X Q ∧ ((X ⊆ B ∧ Q ⊆ B) ∧ c ⊆ B) → (z = ym_action (ym_label_ex T L o v) X Q c → ym_good z B c)"
			(proof
				(a #"ym_shape T excl_yes X Q ∧ ((X ⊆ B ∧ Q ⊆ B) ∧ c ⊆ B) → (z = ym_action (pair T (pair L (pair o (pair v excl_yes)))) X Q c → ym_good z B c)" (ym_good_of ht hl set_is_set set_is_set ym_yes_set hx hq))
				a))
		# The sequence `W` of `M` such actions
		(def F local ym_adds ((W M B C class) (dummy i z set)) wff
			#"seq_of W M seq_univ ∧ ∀ i ∀ z (bytes_at W i z → ym_good z B C)")
		(theorem F ym_adds_at ((W M B C class) (i z set)) #"ym_adds W M B C → seq_of W M seq_univ ∧ (bytes_at W i z → ym_good z B C)"
			(proof
				(h #"ym_adds W M B C → seq_of W M seq_univ ∧ ∀ j ∀ y (bytes_at W j y → ym_good y B C)" Lid)
				(s #"ym_adds W M B C → ∀ j ∀ y (bytes_at W j y → ym_good y B C)" (by taut h))
				(e #"ym_adds W M B C → (bytes_at W i z → ym_good z B C)" (by inst s i z))
				(by taut h e)))
		(theorem F ym_adds_of ((bound i z set) (G wff) (W M B C class) (s #"G → seq_of W M seq_univ") (a #"G → (bytes_at W i z → ym_good z B C)"))
			#"G → ym_adds W M B C"
			(proof
				(b #"G → ∀ i ∀ z (bytes_at W i z → ym_good z B C)" (!! iald i (!! iald z a)))
				(e #"seq_of W M seq_univ ∧ ∀ i ∀ z (bytes_at W i z → ym_good z B C) → ym_adds W M B C" Lid)
				(by taut s b e)))
		(theorem F ym_adds_octets ((T P K X Q B class) (y o c set) (ht #"is_set T") (hx #"is_set X") (hq #"is_set Q"))
			#"(pNat K ∧ pNat y) ∧ (ym_shape T excl_no X Q ∧ ((X ⊆ B ∧ Q ⊆ B) ∧ c ⊆ B)) → ym_adds (ym_octets T P K o y X Q c) K B c"
			(proof
				(s0 #"pNat K ∧ pNat y → seq_of (ym_octets T P K o y X Q c) K seq_univ" ym_octets_seq)
				(s #"(pNat K ∧ pNat y) ∧ (ym_shape T excl_no X Q ∧ ((X ⊆ B ∧ Q ⊆ B) ∧ c ⊆ B)) → seq_of (ym_octets T P K o y X Q c) K seq_univ" (by taut s0))
				(a #"bytes_at (ym_octets T P K o y X Q c) i z ↔ word_below K i ∧ ∃ f (word_octet y i f ∧ z = ym_action (ym_label T (ym_octet (pAdd P i)) o f) X Q c)" (!! ym_octets_at f))
				(l #"ym_shape T excl_no X Q ∧ ((X ⊆ B ∧ Q ⊆ B) ∧ c ⊆ B) → (z = ym_action (ym_label T (ym_octet (pAdd P i)) o f) X Q c → ym_good z B c)" (ym_good_label ht ym_octet_set hx hq))
				(m #"ym_shape T excl_no X Q ∧ ((X ⊆ B ∧ Q ⊆ B) ∧ c ⊆ B) → (word_octet y i f ∧ z = ym_action (ym_label T (ym_octet (pAdd P i)) o f) X Q c → ym_good z B c)" (by taut l))
				(n #"ym_shape T excl_no X Q ∧ ((X ⊆ B ∧ Q ⊆ B) ∧ c ⊆ B) → (∃ f (word_octet y i f ∧ z = ym_action (ym_label T (ym_octet (pAdd P i)) o f) X Q c) → ym_good z B c)" (!! opsElim f m))
				(b #"(pNat K ∧ pNat y) ∧ (ym_shape T excl_no X Q ∧ ((X ⊆ B ∧ Q ⊆ B) ∧ c ⊆ B)) → (bytes_at (ym_octets T P K o y X Q c) i z → ym_good z B c)" (by taut a n))
				(!! ym_adds_of i z s b)))
		(theorem F ym_one_seq ((A class) (h #"is_set A")) #"seq_of (bytes_one A) u1 seq_univ"
			(proof
				(w #"v ∈_class seq_univ → seq_of (bytes_one v) (ms mz) seq_univ" seq_oneSeq)
				(o #"ms mz = u1" (Tsuceq (Teqcom (Tadd01 pZeroNat))))
				(o2 #"v = A → ms mz = u1" (La1i o))
				(c #"v = A → (seq_of (bytes_one v) (ms mz) seq_univ ↔ seq_of (bytes_one A) u1 seq_univ)" (by congr))
				(u #"v ∈_class seq_univ" seq_univAt)
				(s0 #"v = A → seq_of (bytes_one A) u1 seq_univ" (by taut w c u))
				(ax_mp h (!! eex v s0))))
		(theorem F ym_adds_one ((bound z set) (G wff) (A B C class) (h #"is_set A") (g #"G → (z = A → ym_good z B C)")) #"G → ym_adds (bytes_one A) u1 B C"
			(proof
				(s #"G → seq_of (bytes_one A) u1 seq_univ" (La1i (ym_one_seq h)))
				(a #"bytes_at (bytes_one A) i z ↔ i = mz ∧ z = A" bytes_oneAt)
				(b #"G → (bytes_at (bytes_one A) i z → ym_good z B C)" (by taut a g))
				(!! ym_adds_of i z s b)))
		# 2 actions
		(theorem F ym_two_at ((R W class) (i v set)) #"bytes_at (ym_two R W) i v ↔ (i = mz ∧ v = R) ∨ (i = u1 ∧ v = W)"
			(proof
				(c #"j = i ∧ w = v → ((j = mz ∧ w = R) ∨ (j = u1 ∧ w = W) ↔ (i = mz ∧ v = R) ∨ (i = u1 ∧ v = W))" (by congr))
				(!! relationAt j w (exp (Lsyl c (anim (bi2i mSetEq) (bi2i mSetEq)))))))
		(theorem F ym_two_below ((i set)) #"word_below u2 i ↔ i = mz ∨ i = u1"
			(proof
				(d #"word_below u2 i ↔ finiteNat i ∧ paLT i u2" Lbiid)
				(f #"finiteNat i → pNat i" indNatCv)
				(f2 #"pNat i → finiteNat i" lit_fin)
				(l #"pNat i ∧ paLT i u2 → i = u1 ∨ paLT i u1" (by lia :cert ((0 1))))
				(o #"pNat i → paLT i (ms mz) → i = mz" ordLtOne)
				(e #"ms mz = u1" (by lia))
				(e2 #"ms mz = u1 → (paLT i (ms mz) ↔ paLT i u1)" (by congr))
				(n0 #"i = mz → (pNat i ↔ pNat mz)" (by congr))
				(n1 #"i = u1 → (pNat i ↔ pNat u1)" (by congr))
				(m0 #"pNat mz" pZeroNat)
				(m1 #"pNat u1" tu1)
				(l0 #"i = mz → (paLT i u2 ↔ paLT mz u2)" (by congr))
				(l1 #"i = u1 → (paLT i u2 ↔ paLT u1 u2)" (by congr))
				(k0 #"paLT mz u2" (by lia))
				(k1 #"paLT u1 u2" (by lia))
				(a #"word_below u2 i → i = mz ∨ i = u1" (by taut d f l o e e2))
				(b #"i = mz ∨ i = u1 → word_below u2 i" (by taut d f2 n0 n1 m0 m1 l0 l1 k0 k1))
				(by taut a b)))
		(theorem F ym_two_some ((R W class) (i set) (bound b set) (hr #"is_set R") (hw #"is_set W")) #"word_below u2 i → ∃ b bytes_at (ym_two R W) i b"
			(proof
				(m #"bytes_at (ym_two R W) i v ↔ (i = mz ∧ v = R) ∨ (i = u1 ∧ v = W)" ym_two_at)
				(a0 #"i = mz ∧ v = R → bytes_at (ym_two R W) i v" (by taut m))
				(a1 #"i = mz ∧ v = R → ∃ b bytes_at (ym_two R W) i b" (by exi a0 v))
				(a2 #"i = mz → ∃ b bytes_at (ym_two R W) i b" (!! opsUse v (La1i hr) a1))
				(b0 #"i = u1 ∧ v = W → bytes_at (ym_two R W) i v" (by taut m))
				(b1 #"i = u1 ∧ v = W → ∃ b bytes_at (ym_two R W) i b" (by exi b0 v))
				(b2 #"i = u1 → ∃ b bytes_at (ym_two R W) i b" (!! opsUse v (La1i hw) b1))
				(d #"word_below u2 i ↔ i = mz ∨ i = u1" ym_two_below)
				(by taut a2 b2 d)))
		(theorem F ym_two_one ((R W class) (i v w set)) #"bytes_at (ym_two R W) i v → bytes_at (ym_two R W) i w → v =s w"
			(proof
				(a #"bytes_at (ym_two R W) i v ↔ (i = mz ∧ v = R) ∨ (i = u1 ∧ v = W)" ym_two_at)
				(b #"bytes_at (ym_two R W) i w ↔ (i = mz ∧ w = R) ∨ (i = u1 ∧ w = W)" ym_two_at)
				(t #"i = mz → i = u1 → mz = u1" Teqtr3)
				(n #"¬ mz = u1" (by lia))
				(e0 #"v = R ∧ w = R → v = w" (mEqTrd anl (opsSym anr)))
				(e1 #"v = W ∧ w = W → v = w" (mEqTrd anl (opsSym anr)))
				(s #"v = w ↔ v =s w" mSetEq)
				(by taut a b t n e0 e1 s)))
		(theorem F ym_two_seq ((R W class) (hr #"is_set R") (hw #"is_set W")) #"seq_of (ym_two R W) u2 seq_univ"
			(proof
				(s0 #"t ∈_class relationClass i b ((i = mz ∧ b = R) ∨ (i = u1 ∧ b = W)) → ∃ i ∃ b zOp i b t" (!! lit_relPairs i b))
				(s1 #"t ∈_class ym_two R W → ∃ i ∃ b zOp i b t" s0)
				(s2 #"∀ t (t ∈_class ym_two R W → ∃ i ∃ b zOp i b t)" (!! ax_gen t s1))
				(o1 #"word_below u2 i → ∃ b bytes_at (ym_two R W) i b" (!! ym_two_some b hr hw))
				(o2 #"∀ i (word_below u2 i → ∃ b bytes_at (ym_two R W) i b)" (!! ax_gen i o1))
				(a #"bytes_at (ym_two R W) i b ↔ (i = mz ∧ b = R) ∨ (i = u1 ∧ b = W)" ym_two_at)
				(d #"word_below u2 i ↔ i = mz ∨ i = u1" ym_two_below)
				(v #"b ∈_class seq_univ" seq_univAt)
				(b1 #"bytes_at (ym_two R W) i b → word_below u2 i ∧ b ∈_class seq_univ" (by taut a d v))
				(b2 #"∀ i ∀ b (bytes_at (ym_two R W) i b → word_below u2 i ∧ b ∈_class seq_univ)" (!! ax_gen i (!! ax_gen b b1)))
				(u #"bytes_at (ym_two R W) i b → bytes_at (ym_two R W) i c → b =s c" ym_two_one)
				(u2 #"∀ i ∀ b ∀ c (bytes_at (ym_two R W) i b → bytes_at (ym_two R W) i c → b =s c)" (!! ax_gen i (!! ax_gen b (!! ax_gen c u))))
				(n #"pNat u2" tu2)
				(e #"pNat u2 ∧ ∀ t (t ∈_class ym_two R W → ∃ i ∃ b zOp i b t) ∧ ∀ i (word_below u2 i → ∃ b bytes_at (ym_two R W) i b) ∧ ∀ i ∀ b (bytes_at (ym_two R W) i b → word_below u2 i ∧ b ∈_class seq_univ) ∧ ∀ i ∀ b ∀ c (bytes_at (ym_two R W) i b → bytes_at (ym_two R W) i c → b =s c) → seq_of (ym_two R W) u2 seq_univ" Lid)
				(by taut n s2 o2 b2 u2 e)))
		(theorem F ym_adds_two ((bound z set) (G wff) (R W B C class) (hr #"is_set R") (hw #"is_set W")
				(g #"G → (z = R → ym_good z B C)") (h #"G → (z = W → ym_good z B C)"))
			#"G → ym_adds (ym_two R W) u2 B C"
			(proof
				(s #"G → seq_of (ym_two R W) u2 seq_univ" (La1i (ym_two_seq hr hw)))
				(a #"bytes_at (ym_two R W) i z ↔ (i = mz ∧ z = R) ∨ (i = u1 ∧ z = W)" ym_two_at)
				(b #"G → (bytes_at (ym_two R W) i z → ym_good z B C)" (by taut a g h))
				(!! ym_adds_of i z s b)))
		(theorem F ym_actions_way ((T P K O X Q C W N class) (y set))
			#"ym_actions T P K O y X Q C W N → (N = K ∧ W = ym_octets T P K O y X Q C) ∨ (N = u1 ∧ W = bytes_one (ym_action (ym_label T (ym_word P K) O y) X Q C))"
			(proof
				(h #"ym_actions T P K O y X Q C W N → (O = ord_na ∧ N = K ∧ W = ym_octets T P K O y X Q C) ∨ (¬ O = ord_na ∧ N = u1 ∧ W = bytes_one (ym_action (ym_label T (ym_word P K) O y) X Q C))" Lid)
				(by taut h)))
		(theorem F ym_adds_actions ((T P K X Q B W N class) (y o c set) (ht #"is_set T") (hx #"is_set X") (hq #"is_set Q"))
			#"ym_actions T P K o y X Q c W N → (pNat K ∧ pNat y) ∧ (ym_shape T excl_no X Q ∧ ((X ⊆ B ∧ Q ⊆ B) ∧ c ⊆ B)) → ym_adds W N B c"
			(proof
				(h #"ym_actions T P K o y X Q c W N → (N = K ∧ W = ym_octets T P K o y X Q c) ∨ (N = u1 ∧ W = bytes_one (ym_action (ym_label T (ym_word P K) o y) X Q c))" ym_actions_way)
				(c1 #"N = K ∧ W = ym_octets T P K o y X Q c → (ym_adds W N B c ↔ ym_adds (ym_octets T P K o y X Q c) K B c)" (by congr))
				(c2 #"N = u1 ∧ W = bytes_one (ym_action (ym_label T (ym_word P K) o y) X Q c) → (ym_adds W N B c ↔ ym_adds (bytes_one (ym_action (ym_label T (ym_word P K) o y) X Q c)) u1 B c)" (by congr))
				(a1 #"(pNat K ∧ pNat y) ∧ (ym_shape T excl_no X Q ∧ ((X ⊆ B ∧ Q ⊆ B) ∧ c ⊆ B)) → ym_adds (ym_octets T P K o y X Q c) K B c" (ym_adds_octets ht hx hq))
				(g #"ym_shape T excl_no X Q ∧ ((X ⊆ B ∧ Q ⊆ B) ∧ c ⊆ B) → (z = ym_action (ym_label T (ym_word P K) o y) X Q c → ym_good z B c)" (ym_good_label ht ym_word_set hx hq))
				(a2 #"ym_shape T excl_no X Q ∧ ((X ⊆ B ∧ Q ⊆ B) ∧ c ⊆ B) → ym_adds (bytes_one (ym_action (ym_label T (ym_word P K) o y) X Q c)) u1 B c" (!! ym_adds_one z ym_action_set g))
				(by taut h c1 c2 a1 a2)))
		# What kind the actions of an access are
		(theorem F ym_kind_set ((K class) (z m x q y set)) #"z = ym_action (pair K m) x q y → ym_of_kind z K"
			(proof
				(a #"z = ym_action (pair K m) x q y → z = ym_action (pair K m) x q y" Lid)
				(by exi a m x q y)))
		(theorem F ym_kind_of ((K M X Q C class) (z set) (hm #"is_set M") (hx #"is_set X") (hq #"is_set Q") (hc #"is_set C")) #"z = ym_action (pair K M) X Q C → ym_of_kind z K"
			(proof
				(a #"z = ym_action (pair K m) x q y → ym_of_kind z K" ym_kind_set)
				(j #"(m = M ∧ x = X) ∧ (q = Q ∧ y = C) → (z = ym_action (pair K m) x q y ↔ z = ym_action (pair K M) X Q C)" (by congr))
				(f #"y = C → q = Q → x = X → m = M → (z = ym_action (pair K M) X Q C → ym_of_kind z K)" (by taut a j))
				(ax_mp hm (!! eex m (ax_mp hx (!! eex x (ax_mp hq (!! eex q (ax_mp hc (!! eex y f))))))))))
		(theorem F ym_kind_label ((T L O V X Q C class) (z set) (hx #"is_set X") (hq #"is_set Q") (hc #"is_set C")) #"z = ym_action (ym_label T L O V) X Q C → ym_of_kind z T"
			(proof (a #"z = ym_action (pair T (pair L (pair O (pair V excl_no)))) X Q C → ym_of_kind z T" (ym_kind_of ym_pair_set hx hq hc)) a))
		(theorem F ym_kind_label_ex ((T L O V X Q C class) (z set) (hx #"is_set X") (hq #"is_set Q") (hc #"is_set C")) #"z = ym_action (ym_label_ex T L O V) X Q C → ym_of_kind z T"
			(proof (a #"z = ym_action (pair T (pair L (pair O (pair V excl_yes)))) X Q C → ym_of_kind z T" (ym_kind_of ym_pair_set hx hq hc)) a))
		(theorem F ym_kind_actions ((T P K O X Q C W N class) (y i z set) (hx #"is_set X") (hq #"is_set Q") (hc #"is_set C"))
			#"ym_actions T P K O y X Q C W N → bytes_at W i z → ym_of_kind z T"
			(proof
				(h #"ym_actions T P K O y X Q C W N → (N = K ∧ W = ym_octets T P K O y X Q C) ∨ (N = u1 ∧ W = bytes_one (ym_action (ym_label T (ym_word P K) O y) X Q C))" ym_actions_way)
				(c1 #"W = ym_octets T P K O y X Q C → (bytes_at W i z ↔ bytes_at (ym_octets T P K O y X Q C) i z)" (by congr))
				(c2 #"W = bytes_one (ym_action (ym_label T (ym_word P K) O y) X Q C) → (bytes_at W i z ↔ bytes_at (bytes_one (ym_action (ym_label T (ym_word P K) O y) X Q C)) i z)" (by congr))
				(a #"bytes_at (ym_octets T P K O y X Q C) i z ↔ word_below K i ∧ ∃ f (word_octet y i f ∧ z = ym_action (ym_label T (ym_octet (pAdd P i)) O f) X Q C)" (!! ym_octets_at f))
				(l #"z = ym_action (ym_label T (ym_octet (pAdd P i)) O f) X Q C → ym_of_kind z T" (ym_kind_label hx hq hc))
				(m #"word_octet y i f ∧ z = ym_action (ym_label T (ym_octet (pAdd P i)) O f) X Q C → ym_of_kind z T" (by taut l))
				(n #"∃ f (word_octet y i f ∧ z = ym_action (ym_label T (ym_octet (pAdd P i)) O f) X Q C) → ym_of_kind z T" (!! eex f m))
				(b #"bytes_at (bytes_one (ym_action (ym_label T (ym_word P K) O y) X Q C)) i z ↔ i = mz ∧ z = ym_action (ym_label T (ym_word P K) O y) X Q C" bytes_oneAt)
				(e #"z = ym_action (ym_label T (ym_word P K) O y) X Q C → ym_of_kind z T" (ym_kind_label hx hq hc))
				(by taut h c1 c2 a n b e)))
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
		# The first `M` of the actions `W` after `N` others, if they are loads
		(theorem F ym_new_loads ((bound j z set) (G wff) (S N W M class) (h #"G → (word_below M j → ∃ z (bytes_at W j z ∧ ym_of_kind z kind_read))"))
			#"G → ym_new N M ⊆ ym_loads (bytes_cat S N W)"
			(proof
				(nc #"p = i → (∃ j (word_below M j ∧ p = pAdd N j) ↔ ∃ j (word_below M j ∧ i = pAdd N j))" (by subst))
				(a #"i ∈ ym_new N M ↔ ∃ j (word_below M j ∧ i = pAdd N j)" (!! in_abs p nc))
				(b #"i ∈ ym_loads (bytes_cat S N W) ↔ ∃ y (bytes_at (bytes_cat S N W) i y ∧ ym_of_kind y kind_read)" (!! ym_loads_at y))
				(g #"bytes_at W j z → pAdd N j = i → bytes_at (bytes_cat S N W) i z" bytes_catAtR)
				(s #"i = pAdd N j → pAdd N j = i" Teqcom)
				(l #"i = pAdd N j ∧ (bytes_at W j z ∧ ym_of_kind z kind_read) → bytes_at (bytes_cat S N W) i z ∧ ym_of_kind z kind_read" (by taut g s))
				(m #"i = pAdd N j ∧ (bytes_at W j z ∧ ym_of_kind z kind_read) → ∃ y (bytes_at (bytes_cat S N W) i y ∧ ym_of_kind y kind_read)" (by exi l z))
				(n #"i = pAdd N j → (∃ z (bytes_at W j z ∧ ym_of_kind z kind_read) → ∃ y (bytes_at (bytes_cat S N W) i y ∧ ym_of_kind y kind_read))" (!! opsElim z (exp m)))
				(u #"G → (word_below M j ∧ i = pAdd N j → ∃ y (bytes_at (bytes_cat S N W) i y ∧ ym_of_kind y kind_read))" (by taut h n))
				(v #"G → (∃ j (word_below M j ∧ i = pAdd N j) → ∃ y (bytes_at (bytes_cat S N W) i y ∧ ym_of_kind y kind_read))" (!! opsElim j u))
				(k #"G → (i ∈ ym_new N M → i ∈ ym_loads (bytes_cat S N W))" (by taut a b v))
				(!! iald i k)))
		(theorem F ym_ctrl_adds ((W M B class) (c i z set)) #"ym_adds W M B c → bytes_at W i z → ym_ctrl z = c"
			(proof
				(d #"ym_adds W M B c → seq_of W M seq_univ ∧ (bytes_at W i z → ym_good z B c)" ym_adds_at)
				(g #"ym_good z B c → ym_action_ok z B c ∧ ym_ctrl z = c" Lid)
				(by taut d g)))
		(theorem F ym_ctrl_ok ((B C class) (z set)) #"ym_action_ok z B C → ym_ctrl z ⊆ C"
			(proof
				(t #"z = ym_action (pair k (pair l (pair o (pair v e)))) x q y → is_set (pair k (pair l (pair o (pair v e)))) → ym_ctrl z = y" ym_ctrl_label)
				(s #"is_set (pair k (pair l (pair o (pair v e))))" ym_pair_set)
				(r #"y ⊆ C → ym_ctrl z = y → ym_ctrl z ⊆ C" ym_sub_eq)
				(f #"z = ym_action (pair k (pair l (pair o (pair v e)))) x q y ∧ ym_shape k e x q ∧ ((x ⊆ B ∧ q ⊆ B) ∧ (y ⊆ B ∧ y ⊆ C)) → ym_ctrl z ⊆ C" (by taut t s r))
				(!! ym_action_ok_use k l o v e x q y f)))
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
		(theorem F ym_append ((D S N W M E class) (c set))
			#"(ym_deps_ok D c S N ∧ ym_adds W M (ym_loads S) c) ∧ range_class E ⊆ ym_loads (bytes_cat S N W) → ym_deps_ok E c (bytes_cat S N W) (pAdd N M)"
			(proof
				(s1 #"ym_deps_ok D c S N → seq_of S N seq_univ ∧ (range_class D ⊆ ym_loads S ∧ c ⊆ ym_loads S)" ym_ok_seq)
				(s2 #"ym_adds W M (ym_loads S) c → seq_of W M seq_univ ∧ (bytes_at W j z → ym_good z (ym_loads S) c)" ym_adds_at)
				(s3 #"seq_of S N seq_univ → seq_of W M seq_univ → seq_of (bytes_cat S N W) (pAdd N M) seq_univ" seq_catSeq)
				(lc #"ym_loads S ⊆ ym_loads (bytes_cat S N W)" ym_loads_cat)
				(lt #"c ⊆ ym_loads S ∧ ym_loads S ⊆ ym_loads (bytes_cat S N W) → c ⊆ ym_loads (bytes_cat S N W)" sub_trans)
				(s #"(ym_deps_ok D c S N ∧ ym_adds W M (ym_loads S) c) ∧ range_class E ⊆ ym_loads (bytes_cat S N W) → seq_of (bytes_cat S N W) (pAdd N M) seq_univ ∧ (range_class E ⊆ ym_loads (bytes_cat S N W) ∧ c ⊆ ym_loads (bytes_cat S N W))" (by taut s1 s2 s3 lc lt))
				(sp #"bytes_at (bytes_cat S N W) i z ↔ bytes_at S i z ∨ ∃ j (bytes_at W j z ∧ pAdd N j = i)" (!! bytes_catAt j))
				(a1 #"ym_deps_ok D c S N → bytes_at S i z → ym_action_ok z (ym_before S i) c" ym_ok_action)
				(a2 #"ym_before S i ⊆ ym_before (bytes_cat S N W) i" ym_before_cat)
				(a3 #"c ⊆ c" sub_refl)
				(a4 #"ym_before S i ⊆ ym_before (bytes_cat S N W) i ∧ c ⊆ c → ym_action_ok z (ym_before S i) c → ym_action_ok z (ym_before (bytes_cat S N W) i) c" ym_action_ok_mono)
				(b1 #"(seq_of S N seq_univ ∧ seq_of W M seq_univ) ∧ (bytes_at W j z ∧ pAdd N j = i) → ym_loads S ⊆ ym_before (bytes_cat S N W) i" ym_before_new)
				(b2 #"ym_loads S ⊆ ym_before (bytes_cat S N W) i ∧ c ⊆ c → ym_action_ok z (ym_loads S) c → ym_action_ok z (ym_before (bytes_cat S N W) i) c" ym_action_ok_mono)
				(b3 #"ym_good z (ym_loads S) c → ym_action_ok z (ym_loads S) c ∧ ym_ctrl z = c" Lid)
				(b #"ym_deps_ok D c S N ∧ ym_adds W M (ym_loads S) c → (bytes_at W j z ∧ pAdd N j = i → ym_action_ok z (ym_before (bytes_cat S N W) i) c)" (by taut s1 s2 b1 b2 b3 a3))
				(bb #"ym_deps_ok D c S N ∧ ym_adds W M (ym_loads S) c → (∃ j (bytes_at W j z ∧ pAdd N j = i) → ym_action_ok z (ym_before (bytes_cat S N W) i) c)" (!! opsElim j b))
				(a #"(ym_deps_ok D c S N ∧ ym_adds W M (ym_loads S) c) ∧ range_class E ⊆ ym_loads (bytes_cat S N W) → (bytes_at (bytes_cat S N W) i z → ym_action_ok z (ym_before (bytes_cat S N W) i) c)" (by taut sp a1 a2 a3 a4 bb))
				(sy #"bytes_at (bytes_cat S N W) i y ↔ bytes_at S i y ∨ ∃ p (bytes_at W p y ∧ pAdd N p = i)" (!! bytes_catAt p))
				(sz #"bytes_at (bytes_cat S N W) j z ↔ bytes_at S j z ∨ ∃ p (bytes_at W p z ∧ pAdd N p = j)" (!! bytes_catAt p))
				(y1 #"ym_deps_ok D c S N → bytes_at S i y → ym_action_ok y (ym_before S i) c" ym_ok_action)
				(y2 #"ym_action_ok y (ym_before S i) c → ym_ctrl y ⊆ c" ym_ctrl_ok)
				(y3 #"ym_adds W M (ym_loads S) c → bytes_at W p y → ym_ctrl y = c" ym_ctrl_adds)
				(y4 #"ym_ctrl y = c → ym_ctrl y ⊆ c" sub_of_eq)
				(y5 #"ym_adds W M (ym_loads S) c → (bytes_at W p y ∧ pAdd N p = i → ym_ctrl y ⊆ c)" (by taut y3 y4))
				(y6 #"ym_adds W M (ym_loads S) c → (∃ p (bytes_at W p y ∧ pAdd N p = i) → ym_ctrl y ⊆ c)" (!! opsElim p y5))
				(ay #"ym_deps_ok D c S N ∧ ym_adds W M (ym_loads S) c → (bytes_at (bytes_cat S N W) i y → ym_ctrl y ⊆ c)" (by taut sy y1 y2 y6))
				(o #"ym_deps_ok D c S N → bytes_at S i y ∧ bytes_at S j z ∧ paLT i j → ym_ctrl y ⊆ ym_ctrl z" ym_ok_ctrl)
				(n0 #"ym_adds W M (ym_loads S) c → bytes_at W p z → ym_ctrl z = c" ym_ctrl_adds)
				(n1 #"ym_adds W M (ym_loads S) c → (bytes_at W p z ∧ pAdd N p = j → ym_ctrl z = c)" (by taut n0))
				(n2 #"ym_adds W M (ym_loads S) c → (∃ p (bytes_at W p z ∧ pAdd N p = j) → ym_ctrl z = c)" (!! opsElim p n1))
				(n3 #"ym_ctrl z = c → (ym_ctrl y ⊆ ym_ctrl z ↔ ym_ctrl y ⊆ c)" (by congr))
				(r0 #"(seq_of S N seq_univ ∧ seq_of W M seq_univ) ∧ (bytes_at W p y ∧ pAdd N p = i) → bytes_at S j z → ¬ paLT i j" ym_new_late)
				(r1 #"seq_of S N seq_univ ∧ seq_of W M seq_univ → (bytes_at W p y ∧ pAdd N p = i → bytes_at S j z → ¬ paLT i j)" (by taut r0))
				(r2 #"seq_of S N seq_univ ∧ seq_of W M seq_univ → (∃ p (bytes_at W p y ∧ pAdd N p = i) → bytes_at S j z → ¬ paLT i j)" (!! opsElim p r1))
				(s4 #"ym_adds W M (ym_loads S) c → seq_of W M seq_univ" (by taut s2))
				(d #"(ym_deps_ok D c S N ∧ ym_adds W M (ym_loads S) c) ∧ range_class E ⊆ ym_loads (bytes_cat S N W) → (bytes_at (bytes_cat S N W) i y ∧ bytes_at (bytes_cat S N W) j z ∧ paLT i j → ym_ctrl y ⊆ ym_ctrl z)" (by taut s1 s4 sy sz ay o n2 n3 r2))
				(!! ym_ok_of i j y z s a d)))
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
		(theorem F ym_let_quiet ((R G E class) (u d c t n x j set)) #"ym_deps_ok d c t n → R ⊆ range_class d ∧ u = ym_state G (ym_deps_set d x R) c E t n j → ym_inv u"
			(proof
				(s #"ym_deps_ok d c t n → seq_of t n seq_univ ∧ (range_class d ⊆ ym_loads t ∧ c ⊆ ym_loads t)" ym_ok_seq)
				(r #"R ⊆ range_class d ∧ range_class d ⊆ ym_loads t → R ⊆ ym_loads t" sub_trans)
				(m #"range_class d ⊆ ym_loads t ∧ R ⊆ ym_loads t → range_class (ym_deps_set d x R) ⊆ ym_loads t" ym_set_range)
				(c0 #"c ⊆ c" sub_refl)
				(q #"ym_deps_ok d c t n ∧ ((range_class (ym_deps_set d x R) ⊆ ym_loads t ∧ c ⊆ ym_loads t) ∧ c ⊆ c) → ym_deps_ok (ym_deps_set d x R) c t n" ym_quiet)
				(i #"ym_deps_ok (ym_deps_set d x R) c t n ∧ u = ym_state G (ym_deps_set d x R) c E t n j → ym_inv u" (ym_inv_of set_is_set))
				(by taut s r m c0 q i)))
		(theorem F ym_deps_in ((d c t n a set)) #"ym_deps_ok d c t n → ym_deps d a ⊆ ym_loads t ∧ c ⊆ ym_loads t"
			(proof
				(s #"ym_deps_ok d c t n → seq_of t n seq_univ ∧ (range_class d ⊆ ym_loads t ∧ c ⊆ ym_loads t)" ym_ok_seq)
				(e #"ym_deps d a ⊆ range_class d" ym_deps_range)
				(r #"ym_deps d a ⊆ range_class d ∧ range_class d ⊆ ym_loads t → ym_deps d a ⊆ ym_loads t" sub_trans)
				(by taut s e r)))
		(theorem F ym_range_cat ((W t n class) (d c set)) #"ym_deps_ok d c t n → range_class d ⊆ ym_loads (bytes_cat t n W)"
			(proof
				(s #"ym_deps_ok d c t n → seq_of t n seq_univ ∧ (range_class d ⊆ ym_loads t ∧ c ⊆ ym_loads t)" ym_ok_seq)
				(lc #"ym_loads t ⊆ ym_loads (bytes_cat t n W)" ym_loads_cat)
				(lt #"range_class d ⊆ ym_loads t ∧ ym_loads t ⊆ ym_loads (bytes_cat t n W) → range_class d ⊆ ym_loads (bytes_cat t n W)" sub_trans)
				(by taut s lc lt)))
		# The actions `W`, the first `I` of which are loads that make the new name
		(theorem F ym_let_adds ((G W M I class) (u d c e t n x j set))
			#"ym_deps_ok d c t n → (ym_adds W M (ym_loads t) c ∧ ym_new n I ⊆ ym_loads (bytes_cat t n W)) ∧ u = ym_state G (ym_deps_set d x (ym_new n I)) c e (bytes_cat t n W) (pAdd n M) j → ym_inv u"
			(proof
				(s #"ym_deps_ok d c t n → range_class d ⊆ ym_loads (bytes_cat t n W)" ym_range_cat)
				(r #"range_class d ⊆ ym_loads (bytes_cat t n W) ∧ ym_new n I ⊆ ym_loads (bytes_cat t n W) → range_class (ym_deps_set d x (ym_new n I)) ⊆ ym_loads (bytes_cat t n W)" ym_set_range)
				(f #"(ym_deps_ok d c t n ∧ ym_adds W M (ym_loads t) c) ∧ range_class (ym_deps_set d x (ym_new n I)) ⊆ ym_loads (bytes_cat t n W) → ym_deps_ok (ym_deps_set d x (ym_new n I)) c (bytes_cat t n W) (pAdd n M)" ym_append)
				(i #"ym_deps_ok (ym_deps_set d x (ym_new n I)) c (bytes_cat t n W) (pAdd n M) ∧ u = ym_state G (ym_deps_set d x (ym_new n I)) c e (bytes_cat t n W) (pAdd n M) j → ym_inv u" (ym_inv_of set_is_set))
				(by taut s r f i)))
		(theorem F ym_do_adds ((W M class) (u g d c e t n j set))
			#"ym_deps_ok d c t n → ym_adds W M (ym_loads t) c ∧ u = ym_state g d c e (bytes_cat t n W) (pAdd n M) j → ym_inv u"
			(proof
				(s #"ym_deps_ok d c t n → range_class d ⊆ ym_loads (bytes_cat t n W)" ym_range_cat)
				(f #"(ym_deps_ok d c t n ∧ ym_adds W M (ym_loads t) c) ∧ range_class d ⊆ ym_loads (bytes_cat t n W) → ym_deps_ok d c (bytes_cat t n W) (pAdd n M)" ym_append)
				(i #"ym_deps_ok d c (bytes_cat t n W) (pAdd n M) ∧ u = ym_state g d c e (bytes_cat t n W) (pAdd n M) j → ym_inv u" (ym_inv_of set_is_set))
				(by taut s f i)))
		(theorem F ym_let_load ((G class) (u d c e t n x j a p k o y w m l set))
			#"ym_deps_ok d c t n → ym_access p k l o → yb_bits (pMul u8 k) y ∧ ym_actions kind_read p k o y empty_class (ym_deps d a) c w m ∧ u = ym_state G (ym_deps_set d x (ym_new n m)) c e (bytes_cat t n w) (pAdd n m) j → ym_inv u"
			(proof
				(nk #"ym_access p k l o → pNat k" ym_access_nat)
				(v #"ym_deps_ok d c t n → ym_deps d a ⊆ ym_loads t ∧ c ⊆ ym_loads t" ym_deps_in)
				(e0 #"empty_class ⊆ ym_loads t" empty_sub)
				(k0 #"kind_read = kind_read" mEqId)
				(k1 #"empty_class = empty_class" mEqId)
				(h #"ym_shape kind_read excl_no empty_class (ym_deps d a)" (by taut k0 k1 (ym_shape kind_read excl_no empty_class (ym_deps d a))))
				(b0 #"ym_actions kind_read p k o y empty_class (ym_deps d a) c w m → (pNat k ∧ pNat y) ∧ (ym_shape kind_read excl_no empty_class (ym_deps d a) ∧ ((empty_class ⊆ ym_loads t ∧ ym_deps d a ⊆ ym_loads t) ∧ c ⊆ ym_loads t)) → ym_adds w m (ym_loads t) c"
					(ym_adds_actions ym_read_set empty_is_set ym_deps_set_is_set))
				(b #"ym_deps_ok d c t n → ym_access p k l o → yb_bits (pMul u8 k) y ∧ ym_actions kind_read p k o y empty_class (ym_deps d a) c w m → ym_adds w m (ym_loads t) c" (by taut nk v e0 h b0 (yb_bits (pMul u8 k) y)))
				(q #"ym_adds w m (ym_loads t) c → seq_of w m seq_univ ∧ (bytes_at w i z → ym_good z (ym_loads t) c)" ym_adds_at)
				(r #"seq_of w m seq_univ → word_below m i → ∃ z bytes_at w i z" (!! seq_total z))
				(o1 #"ym_actions kind_read p k o y empty_class (ym_deps d a) c w m → bytes_at w i z → ym_of_kind z kind_read" (ym_kind_actions empty_is_set ym_deps_set_is_set set_is_set))
				(o2 #"ym_actions kind_read p k o y empty_class (ym_deps d a) c w m → (bytes_at w i z → bytes_at w i z ∧ ym_of_kind z kind_read)" (by taut o1))
				(o3 #"ym_actions kind_read p k o y empty_class (ym_deps d a) c w m → (∃ z bytes_at w i z → ∃ z (bytes_at w i z ∧ ym_of_kind z kind_read))" (!! eximd z o2))
				(o4 #"ym_adds w m (ym_loads t) c ∧ ym_actions kind_read p k o y empty_class (ym_deps d a) c w m → (word_below m i → ∃ z (bytes_at w i z ∧ ym_of_kind z kind_read))" (by taut q r o3))
				(nw #"ym_adds w m (ym_loads t) c ∧ ym_actions kind_read p k o y empty_class (ym_deps d a) c w m → ym_new n m ⊆ ym_loads (bytes_cat t n w)" (!! ym_new_loads i z o4))
				(f #"ym_deps_ok d c t n → (ym_adds w m (ym_loads t) c ∧ ym_new n m ⊆ ym_loads (bytes_cat t n w)) ∧ u = ym_state G (ym_deps_set d x (ym_new n m)) c e (bytes_cat t n w) (pAdd n m) j → ym_inv u" ym_let_adds)
				(by taut b nw f)))
		(theorem F ym_do_store ((u g d c e t n j a b p k o y w m l set))
			#"ym_deps_ok d c t n → ym_access p k l o → yb_bits (pMul u8 k) y → ym_actions kind_write p k o y (ym_deps d b) (ym_deps d a) c w m ∧ u = ym_state g d c e (bytes_cat t n w) (pAdd n m) j → ym_inv u"
			(proof
				(nk #"ym_access p k l o → pNat k" ym_access_nat)
				(v1 #"ym_deps_ok d c t n → ym_deps d a ⊆ ym_loads t ∧ c ⊆ ym_loads t" ym_deps_in)
				(v2 #"ym_deps_ok d c t n → ym_deps d b ⊆ ym_loads t ∧ c ⊆ ym_loads t" ym_deps_in)
				(k0 #"kind_write = kind_write" mEqId)
				(h #"ym_shape kind_write excl_no (ym_deps d b) (ym_deps d a)" (by taut k0 (ym_shape kind_write excl_no (ym_deps d b) (ym_deps d a))))
				(b0 #"ym_actions kind_write p k o y (ym_deps d b) (ym_deps d a) c w m → (pNat k ∧ pNat y) ∧ (ym_shape kind_write excl_no (ym_deps d b) (ym_deps d a) ∧ ((ym_deps d b ⊆ ym_loads t ∧ ym_deps d a ⊆ ym_loads t) ∧ c ⊆ ym_loads t)) → ym_adds w m (ym_loads t) c"
					(ym_adds_actions ym_write_set ym_deps_set_is_set ym_deps_set_is_set))
				(f #"ym_deps_ok d c t n → ym_adds w m (ym_loads t) c ∧ u = ym_state g d c e (bytes_cat t n w) (pAdd n m) j → ym_inv u" ym_do_adds)
				(by taut nk (yb_bits (pMul u8 k) y) v1 v2 h b0 f)))
		# The 1 or 2 actions `Q` of an update, the 1st of which is a load
		(def F local ym_ex ((T P K O Y D A C class)) class #"ym_action (ym_label_ex T (ym_word P K) O Y) D A C")
		(def F local ym_rmw_way ((F D C A K B P Y H M Q class) (dummy t o r w z set)) wff
			#"∃ t ∃ o ∃ r ∃ w ∃ z ((F = ym_rmw t A K B o ∧ ym_update_orders o r w ∧ ym_combine t (pMul u8 K) Y H z) ∧ (M = u2 ∧ Q = ym_two (ym_ex kind_read P K r Y empty_class (ym_deps D A) C) (ym_ex kind_write P K w z (ym_deps D B) (ym_deps D A) C)))")
		(def F local ym_cas_does ((D C2 C A K B P Y H Z R W T M Q class)) wff
			#"(Y = H ∧ M = u2 ∧ Q = ym_two (ym_ex kind_read P K R Y (ym_deps D B) (ym_deps D A) C) (ym_ex kind_write P K W Z (ym_deps D C2) (ym_deps D A) C)) ∨ (¬ Y = H ∧ M = u1 ∧ Q = bytes_one (ym_ex kind_read P K T Y (ym_deps D B) (ym_deps D A) C))")
		(def F local ym_cas_way ((G F D C A K B P Y H M Q class) (dummy c o t z r w set)) wff
			#"∃ c ∃ o ∃ t ∃ z ((F = ym_cas A K B c o t ∧ (t = ord_rlx ∨ t = ord_acq)) ∧ (yb_at G c (yb_bv (pMul u8 K)) z ∧ yb_bits (pMul u8 K) z ∧ ∃ r ∃ w (ym_update_orders o r w ∧ ym_cas_does D c C A K B P Y H z r w t M Q)))")
		(theorem F ym_update_ways ((M G D C E S N X F J U class) (bound a k b p y h m q set))
			#"ym_update_step M G D C E S N X F J U ↔ ∃ a ∃ k ∃ b ∃ p ∃ y ∃ h ((yb_at G a (yb_bv u40) p ∧ yb_at G b (yb_bv (pMul u8 k)) h) ∧ (ym_access p k k ord_rlx ∧ ym_mapped M p k) ∧ yb_bits (pMul u8 k) y ∧ ∃ m ∃ q ((ym_rmw_way F D C a k b p y h m q ∨ ym_cas_way G F D C a k b p y h m q) ∧ U = ym_state (yb_set G X (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set D X (ym_new N u1)) C E (bytes_cat S N q) (pAdd N m) J))"
			(proof Lbiid))
		(def F local ym_updated ((M Q S N C class)) wff #"ym_adds Q M (ym_loads S) C ∧ ym_new N u1 ⊆ ym_loads (bytes_cat S N Q)")
		(theorem F ym_below_one ((i set)) #"word_below u1 i → i = mz"
			(proof
				(o #"pNat i → paLT i (ms mz) → i = mz" ordLtOne)
				(e #"ms mz = u1" (by lia))
				(c #"ms mz = u1 → (paLT i (ms mz) ↔ paLT i u1)" (by congr))
				(f #"finiteNat i → pNat i" indNatCv)
				(d #"word_below u1 i → finiteNat i ∧ paLT i u1" Lid)
				(by taut o e c f d)))
		(theorem F ym_first_load ((bound i z set) (Q A t n class) (hs #"is_set A") (h #"i = mz ∧ z = A → bytes_at Q i z ∧ ym_of_kind z kind_read"))
			#"ym_new n u1 ⊆ ym_loads (bytes_cat t n Q)"
			(proof
				(o #"word_below u1 i → i = mz" ym_below_one)
				(a #"z = A ∧ word_below u1 i → bytes_at Q i z ∧ ym_of_kind z kind_read" (by taut o h))
				(b #"z = A ∧ word_below u1 i → ∃ y (bytes_at Q i y ∧ ym_of_kind y kind_read)" (by exi a z))
				(d #"T. → (word_below u1 i → ∃ y (bytes_at Q i y ∧ ym_of_kind y kind_read))" (La1i (ax_mp hs (!! eex z (exp b)))))
				(ax_mp tru (!! ym_new_loads i y d))))
		(theorem F ym_good_ex ((T X class) (z o v p k d a c t n set) (ht #"is_set T") (hx #"is_set X"))
			#"ym_deps_ok d c t n → X ⊆ ym_loads t ∧ ym_shape T excl_yes X (ym_deps d a) → (z = ym_ex T p k o v X (ym_deps d a) c → ym_good z (ym_loads t) c)"
			(proof
				(g #"ym_shape T excl_yes X (ym_deps d a) ∧ ((X ⊆ ym_loads t ∧ ym_deps d a ⊆ ym_loads t) ∧ c ⊆ ym_loads t) → (z = ym_action (ym_label_ex T (ym_word p k) o v) X (ym_deps d a) c → ym_good z (ym_loads t) c)" (ym_good_label_ex ht ym_word_set hx ym_deps_set_is_set))
				(i #"z = ym_ex T p k o v X (ym_deps d a) c → z = ym_action (ym_label_ex T (ym_word p k) o v) X (ym_deps d a) c" Lid)
				(s #"ym_deps_ok d c t n → ym_deps d a ⊆ ym_loads t ∧ c ⊆ ym_loads t" ym_deps_in)
				(by taut g i s)))
		(theorem F ym_good_read ((X class) (z o v p k d a c t n set) (hx #"is_set X"))
			#"ym_deps_ok d c t n → X ⊆ ym_loads t → (z = ym_ex kind_read p k o v X (ym_deps d a) c → ym_good z (ym_loads t) c)"
			(proof
				(g #"ym_deps_ok d c t n → X ⊆ ym_loads t ∧ ym_shape kind_read excl_yes X (ym_deps d a) → (z = ym_ex kind_read p k o v X (ym_deps d a) c → ym_good z (ym_loads t) c)" (ym_good_ex ym_read_set hx))
				(k0 #"kind_read = kind_read" mEqId)
				(k1 #"excl_yes = excl_yes" mEqId)
				(h #"ym_shape kind_read excl_yes X (ym_deps d a)" (by taut k0 k1 (ym_shape kind_read excl_yes X (ym_deps d a))))
				(by taut g h)))
		(theorem F ym_kind_read ((X class) (z o v p k d a c set) (hx #"is_set X")) #"z = ym_ex kind_read p k o v X (ym_deps d a) c → ym_of_kind z kind_read"
			(proof (h #"z = ym_action (ym_label_ex kind_read (ym_word p k) o v) X (ym_deps d a) c → ym_of_kind z kind_read" (ym_kind_label_ex hx ym_deps_set_is_set set_is_set)) h))
		(theorem F ym_two_updated ((X V class) (d c t n a p k r w y z set) (hx #"is_set X") (hv #"is_set V"))
			#"ym_deps_ok d c t n → X ⊆ ym_loads t ∧ V ⊆ ym_loads t → ym_updated u2 (ym_two (ym_ex kind_read p k r y X (ym_deps d a) c) (ym_ex kind_write p k w z V (ym_deps d a) c)) t n c"
			(proof
				(a1 #"ym_deps_ok d c t n → X ⊆ ym_loads t → (i = ym_ex kind_read p k r y X (ym_deps d a) c → ym_good i (ym_loads t) c)" (ym_good_read hx))
				(k0 #"kind_write = kind_write" mEqId)
				(h #"ym_shape kind_write excl_yes V (ym_deps d a)" (by taut k0 (ym_shape kind_write excl_yes V (ym_deps d a))))
				(a2 #"ym_deps_ok d c t n → V ⊆ ym_loads t ∧ ym_shape kind_write excl_yes V (ym_deps d a) → (i = ym_ex kind_write p k w z V (ym_deps d a) c → ym_good i (ym_loads t) c)" (ym_good_ex ym_write_set hv))
				(b1 #"ym_deps_ok d c t n ∧ (X ⊆ ym_loads t ∧ V ⊆ ym_loads t) → (i = ym_ex kind_read p k r y X (ym_deps d a) c → ym_good i (ym_loads t) c)" (by taut a1))
				(b2 #"ym_deps_ok d c t n ∧ (X ⊆ ym_loads t ∧ V ⊆ ym_loads t) → (i = ym_ex kind_write p k w z V (ym_deps d a) c → ym_good i (ym_loads t) c)" (by taut a2 h))
				(e #"ym_deps_ok d c t n ∧ (X ⊆ ym_loads t ∧ V ⊆ ym_loads t) → ym_adds (ym_two (ym_ex kind_read p k r y X (ym_deps d a) c) (ym_ex kind_write p k w z V (ym_deps d a) c)) u2 (ym_loads t) c" (!! ym_adds_two i ym_action_set ym_action_set b1 b2))
				(m #"bytes_at (ym_two (ym_ex kind_read p k r y X (ym_deps d a) c) (ym_ex kind_write p k w z V (ym_deps d a) c)) j i ↔ (j = mz ∧ i = ym_ex kind_read p k r y X (ym_deps d a) c) ∨ (j = u1 ∧ i = ym_ex kind_write p k w z V (ym_deps d a) c)" ym_two_at)
				(q #"i = ym_ex kind_read p k r y X (ym_deps d a) c → ym_of_kind i kind_read" (ym_kind_read hx))
				(f #"j = mz ∧ i = ym_ex kind_read p k r y X (ym_deps d a) c → bytes_at (ym_two (ym_ex kind_read p k r y X (ym_deps d a) c) (ym_ex kind_write p k w z V (ym_deps d a) c)) j i ∧ ym_of_kind i kind_read" (by taut m q))
				(g #"ym_new n u1 ⊆ ym_loads (bytes_cat t n (ym_two (ym_ex kind_read p k r y X (ym_deps d a) c) (ym_ex kind_write p k w z V (ym_deps d a) c)))" (!! ym_first_load j i ym_action_set f))
				(by taut e g (ym_updated u2 (ym_two (ym_ex kind_read p k r y X (ym_deps d a) c) (ym_ex kind_write p k w z V (ym_deps d a) c)) t n c))))
		(theorem F ym_one_updated ((X class) (d c t n a p k r y set) (hx #"is_set X"))
			#"ym_deps_ok d c t n → X ⊆ ym_loads t → ym_updated u1 (bytes_one (ym_ex kind_read p k r y X (ym_deps d a) c)) t n c"
			(proof
				(a1 #"ym_deps_ok d c t n → X ⊆ ym_loads t → (i = ym_ex kind_read p k r y X (ym_deps d a) c → ym_good i (ym_loads t) c)" (ym_good_read hx))
				(b1 #"ym_deps_ok d c t n ∧ X ⊆ ym_loads t → (i = ym_ex kind_read p k r y X (ym_deps d a) c → ym_good i (ym_loads t) c)" (by taut a1))
				(e #"ym_deps_ok d c t n ∧ X ⊆ ym_loads t → ym_adds (bytes_one (ym_ex kind_read p k r y X (ym_deps d a) c)) u1 (ym_loads t) c" (!! ym_adds_one i ym_action_set b1))
				(m #"bytes_at (bytes_one (ym_ex kind_read p k r y X (ym_deps d a) c)) j i ↔ j = mz ∧ i = ym_ex kind_read p k r y X (ym_deps d a) c" bytes_oneAt)
				(q #"i = ym_ex kind_read p k r y X (ym_deps d a) c → ym_of_kind i kind_read" (ym_kind_read hx))
				(f #"j = mz ∧ i = ym_ex kind_read p k r y X (ym_deps d a) c → bytes_at (bytes_one (ym_ex kind_read p k r y X (ym_deps d a) c)) j i ∧ ym_of_kind i kind_read" (by taut m q))
				(g #"ym_new n u1 ⊆ ym_loads (bytes_cat t n (bytes_one (ym_ex kind_read p k r y X (ym_deps d a) c)))" (!! ym_first_load j i ym_action_set f))
				(by taut e g (ym_updated u1 (bytes_one (ym_ex kind_read p k r y X (ym_deps d a) c)) t n c))))
		(theorem F ym_rmw_updated ((d c t n f a k b p y h m q set)) #"ym_deps_ok d c t n → ym_rmw_way f d c a k b p y h m q → ym_updated m q t n c"
			(proof
				(e #"empty_class ⊆ ym_loads t" empty_sub)
				(s #"ym_deps_ok d c t n → ym_deps d b ⊆ ym_loads t ∧ c ⊆ ym_loads t" ym_deps_in)
				(u #"ym_deps_ok d c t n → empty_class ⊆ ym_loads t ∧ ym_deps d b ⊆ ym_loads t → ym_updated u2 (ym_two (ym_ex kind_read p k r y empty_class (ym_deps d a) c) (ym_ex kind_write p k w z (ym_deps d b) (ym_deps d a) c)) t n c"
					(ym_two_updated empty_is_set ym_deps_set_is_set))
				(j #"m = u2 ∧ q = ym_two (ym_ex kind_read p k r y empty_class (ym_deps d a) c) (ym_ex kind_write p k w z (ym_deps d b) (ym_deps d a) c) → (ym_updated m q t n c ↔ ym_updated u2 (ym_two (ym_ex kind_read p k r y empty_class (ym_deps d a) c) (ym_ex kind_write p k w z (ym_deps d b) (ym_deps d a) c)) t n c)" (by congr))
				(g #"ym_deps_ok d c t n → ((f = ym_rmw t1 a k b o ∧ ym_update_orders o r w ∧ ym_combine t1 (pMul u8 k) y h z) ∧ (m = u2 ∧ q = ym_two (ym_ex kind_read p k r y empty_class (ym_deps d a) c) (ym_ex kind_write p k w z (ym_deps d b) (ym_deps d a) c)) → ym_updated m q t n c)" (by taut e s u j))
				(!! opsElim t1 (!! opsElim o (!! opsElim r (!! opsElim w (!! opsElim z g)))))))
		(theorem F ym_cas_updated0 ((d c2 c t n a k b p y h z r w o m q set)) #"ym_deps_ok d c t n → ym_cas_does d c2 c a k b p y h z r w o m q → ym_updated m q t n c"
			(proof
				(s #"ym_deps_ok d c t n → ym_deps d b ⊆ ym_loads t ∧ c ⊆ ym_loads t" ym_deps_in)
				(s2 #"ym_deps_ok d c t n → ym_deps d c2 ⊆ ym_loads t ∧ c ⊆ ym_loads t" ym_deps_in)
				(u #"ym_deps_ok d c t n → ym_deps d b ⊆ ym_loads t ∧ ym_deps d c2 ⊆ ym_loads t → ym_updated u2 (ym_two (ym_ex kind_read p k r y (ym_deps d b) (ym_deps d a) c) (ym_ex kind_write p k w z (ym_deps d c2) (ym_deps d a) c)) t n c"
					(ym_two_updated ym_deps_set_is_set ym_deps_set_is_set))
				(u1 #"ym_deps_ok d c t n → ym_deps d b ⊆ ym_loads t → ym_updated u1 (bytes_one (ym_ex kind_read p k o y (ym_deps d b) (ym_deps d a) c)) t n c" (ym_one_updated ym_deps_set_is_set))
				(j #"m = u2 ∧ q = ym_two (ym_ex kind_read p k r y (ym_deps d b) (ym_deps d a) c) (ym_ex kind_write p k w z (ym_deps d c2) (ym_deps d a) c) → (ym_updated m q t n c ↔ ym_updated u2 (ym_two (ym_ex kind_read p k r y (ym_deps d b) (ym_deps d a) c) (ym_ex kind_write p k w z (ym_deps d c2) (ym_deps d a) c)) t n c)" (by congr))
				(j1 #"m = u1 ∧ q = bytes_one (ym_ex kind_read p k o y (ym_deps d b) (ym_deps d a) c) → (ym_updated m q t n c ↔ ym_updated u1 (bytes_one (ym_ex kind_read p k o y (ym_deps d b) (ym_deps d a) c)) t n c)" (by congr))
				(by taut s s2 u u1 j j1 (ym_cas_does d c2 c a k b p y h z r w o m q))))
		(theorem F ym_cas_updated ((g d c t n f a k b p y h m q set)) #"ym_deps_ok d c t n → ym_cas_way g f d c a k b p y h m q → ym_updated m q t n c"
			(proof
				(i #"ym_deps_ok d c t n → ym_cas_does d c2 c a k b p y h z r w t1 m q → ym_updated m q t n c" ym_cas_updated0)
				(l #"ym_deps_ok d c t n → (ym_update_orders o r w ∧ ym_cas_does d c2 c a k b p y h z r w t1 m q → ym_updated m q t n c)" (by taut i))
				(l2 #"ym_deps_ok d c t n → (∃ r ∃ w (ym_update_orders o r w ∧ ym_cas_does d c2 c a k b p y h z r w t1 m q) → ym_updated m q t n c)" (!! opsElim r (!! opsElim w l)))
				(l3 #"ym_deps_ok d c t n → ((f = ym_cas a k b c2 o t1 ∧ (t1 = ord_rlx ∨ t1 = ord_acq)) ∧ (yb_at g c2 (yb_bv (pMul u8 k)) z ∧ yb_bits (pMul u8 k) z ∧ ∃ r ∃ w (ym_update_orders o r w ∧ ym_cas_does d c2 c a k b p y h z r w t1 m q)) → ym_updated m q t n c)" (by taut l2))
				(!! opsElim c2 (!! opsElim o (!! opsElim t1 (!! opsElim z l3))))))
		(theorem F ym_inv_update ((M class) (g d c e t n x f j u set)) #"ym_deps_ok d c t n → ym_update_step M g d c e t n x f j u → ym_inv u"
			(proof
				(v #"ym_update_step M g d c e t n x f j u ↔ ∃ a ∃ k ∃ b ∃ p ∃ y ∃ h ((yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv (pMul u8 k)) h) ∧ (ym_access p k k ord_rlx ∧ ym_mapped M p k) ∧ yb_bits (pMul u8 k) y ∧ ∃ m ∃ q ((ym_rmw_way f d c a k b p y h m q ∨ ym_cas_way g f d c a k b p y h m q) ∧ u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n q) (pAdd n m) j))" (!! ym_update_ways a k b p y h m q))
				(r #"ym_deps_ok d c t n → ym_rmw_way f d c a k b p y h m q → ym_updated m q t n c" ym_rmw_updated)
				(s #"ym_deps_ok d c t n → ym_cas_way g f d c a k b p y h m q → ym_updated m q t n c" ym_cas_updated)
				(i #"ym_deps_ok d c t n → (ym_adds q m (ym_loads t) c ∧ ym_new n u1 ⊆ ym_loads (bytes_cat t n q)) ∧ u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n q) (pAdd n m) j → ym_inv u" ym_let_adds)
				(l #"ym_deps_ok d c t n → ((ym_rmw_way f d c a k b p y h m q ∨ ym_cas_way g f d c a k b p y h m q) ∧ u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n q) (pAdd n m) j → ym_inv u)" (by taut r s i (ym_updated m q t n c)))
				(l2 #"ym_deps_ok d c t n → (∃ m ∃ q ((ym_rmw_way f d c a k b p y h m q ∨ ym_cas_way g f d c a k b p y h m q) ∧ u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n q) (pAdd n m) j) → ym_inv u)" (!! opsElim m (!! opsElim q l)))
				(l3 #"ym_deps_ok d c t n → ((yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv (pMul u8 k)) h) ∧ (ym_access p k k ord_rlx ∧ ym_mapped M p k) ∧ yb_bits (pMul u8 k) y ∧ ∃ m ∃ q ((ym_rmw_way f d c a k b p y h m q ∨ ym_cas_way g f d c a k b p y h m q) ∧ u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n q) (pAdd n m) j) → ym_inv u)" (by taut l2))
				(l4 #"ym_deps_ok d c t n → (∃ a ∃ k ∃ b ∃ p ∃ y ∃ h ((yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv (pMul u8 k)) h) ∧ (ym_access p k k ord_rlx ∧ ym_mapped M p k) ∧ yb_bits (pMul u8 k) y ∧ ∃ m ∃ q ((ym_rmw_way f d c a k b p y h m q ∨ ym_cas_way g f d c a k b p y h m q) ∧ u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n q) (pAdd n m) j)) → ym_inv u)"
					(!! opsElim a (!! opsElim k (!! opsElim b (!! opsElim p (!! opsElim y (!! opsElim h l3)))))))
				(by taut v l4)))
		(theorem F ym_inv_fence ((g d c e t n f j u set)) #"ym_deps_ok d c t n → ym_fence_step g d c e t n f j u → ym_inv u"
			(proof
				(v #"ym_fence_step g d c e t n f j u → ∃ o ((f = ym_fence o ∧ ym_fence_order o) ∧ u = ym_state g d c e (bytes_cat t n (bytes_one (ym_action (ym_label_fence o) empty_class empty_class c))) (pAdd n u1) j)" Lid)
				(k0 #"kind_fence = kind_fence" mEqId)
				(k1 #"empty_class = empty_class" mEqId)
				(h #"ym_shape kind_fence excl_no empty_class empty_class" (by taut k0 k1 (ym_shape kind_fence excl_no empty_class empty_class)))
				(e0 #"empty_class ⊆ ym_loads t" empty_sub)
				(s #"ym_deps_ok d c t n → ym_deps d d ⊆ ym_loads t ∧ c ⊆ ym_loads t" ym_deps_in)
				(z0 #"ym_shape kind_fence excl_no empty_class empty_class ∧ ((empty_class ⊆ ym_loads t ∧ empty_class ⊆ ym_loads t) ∧ c ⊆ ym_loads t) → (z = ym_action (pair kind_fence (pair mz (pair o (pair mz excl_no)))) empty_class empty_class c → ym_good z (ym_loads t) c)"
					(ym_good_of ym_fence_set ym_no_set set_is_set ym_no_set ym_no_set empty_is_set empty_is_set))
				(z1 #"z = ym_action (ym_label_fence o) empty_class empty_class c → z = ym_action (pair kind_fence (pair mz (pair o (pair mz excl_no)))) empty_class empty_class c" Lid)
				(z2 #"ym_deps_ok d c t n → (z = ym_action (ym_label_fence o) empty_class empty_class c → ym_good z (ym_loads t) c)" (by taut h e0 s z0 z1))
				(a #"ym_deps_ok d c t n → ym_adds (bytes_one (ym_action (ym_label_fence o) empty_class empty_class c)) u1 (ym_loads t) c" (!! ym_adds_one z ym_action_set z2))
				(i #"ym_deps_ok d c t n → ym_adds (bytes_one (ym_action (ym_label_fence o) empty_class empty_class c)) u1 (ym_loads t) c ∧ u = ym_state g d c e (bytes_cat t n (bytes_one (ym_action (ym_label_fence o) empty_class empty_class c))) (pAdd n u1) j → ym_inv u" ym_do_adds)
				(l #"ym_deps_ok d c t n → ((f = ym_fence o ∧ ym_fence_order o) ∧ u = ym_state g d c e (bytes_cat t n (bytes_one (ym_action (ym_label_fence o) empty_class empty_class c))) (pAdd n u1) j → ym_inv u)" (by taut a i))
				(l2 #"ym_deps_ok d c t n → (∃ o ((f = ym_fence o ∧ ym_fence_order o) ∧ u = ym_state g d c e (bytes_cat t n (bytes_one (ym_action (ym_label_fence o) empty_class empty_class c))) (pAdd n u1) j) → ym_inv u)" (!! opsElim o l))
				(by taut v l2)))
		# The actions of system calls
		(theorem F ym_acq_set () #"is_set ord_acq" (proof (s #"xSet (ms (ms mz))" (xSetN (pSuccNat (pSuccNat pZeroNat)))) s))
		(theorem F ym_rel_set () #"is_set ord_rel" (proof (s #"xSet (ms (ms (ms mz)))" (xSetN (pSuccNat (pSuccNat (pSuccNat pZeroNat))))) s))
		(theorem F ym_space_set () #"is_set ym_space" (proof (s #"is_set (pair (ms (ms mz)) mz)" ym_pair_set) s))
		(theorem F ym_good_space_load ((A class) (i y c d t n set) (ha #"is_set A"))
			#"ym_deps_ok d c t n → A ⊆ ym_loads t → (i = ym_space_load y A c → ym_good i (ym_loads t) c)"
			(proof
				(k0 #"kind_read = kind_read" mEqId)
				(k1 #"excl_yes = excl_yes" mEqId)
				(h #"ym_shape kind_read excl_yes empty_class A" (by taut k0 k1 (ym_shape kind_read excl_yes empty_class A)))
				(e #"empty_class ⊆ ym_loads t" empty_sub)
				(s #"ym_deps_ok d c t n → ym_deps d d ⊆ ym_loads t ∧ c ⊆ ym_loads t" ym_deps_in)
				(g #"ym_shape kind_read excl_yes empty_class A ∧ ((empty_class ⊆ ym_loads t ∧ A ⊆ ym_loads t) ∧ c ⊆ ym_loads t) → (i = ym_action (pair kind_read (pair ym_space (pair ord_acq (pair y excl_yes)))) empty_class A c → ym_good i (ym_loads t) c)"
					(ym_good_of ym_read_set ym_space_set ym_acq_set set_is_set ym_yes_set empty_is_set ha))
				(l #"i = ym_space_load y A c → i = ym_action (pair kind_read (pair ym_space (pair ord_acq (pair y excl_yes)))) empty_class A c" Lid)
				(by taut h e s g l)))
		(theorem F ym_good_space_store ((A class) (i y c d t n set) (ha #"is_set A"))
			#"ym_deps_ok d c t n → A ⊆ ym_loads t → (i = ym_space_store y A c → ym_good i (ym_loads t) c)"
			(proof
				(k0 #"kind_write = kind_write" mEqId)
				(h #"ym_shape kind_write excl_yes empty_class A" (by taut k0 (ym_shape kind_write excl_yes empty_class A)))
				(e #"empty_class ⊆ ym_loads t" empty_sub)
				(s #"ym_deps_ok d c t n → ym_deps d d ⊆ ym_loads t ∧ c ⊆ ym_loads t" ym_deps_in)
				(g #"ym_shape kind_write excl_yes empty_class A ∧ ((empty_class ⊆ ym_loads t ∧ A ⊆ ym_loads t) ∧ c ⊆ ym_loads t) → (i = ym_action (pair kind_write (pair ym_space (pair ord_rel (pair y excl_yes)))) empty_class A c → ym_good i (ym_loads t) c)"
					(ym_good_of ym_write_set ym_space_set ym_rel_set set_is_set ym_yes_set empty_is_set ha))
				(l #"i = ym_space_store y A c → i = ym_action (pair kind_write (pair ym_space (pair ord_rel (pair y excl_yes)))) empty_class A c" Lid)
				(by taut h e s g l)))
		(theorem F ym_space_load_kind ((A class) (i y c set) (ha #"is_set A")) #"i = ym_space_load y A c → ym_of_kind i kind_read"
			(proof (h #"i = ym_action (ym_label_ex kind_read ym_space ord_acq y) empty_class A c → ym_of_kind i kind_read" (ym_kind_label_ex empty_is_set ha set_is_set)) h))
		(theorem F ym_space_updated ((A class) (d c t n y z set) (ha #"is_set A"))
			#"ym_deps_ok d c t n → A ⊆ ym_loads t → ym_updated u2 (ym_two (ym_space_load y A c) (ym_space_store z A c)) t n c"
			(proof
				(a1 #"ym_deps_ok d c t n → A ⊆ ym_loads t → (i = ym_space_load y A c → ym_good i (ym_loads t) c)" (ym_good_space_load ha))
				(a2 #"ym_deps_ok d c t n → A ⊆ ym_loads t → (i = ym_space_store z A c → ym_good i (ym_loads t) c)" (ym_good_space_store ha))
				(e #"ym_deps_ok d c t n ∧ A ⊆ ym_loads t → ym_adds (ym_two (ym_space_load y A c) (ym_space_store z A c)) u2 (ym_loads t) c" (!! ym_adds_two i ym_action_set ym_action_set (imp a1) (imp a2)))
				(m #"bytes_at (ym_two (ym_space_load y A c) (ym_space_store z A c)) j i ↔ (j = mz ∧ i = ym_space_load y A c) ∨ (j = u1 ∧ i = ym_space_store z A c)" ym_two_at)
				(q #"i = ym_space_load y A c → ym_of_kind i kind_read" (ym_space_load_kind ha))
				(f #"j = mz ∧ i = ym_space_load y A c → bytes_at (ym_two (ym_space_load y A c) (ym_space_store z A c)) j i ∧ ym_of_kind i kind_read" (by taut m q))
				(g #"ym_new n u1 ⊆ ym_loads (bytes_cat t n (ym_two (ym_space_load y A c) (ym_space_store z A c)))" (!! ym_first_load j i ym_action_set f))
				(by taut e g (ym_updated u2 (ym_two (ym_space_load y A c) (ym_space_store z A c)) t n c))))
		(theorem F ym_space_loaded ((A class) (d c t n y set) (ha #"is_set A"))
			#"ym_deps_ok d c t n → A ⊆ ym_loads t → ym_updated u1 (bytes_one (ym_space_load y A c)) t n c"
			(proof
				(a1 #"ym_deps_ok d c t n → A ⊆ ym_loads t → (i = ym_space_load y A c → ym_good i (ym_loads t) c)" (ym_good_space_load ha))
				(e #"ym_deps_ok d c t n ∧ A ⊆ ym_loads t → ym_adds (bytes_one (ym_space_load y A c)) u1 (ym_loads t) c" (!! ym_adds_one i ym_action_set (imp a1)))
				(m #"bytes_at (bytes_one (ym_space_load y A c)) j i ↔ j = mz ∧ i = ym_space_load y A c" bytes_oneAt)
				(q #"i = ym_space_load y A c → ym_of_kind i kind_read" (ym_space_load_kind ha))
				(f #"j = mz ∧ i = ym_space_load y A c → bytes_at (bytes_one (ym_space_load y A c)) j i ∧ ym_of_kind i kind_read" (by taut m q))
				(g #"ym_new n u1 ⊆ ym_loads (bytes_cat t n (bytes_one (ym_space_load y A c)))" (!! ym_first_load j i ym_action_set f))
				(by taut e g (ym_updated u1 (bytes_one (ym_space_load y A c)) t n c))))
		# Loads or stores of octets
		(def F local ym_filled ((T P K Z A C class) (dummy i b v set)) class
			#"relationClass i v (word_below K i ∧ ∃ b (bytes_at Z i b ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) empty_class A C))")
		(theorem F ym_filled_at ((T P K Z A C class) (i v set) (bound b set))
			#"bytes_at (ym_filled T P K Z A C) i v ↔ word_below K i ∧ ∃ b (bytes_at Z i b ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) empty_class A C)"
			(proof
				(c #"j = i ∧ w = v → (word_below K j ∧ ∃ b (bytes_at Z j b ∧ w = ym_action (ym_label T (ym_octet (pAdd P j)) ord_na b) empty_class A C) ↔ word_below K i ∧ ∃ b (bytes_at Z i b ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) empty_class A C))" (by subst))
				(!! relationAt j w (exp (Lsyl c (anim (bi2i mSetEq) (bi2i mSetEq)))))))
		(theorem F ym_filled_one ((T P K Z A C class) (bound i set) (v w set)) #"bytes_seq Z K → bytes_at (ym_filled T P K Z A C) i v → bytes_at (ym_filled T P K Z A C) i w → v =s w"
			(proof
				(a1 #"bytes_at (ym_filled T P K Z A C) i v ↔ word_below K i ∧ ∃ e (bytes_at Z i e ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na e) empty_class A C)" (!! ym_filled_at e))
				(a2 #"bytes_at (ym_filled T P K Z A C) i w ↔ word_below K i ∧ ∃ f (bytes_at Z i f ∧ w = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na f) empty_class A C)" (!! ym_filled_at f))
				(u #"bytes_seq Z K → bytes_at Z i e → bytes_at Z i f → e =s f" (!! bytes_unique i e f))
				(m #"e = f ↔ e =s f" mSetEq)
				(c #"e = f → ym_action (ym_label T (ym_octet (pAdd P i)) ord_na e) empty_class A C = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na f) empty_class A C" (by congr))
				(t #"v = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na e) empty_class A C → ym_action (ym_label T (ym_octet (pAdd P i)) ord_na e) empty_class A C = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na f) empty_class A C → w = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na f) empty_class A C → v = w"
					(exp (exp (mEqTrd anll (mEqTrd anlr (opsSym anr))))))
				(n #"v = w ↔ v =s w" mSetEq)
				(k #"bytes_seq Z K ∧ (bytes_at Z i e ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na e) empty_class A C) → (bytes_at Z i f ∧ w = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na f) empty_class A C → v =s w)" (by taut u m c t n))
				(k2 #"bytes_seq Z K ∧ (bytes_at Z i e ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na e) empty_class A C) → (∃ f (bytes_at Z i f ∧ w = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na f) empty_class A C) → v =s w)" (!! opsElim f k))
				(k3 #"bytes_seq Z K → (∃ e (bytes_at Z i e ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na e) empty_class A C) → (∃ f (bytes_at Z i f ∧ w = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na f) empty_class A C) → v =s w))" (!! opsElim e (exp k2)))
				(by taut a1 a2 k3)))
		(theorem F ym_filled_some ((T P K Z A C class) (bound i v set)) #"bytes_seq Z K → word_below K i → ∃ v bytes_at (ym_filled T P K Z A C) i v"
			(proof
				(o #"bytes_seq Z K → word_below K i → ∃ e bytes_at Z i e" (!! bytes_total i e))
				(a #"bytes_at (ym_filled T P K Z A C) i w ↔ word_below K i ∧ ∃ f (bytes_at Z i f ∧ w = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na f) empty_class A C)" (!! ym_filled_at f))
				(g #"(word_below K i ∧ bytes_at Z i e) ∧ w = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na e) empty_class A C → bytes_at Z i e ∧ w = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na e) empty_class A C" (by taut))
				(g2 #"(word_below K i ∧ bytes_at Z i e) ∧ w = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na e) empty_class A C → ∃ f (bytes_at Z i f ∧ w = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na f) empty_class A C)" (by exi g e))
				(g3 #"(word_below K i ∧ bytes_at Z i e) ∧ w = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na e) empty_class A C → bytes_at (ym_filled T P K Z A C) i w" (by taut g2 a))
				(g4 #"(word_below K i ∧ bytes_at Z i e) ∧ w = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na e) empty_class A C → ∃ v bytes_at (ym_filled T P K Z A C) i v" (by exi g3 w))
				(g5 #"word_below K i ∧ bytes_at Z i e → ∃ v bytes_at (ym_filled T P K Z A C) i v" (!! opsUse w (La1i ym_action_set) g4))
				(g6 #"word_below K i → (∃ e bytes_at Z i e → ∃ v bytes_at (ym_filled T P K Z A C) i v)" (!! opsElim e (exp g5)))
				(by taut o g6)))
		(theorem F ym_filled_seq ((T P K Z A C class)) #"bytes_seq Z K → seq_of (ym_filled T P K Z A C) K seq_univ"
			(proof
				(s0 #"t ∈_class relationClass i b (word_below K i ∧ ∃ g (bytes_at Z i g ∧ b = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na g) empty_class A C)) → ∃ i ∃ b zOp i b t" (!! lit_relPairs i b))
				(s1 #"t ∈_class ym_filled T P K Z A C → ∃ i ∃ b zOp i b t" s0)
				(s2 #"bytes_seq Z K → ∀ t (t ∈_class ym_filled T P K Z A C → ∃ i ∃ b zOp i b t)" (La1i (!! ax_gen t s1)))
				(o1 #"bytes_seq Z K → (word_below K i → ∃ b bytes_at (ym_filled T P K Z A C) i b)" (!! ym_filled_some i b))
				(o2 #"bytes_seq Z K → ∀ i (word_below K i → ∃ b bytes_at (ym_filled T P K Z A C) i b)" (!! iald i o1))
				(a #"bytes_at (ym_filled T P K Z A C) i b ↔ word_below K i ∧ ∃ f (bytes_at Z i f ∧ b = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na f) empty_class A C)" (!! ym_filled_at f))
				(v #"b ∈_class seq_univ" seq_univAt)
				(b1 #"bytes_seq Z K → (bytes_at (ym_filled T P K Z A C) i b → word_below K i ∧ b ∈_class seq_univ)" (by taut a v))
				(b2 #"bytes_seq Z K → ∀ i ∀ b (bytes_at (ym_filled T P K Z A C) i b → word_below K i ∧ b ∈_class seq_univ)" (!! iald i (!! iald b b1)))
				(u #"bytes_seq Z K → (bytes_at (ym_filled T P K Z A C) i b → bytes_at (ym_filled T P K Z A C) i c → b =s c)" (!! ym_filled_one i))
				(u2 #"bytes_seq Z K → ∀ i ∀ b ∀ c (bytes_at (ym_filled T P K Z A C) i b → bytes_at (ym_filled T P K Z A C) i c → b =s c)" (!! iald i (!! iald b (!! iald c u))))
				(n #"bytes_seq Z K → pNat K" bytes_nat)
				(e #"pNat K ∧ ∀ t (t ∈_class ym_filled T P K Z A C → ∃ i ∃ b zOp i b t) ∧ ∀ i (word_below K i → ∃ b bytes_at (ym_filled T P K Z A C) i b) ∧ ∀ i ∀ b (bytes_at (ym_filled T P K Z A C) i b → word_below K i ∧ b ∈_class seq_univ) ∧ ∀ i ∀ b ∀ c (bytes_at (ym_filled T P K Z A C) i b → bytes_at (ym_filled T P K Z A C) i c → b =s c) → seq_of (ym_filled T P K Z A C) K seq_univ" Lid)
				(by taut n s2 o2 b2 u2 e)))
		(theorem F ym_adds_filled ((T P K Z A W B class) (c set) (ht #"is_set T") (ha #"is_set A") (y #"ym_shape T excl_no empty_class A"))
			#"bytes_seq Z K ∧ W = ym_filled T P K Z A c → A ⊆ B ∧ c ⊆ B → ym_adds W K B c"
			(proof
				(s0 #"bytes_seq Z K → seq_of (ym_filled T P K Z A c) K seq_univ" ym_filled_seq)
				(s #"bytes_seq Z K ∧ (A ⊆ B ∧ c ⊆ B) → seq_of (ym_filled T P K Z A c) K seq_univ" (by taut s0))
				(a #"bytes_at (ym_filled T P K Z A c) i z ↔ word_below K i ∧ ∃ f (bytes_at Z i f ∧ z = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na f) empty_class A c)" (!! ym_filled_at f))
				(e #"empty_class ⊆ B" empty_sub)
				(l #"ym_shape T excl_no empty_class A ∧ ((empty_class ⊆ B ∧ A ⊆ B) ∧ c ⊆ B) → (z = ym_action (pair T (pair (ym_octet (pAdd P i)) (pair ord_na (pair f excl_no)))) empty_class A c → ym_good z B c)"
					(ym_good_of ht ym_octet_set ym_no_set set_is_set ym_no_set empty_is_set ha))
				(l1 #"z = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na f) empty_class A c → z = ym_action (pair T (pair (ym_octet (pAdd P i)) (pair ord_na (pair f excl_no)))) empty_class A c" Lid)
				(m #"bytes_seq Z K ∧ (A ⊆ B ∧ c ⊆ B) → (bytes_at Z i f ∧ z = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na f) empty_class A c → ym_good z B c)" (by taut y e l l1))
				(n #"bytes_seq Z K ∧ (A ⊆ B ∧ c ⊆ B) → (∃ f (bytes_at Z i f ∧ z = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na f) empty_class A c) → ym_good z B c)" (!! opsElim f m))
				(b #"bytes_seq Z K ∧ (A ⊆ B ∧ c ⊆ B) → (bytes_at (ym_filled T P K Z A c) i z → ym_good z B c)" (by taut a n))
				(g #"bytes_seq Z K ∧ (A ⊆ B ∧ c ⊆ B) → ym_adds (ym_filled T P K Z A c) K B c" (!! ym_adds_of i z s b))
				(j #"W = ym_filled T P K Z A c → (ym_adds W K B c ↔ ym_adds (ym_filled T P K Z A c) K B c)" (by congr))
				(by taut g j)))
		(theorem F ym_adds_fill ((P K Z A W B class) (c set) (ha #"is_set A")) #"ym_fill P K Z A c W → A ⊆ B ∧ c ⊆ B → ym_adds W K B c"
			(proof
				(k0 #"kind_write = kind_write" mEqId)
				(y #"ym_shape kind_write excl_no empty_class A" (by taut k0 (ym_shape kind_write excl_no empty_class A)))
				(h #"bytes_seq Z K ∧ W = ym_filled kind_write P K Z A c → A ⊆ B ∧ c ⊆ B → ym_adds W K B c" (ym_adds_filled ym_write_set ha y))
				h))
		(theorem F ym_cat_assoc_at ((A N B M C K V class) (i b set))
			#"pNat N → pNat M → seq_of C K V → (bytes_at (bytes_cat (bytes_cat A N B) (pAdd N M) C) i b ↔ bytes_at (bytes_cat A N (bytes_cat B M C)) i b)"
			'(exp @ exp @ ibid
				(exp @ !! bytes_catCases j anr
					(!! bytes_catCases k anr (Lsyl bytes_catL anr)
						(sylc bytes_catR (Lsyl bytes_catL anrl) anrr))
					(!! opsUseNat m
						(sylc pAddNat (Lsyl anlr anll)
							(Lsyl indNatCv @ Lsyl anl @ Lsyl anl @ sylc seq_bound (Lsyl anr anll) anrl)) @
						sylc bytes_catR (sylc bytes_catR (Lsyl anrl anl) (opsSym anrr)) @ mEqTrd
						(Taddeq2d anrr) @ mEqTrd
						(opsSym @ Daddass (Lsyl anll (Lsyl anll anl)) (Lsyl anlr (Lsyl anll anl))
							(Lsyl indNatCv @ Lsyl anl @ Lsyl anl @ sylc seq_bound (Lsyl anr (Lsyl anll anl)) (Lsyl anrl anl)))
						(Lsyl anrr anl)))
				(exp @ !! bytes_catCases j anr (Lsyl bytes_catL (Lsyl bytes_catL anr))
					(!! bytes_catCases k anrl (Lsyl bytes_catL (sylc bytes_catR anr (Lsyl anrr anl)))
						(sylc bytes_catR anrl @ mEqTrd
							(Daddass (Lsyl anll an3l) (Lsyl anlr an3l) (Lsyl indNatCv @ Lsyl anl @ Lsyl anl @ sylc seq_bound (Lsyl anr an3l) anrl))
							@ mEqTrd (Taddeq2d anrr) (Lsyl anrr anl))))))
		(theorem F ym_cat_assoc ((A N B M C K V class))
			#"seq_of A N V → seq_of B M V → seq_of C K V → bytes_cat (bytes_cat A N B) (pAdd N M) C = bytes_cat A N (bytes_cat B M C)"
			'(exp @ exp @ Lmpd
				(!! iald i @ !! iald b @ Lmpd anr @ Lmpd (Lsyl seq_nat anlr) @ Lsyl ym_cat_assoc_at (Lsyl seq_nat anll)) @
				sylc seq_ext (sylc seq_catSeq (sylc seq_catSeq anll anlr) anr) (sylc seq_catSeq anll (sylc seq_catSeq anlr anr))))
		(theorem F ym_new_set ((N class)) #"is_set (ym_new N u1)"
			(proof
				(nc #"p = i → (∃ j (word_below u1 j ∧ p = pAdd N j) ↔ ∃ j (word_below u1 j ∧ i = pAdd N j))" (by subst))
				(a #"i ∈ ym_new N u1 ↔ ∃ j (word_below u1 j ∧ i = pAdd N j)" (!! in_abs p nc))
				(o #"word_below u1 j → j = mz" ym_below_one)
				(c #"j = mz → (i = pAdd N j ↔ i = pAdd N mz)" (by congr))
				(m #"i ∈ adjoin_class empty_class (pAdd N mz) ↔ i ∈ empty_class ∨ i = pAdd N mz" in_adjoin)
				(k #"word_below u1 j ∧ i = pAdd N j → i ∈ adjoin_class empty_class (pAdd N mz)" (by taut o c m))
				(k2 #"∃ j (word_below u1 j ∧ i = pAdd N j) → i ∈ adjoin_class empty_class (pAdd N mz)" (!! eex j k))
				(k3 #"i ∈ ym_new N u1 → i ∈ adjoin_class empty_class (pAdd N mz)" (by taut a k2))
				(s #"is_set (adjoin_class empty_class (pAdd N mz))" (ax_mp empty_is_set ym_adjoin_set))
				(ax_mp (!! ax_gen i k3) (ax_mp s sub_is_set))))
		(theorem F ym_append_new ((W M t n class) (d c x set))
			#"ym_deps_ok d c t n → ym_updated M W t n c → ym_deps_ok (ym_deps_set d x (ym_new n u1)) c (bytes_cat t n W) (pAdd n M)"
			(proof
				(s #"ym_deps_ok d c t n → range_class d ⊆ ym_loads (bytes_cat t n W)" ym_range_cat)
				(r #"range_class d ⊆ ym_loads (bytes_cat t n W) ∧ ym_new n u1 ⊆ ym_loads (bytes_cat t n W) → range_class (ym_deps_set d x (ym_new n u1)) ⊆ ym_loads (bytes_cat t n W)" ym_set_range)
				(f #"(ym_deps_ok d c t n ∧ ym_adds W M (ym_loads t) c) ∧ range_class (ym_deps_set d x (ym_new n u1)) ⊆ ym_loads (bytes_cat t n W) → ym_deps_ok (ym_deps_set d x (ym_new n u1)) c (bytes_cat t n W) (pAdd n M)" ym_append)
				(by taut s r f (ym_updated M W t n c))))
		(theorem F ym_ok_assoc ((D C T N W M V K class))
			#"seq_of T N seq_univ → seq_of W M seq_univ → seq_of V K seq_univ → ym_deps_ok D C (bytes_cat (bytes_cat T N W) (pAdd N M) V) (pAdd (pAdd N M) K) → ym_deps_ok D C (bytes_cat T N (bytes_cat W M V)) (pAdd N (pAdd M K))"
			(proof
				(e1 #"seq_of T N seq_univ → seq_of W M seq_univ → seq_of V K seq_univ → bytes_cat (bytes_cat T N W) (pAdd N M) V = bytes_cat T N (bytes_cat W M V)" ym_cat_assoc)
				(n1 #"seq_of T N seq_univ → pNat N" seq_nat)
				(n2 #"seq_of W M seq_univ → pNat M" seq_nat)
				(n3 #"seq_of V K seq_univ → pNat K" seq_nat)
				(e2 #"(pNat N ∧ pNat M) ∧ pNat K → pAdd (pAdd N M) K = pAdd N (pAdd M K)" (Daddass anll anlr anr))
				(j #"bytes_cat (bytes_cat T N W) (pAdd N M) V = bytes_cat T N (bytes_cat W M V) ∧ pAdd (pAdd N M) K = pAdd N (pAdd M K) → (ym_deps_ok D C (bytes_cat (bytes_cat T N W) (pAdd N M) V) (pAdd (pAdd N M) K) ↔ ym_deps_ok D C (bytes_cat T N (bytes_cat W M V)) (pAdd N (pAdd M K)))" (by congr))
				(by taut e1 n1 n2 n3 e2 j)))
		# The stores after an update
		(theorem F ym_append_stores ((W V M P K Z A class) (d c t n x set) (ha #"is_set A"))
			#"ym_deps_ok d c t n → ym_updated M W t n c → A ⊆ ym_loads (bytes_cat t n W) → ym_fill P K Z A c V → ym_deps_ok (ym_deps_set d x (ym_new n u1)) c (bytes_cat t n (bytes_cat W M V)) (pAdd n (pAdd M K))"
			(proof
				(a #"ym_deps_ok d c t n → ym_updated M W t n c → ym_deps_ok (ym_deps_set d x (ym_new n u1)) c (bytes_cat t n W) (pAdd n M)" ym_append_new)
				(s #"ym_deps_ok (ym_deps_set d x (ym_new n u1)) c (bytes_cat t n W) (pAdd n M) → seq_of (bytes_cat t n W) (pAdd n M) seq_univ ∧ (range_class (ym_deps_set d x (ym_new n u1)) ⊆ ym_loads (bytes_cat t n W) ∧ c ⊆ ym_loads (bytes_cat t n W))" ym_ok_seq)
				(g #"ym_fill P K Z A c V → A ⊆ ym_loads (bytes_cat t n W) ∧ c ⊆ ym_loads (bytes_cat t n W) → ym_adds V K (ym_loads (bytes_cat t n W)) c" (ym_adds_fill ha))
				(lc #"ym_loads (bytes_cat t n W) ⊆ ym_loads (bytes_cat (bytes_cat t n W) (pAdd n M) V)" ym_loads_cat)
				(lt #"range_class (ym_deps_set d x (ym_new n u1)) ⊆ ym_loads (bytes_cat t n W) ∧ ym_loads (bytes_cat t n W) ⊆ ym_loads (bytes_cat (bytes_cat t n W) (pAdd n M) V) → range_class (ym_deps_set d x (ym_new n u1)) ⊆ ym_loads (bytes_cat (bytes_cat t n W) (pAdd n M) V)" sub_trans)
				(f #"(ym_deps_ok (ym_deps_set d x (ym_new n u1)) c (bytes_cat t n W) (pAdd n M) ∧ ym_adds V K (ym_loads (bytes_cat t n W)) c) ∧ range_class (ym_deps_set d x (ym_new n u1)) ⊆ ym_loads (bytes_cat (bytes_cat t n W) (pAdd n M) V) → ym_deps_ok (ym_deps_set d x (ym_new n u1)) c (bytes_cat (bytes_cat t n W) (pAdd n M) V) (pAdd (pAdd n M) K)" ym_append)
				(q1 #"ym_deps_ok d c t n → seq_of t n seq_univ ∧ (range_class d ⊆ ym_loads t ∧ c ⊆ ym_loads t)" ym_ok_seq)
				(q2 #"ym_adds W M (ym_loads t) c → seq_of W M seq_univ ∧ (bytes_at W i z → ym_good z (ym_loads t) c)" ym_adds_at)
				(q3 #"ym_adds V K (ym_loads (bytes_cat t n W)) c → seq_of V K seq_univ ∧ (bytes_at V i z → ym_good z (ym_loads (bytes_cat t n W)) c)" ym_adds_at)
				(j #"seq_of t n seq_univ → seq_of W M seq_univ → seq_of V K seq_univ → ym_deps_ok (ym_deps_set d x (ym_new n u1)) c (bytes_cat (bytes_cat t n W) (pAdd n M) V) (pAdd (pAdd n M) K) → ym_deps_ok (ym_deps_set d x (ym_new n u1)) c (bytes_cat t n (bytes_cat W M V)) (pAdd n (pAdd M K))" ym_ok_assoc)
				(k #"ym_updated M W t n c → ym_adds W M (ym_loads t) c ∧ ym_new n u1 ⊆ ym_loads (bytes_cat t n W)" Lid)
				(by taut a s g lc lt f q1 q2 q3 j k)))
		(theorem F ym_append_fill ((W V M P K Z class) (d c t n x set))
			#"ym_deps_ok d c t n → ym_updated M W t n c → ym_fill P K Z (ym_new n u1) c V → ym_deps_ok (ym_deps_set d x (ym_new n u1)) c (bytes_cat t n (bytes_cat W M V)) (pAdd n (pAdd M K))"
			(proof
				(a #"ym_deps_ok d c t n → ym_updated M W t n c → ym_new n u1 ⊆ ym_loads (bytes_cat t n W) → ym_fill P K Z (ym_new n u1) c V → ym_deps_ok (ym_deps_set d x (ym_new n u1)) c (bytes_cat t n (bytes_cat W M V)) (pAdd n (pAdd M K))" (ym_append_stores ym_new_set))
				(k #"ym_updated M W t n c → ym_adds W M (ym_loads t) c ∧ ym_new n u1 ⊆ ym_loads (bytes_cat t n W)" Lid)
				(by taut a k)))
		(theorem F ym_inv_mmap ((g d c e t n x f j u set)) #"ym_deps_ok d c t n → ym_mmap_step g d c e t n x f j u → ym_inv u"
			(proof
				(v #"ym_mmap_step g d c e t n x f j u → ∃ a ∃ k ∃ r ((f = linux_amd64_mmap a ∧ yb_at g a (yb_bv u40) k) ∧ ((linux_amd64_error r ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x empty_class) c e t n j) ∨ ∃ y ∃ z ∃ w (((ym_page r ∧ ¬ paLT u800000000000 (pAdd r k)) ∧ inter_class y (ym_window r k) = empty_class ∧ z = union_class y (ym_window r k)) ∧ ym_fill r k (seq_rep mz k) (ym_new n u1) c w ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n (bytes_cat (ym_two (ym_space_load y (ym_deps d a) c) (ym_space_store z (ym_deps d a) c)) u2 w)) (pAdd n (pAdd u2 k)) j)))" Lid)
				(e0 #"empty_class ⊆ range_class d" empty_sub)
				(q #"ym_deps_ok d c t n → empty_class ⊆ range_class d ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x empty_class) c e t n j → ym_inv u" ym_let_quiet)
				(s #"ym_deps_ok d c t n → ym_deps d a ⊆ ym_loads t ∧ c ⊆ ym_loads t" ym_deps_in)
				(p #"ym_deps_ok d c t n → ym_deps d a ⊆ ym_loads t → ym_updated u2 (ym_two (ym_space_load y (ym_deps d a) c) (ym_space_store z (ym_deps d a) c)) t n c" (ym_space_updated ym_deps_set_is_set))
				(b #"ym_deps_ok d c t n → ym_updated u2 (ym_two (ym_space_load y (ym_deps d a) c) (ym_space_store z (ym_deps d a) c)) t n c → ym_fill r k (seq_rep mz k) (ym_new n u1) c w → ym_deps_ok (ym_deps_set d x (ym_new n u1)) c (bytes_cat t n (bytes_cat (ym_two (ym_space_load y (ym_deps d a) c) (ym_space_store z (ym_deps d a) c)) u2 w)) (pAdd n (pAdd u2 k))" ym_append_fill)
				(i #"ym_deps_ok (ym_deps_set d x (ym_new n u1)) c (bytes_cat t n (bytes_cat (ym_two (ym_space_load y (ym_deps d a) c) (ym_space_store z (ym_deps d a) c)) u2 w)) (pAdd n (pAdd u2 k)) ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n (bytes_cat (ym_two (ym_space_load y (ym_deps d a) c) (ym_space_store z (ym_deps d a) c)) u2 w)) (pAdd n (pAdd u2 k)) j → ym_inv u" (ym_inv_of set_is_set))
				(l1 #"ym_deps_ok d c t n → (((ym_page r ∧ ¬ paLT u800000000000 (pAdd r k)) ∧ inter_class y (ym_window r k) = empty_class ∧ z = union_class y (ym_window r k)) ∧ ym_fill r k (seq_rep mz k) (ym_new n u1) c w ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n (bytes_cat (ym_two (ym_space_load y (ym_deps d a) c) (ym_space_store z (ym_deps d a) c)) u2 w)) (pAdd n (pAdd u2 k)) j → ym_inv u)" (by taut s p b i))
				(l2 #"ym_deps_ok d c t n → (∃ y ∃ z ∃ w (((ym_page r ∧ ¬ paLT u800000000000 (pAdd r k)) ∧ inter_class y (ym_window r k) = empty_class ∧ z = union_class y (ym_window r k)) ∧ ym_fill r k (seq_rep mz k) (ym_new n u1) c w ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n (bytes_cat (ym_two (ym_space_load y (ym_deps d a) c) (ym_space_store z (ym_deps d a) c)) u2 w)) (pAdd n (pAdd u2 k)) j) → ym_inv u)" (!! opsElim y (!! opsElim z (!! opsElim w l1))))
				(l3 #"ym_deps_ok d c t n → ((f = linux_amd64_mmap a ∧ yb_at g a (yb_bv u40) k) ∧ ((linux_amd64_error r ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x empty_class) c e t n j) ∨ ∃ y ∃ z ∃ w (((ym_page r ∧ ¬ paLT u800000000000 (pAdd r k)) ∧ inter_class y (ym_window r k) = empty_class ∧ z = union_class y (ym_window r k)) ∧ ym_fill r k (seq_rep mz k) (ym_new n u1) c w ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n (bytes_cat (ym_two (ym_space_load y (ym_deps d a) c) (ym_space_store z (ym_deps d a) c)) u2 w)) (pAdd n (pAdd u2 k)) j)) → ym_inv u)" (by taut e0 q l2))
				(l4 #"ym_deps_ok d c t n → (∃ a ∃ k ∃ r ((f = linux_amd64_mmap a ∧ yb_at g a (yb_bv u40) k) ∧ ((linux_amd64_error r ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x empty_class) c e t n j) ∨ ∃ y ∃ z ∃ w (((ym_page r ∧ ¬ paLT u800000000000 (pAdd r k)) ∧ inter_class y (ym_window r k) = empty_class ∧ z = union_class y (ym_window r k)) ∧ ym_fill r k (seq_rep mz k) (ym_new n u1) c w ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n (bytes_cat (ym_two (ym_space_load y (ym_deps d a) c) (ym_space_store z (ym_deps d a) c)) u2 w)) (pAdd n (pAdd u2 k)) j))) → ym_inv u)" (!! opsElim a (!! opsElim k (!! opsElim r l3))))
				(by taut v l4)))
		(theorem F ym_inv_munmap ((g d c e t n x f j u set)) #"ym_deps_ok d c t n → ym_munmap_step g d c e t n x f j u → ym_inv u"
			(proof
				(v #"ym_munmap_step g d c e t n x f j u → ∃ a ∃ b ∃ p ∃ k ∃ r (((f = ym_munmap a b ∧ yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ (ym_page p ∧ ym_page k)) ∧ ((linux_amd64_error r ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x empty_class) c e t n j) ∨ ∃ y (r = mz ∧ ((ym_window p k ⊆ y ∧ ∃ z (z = minus_class y (ym_window p k) ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n (ym_two (ym_space_load y (union_class (ym_deps d a) (ym_deps d b)) c) (ym_space_store z (union_class (ym_deps d a) (ym_deps d b)) c))) (pAdd n u2) j)) ∨ (¬ ym_window p k ⊆ y ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c u1 (bytes_cat t n (bytes_one (ym_space_load y (union_class (ym_deps d a) (ym_deps d b)) c))) (pAdd n u1) j)))))" Lid)
				(e0 #"empty_class ⊆ range_class d" empty_sub)
				(q #"ym_deps_ok d c t n → empty_class ⊆ range_class d ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x empty_class) c e t n j → ym_inv u" ym_let_quiet)
				(s1 #"ym_deps_ok d c t n → ym_deps d a ⊆ ym_loads t ∧ c ⊆ ym_loads t" ym_deps_in)
				(s2 #"ym_deps_ok d c t n → ym_deps d b ⊆ ym_loads t ∧ c ⊆ ym_loads t" ym_deps_in)
				(s3 #"ym_deps d a ⊆ ym_loads t ∧ ym_deps d b ⊆ ym_loads t → union_class (ym_deps d a) (ym_deps d b) ⊆ ym_loads t" union_sub)
				(p2 #"ym_deps_ok d c t n → union_class (ym_deps d a) (ym_deps d b) ⊆ ym_loads t → ym_updated u2 (ym_two (ym_space_load y (union_class (ym_deps d a) (ym_deps d b)) c) (ym_space_store z (union_class (ym_deps d a) (ym_deps d b)) c)) t n c" (ym_space_updated ym_deps_both_set))
				(p1 #"ym_deps_ok d c t n → union_class (ym_deps d a) (ym_deps d b) ⊆ ym_loads t → ym_updated u1 (bytes_one (ym_space_load y (union_class (ym_deps d a) (ym_deps d b)) c)) t n c" (ym_space_loaded ym_deps_both_set))
				(i2 #"ym_deps_ok d c t n → (ym_adds (ym_two (ym_space_load y (union_class (ym_deps d a) (ym_deps d b)) c) (ym_space_store z (union_class (ym_deps d a) (ym_deps d b)) c)) u2 (ym_loads t) c ∧ ym_new n u1 ⊆ ym_loads (bytes_cat t n (ym_two (ym_space_load y (union_class (ym_deps d a) (ym_deps d b)) c) (ym_space_store z (union_class (ym_deps d a) (ym_deps d b)) c)))) ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n (ym_two (ym_space_load y (union_class (ym_deps d a) (ym_deps d b)) c) (ym_space_store z (union_class (ym_deps d a) (ym_deps d b)) c))) (pAdd n u2) j → ym_inv u" ym_let_adds)
				(a1 #"ym_deps_ok d c t n → ym_updated u1 (bytes_one (ym_space_load y (union_class (ym_deps d a) (ym_deps d b)) c)) t n c → ym_deps_ok (ym_deps_set d x (ym_new n u1)) c (bytes_cat t n (bytes_one (ym_space_load y (union_class (ym_deps d a) (ym_deps d b)) c))) (pAdd n u1)" ym_append_new)
				(i1 #"ym_deps_ok (ym_deps_set d x (ym_new n u1)) c (bytes_cat t n (bytes_one (ym_space_load y (union_class (ym_deps d a) (ym_deps d b)) c))) (pAdd n u1) ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c u1 (bytes_cat t n (bytes_one (ym_space_load y (union_class (ym_deps d a) (ym_deps d b)) c))) (pAdd n u1) j → ym_inv u" (ym_inv_of set_is_set))
				(k2 #"ym_updated u2 (ym_two (ym_space_load y (union_class (ym_deps d a) (ym_deps d b)) c) (ym_space_store z (union_class (ym_deps d a) (ym_deps d b)) c)) t n c → ym_adds (ym_two (ym_space_load y (union_class (ym_deps d a) (ym_deps d b)) c) (ym_space_store z (union_class (ym_deps d a) (ym_deps d b)) c)) u2 (ym_loads t) c ∧ ym_new n u1 ⊆ ym_loads (bytes_cat t n (ym_two (ym_space_load y (union_class (ym_deps d a) (ym_deps d b)) c) (ym_space_store z (union_class (ym_deps d a) (ym_deps d b)) c)))" Lid)
				(l1 #"ym_deps_ok d c t n → (z = minus_class y (ym_window p k) ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n (ym_two (ym_space_load y (union_class (ym_deps d a) (ym_deps d b)) c) (ym_space_store z (union_class (ym_deps d a) (ym_deps d b)) c))) (pAdd n u2) j → ym_inv u)" (by taut s1 s2 s3 p2 k2 i2))
				(l2 #"ym_deps_ok d c t n → (∃ z (z = minus_class y (ym_window p k) ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n (ym_two (ym_space_load y (union_class (ym_deps d a) (ym_deps d b)) c) (ym_space_store z (union_class (ym_deps d a) (ym_deps d b)) c))) (pAdd n u2) j) → ym_inv u)" (!! opsElim z l1))
				(m1 #"ym_deps_ok d c t n → u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c u1 (bytes_cat t n (bytes_one (ym_space_load y (union_class (ym_deps d a) (ym_deps d b)) c))) (pAdd n u1) j → ym_inv u" (by taut s1 s2 s3 p1 a1 i1))
				(l3 #"ym_deps_ok d c t n → (r = mz ∧ ((ym_window p k ⊆ y ∧ ∃ z (z = minus_class y (ym_window p k) ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n (ym_two (ym_space_load y (union_class (ym_deps d a) (ym_deps d b)) c) (ym_space_store z (union_class (ym_deps d a) (ym_deps d b)) c))) (pAdd n u2) j)) ∨ (¬ ym_window p k ⊆ y ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c u1 (bytes_cat t n (bytes_one (ym_space_load y (union_class (ym_deps d a) (ym_deps d b)) c))) (pAdd n u1) j)) → ym_inv u)" (by taut l2 m1))
				(l4 #"ym_deps_ok d c t n → (∃ y (r = mz ∧ ((ym_window p k ⊆ y ∧ ∃ z (z = minus_class y (ym_window p k) ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n (ym_two (ym_space_load y (union_class (ym_deps d a) (ym_deps d b)) c) (ym_space_store z (union_class (ym_deps d a) (ym_deps d b)) c))) (pAdd n u2) j)) ∨ (¬ ym_window p k ⊆ y ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c u1 (bytes_cat t n (bytes_one (ym_space_load y (union_class (ym_deps d a) (ym_deps d b)) c))) (pAdd n u1) j))) → ym_inv u)" (!! opsElim y l3))
				(l5 #"ym_deps_ok d c t n → (((f = ym_munmap a b ∧ yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ (ym_page p ∧ ym_page k)) ∧ ((linux_amd64_error r ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x empty_class) c e t n j) ∨ ∃ y (r = mz ∧ ((ym_window p k ⊆ y ∧ ∃ z (z = minus_class y (ym_window p k) ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n (ym_two (ym_space_load y (union_class (ym_deps d a) (ym_deps d b)) c) (ym_space_store z (union_class (ym_deps d a) (ym_deps d b)) c))) (pAdd n u2) j)) ∨ (¬ ym_window p k ⊆ y ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c u1 (bytes_cat t n (bytes_one (ym_space_load y (union_class (ym_deps d a) (ym_deps d b)) c))) (pAdd n u1) j)))) → ym_inv u)" (by taut e0 q l4))
				(l6 #"ym_deps_ok d c t n → (∃ a ∃ b ∃ p ∃ k ∃ r (((f = ym_munmap a b ∧ yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ (ym_page p ∧ ym_page k)) ∧ ((linux_amd64_error r ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x empty_class) c e t n j) ∨ ∃ y (r = mz ∧ ((ym_window p k ⊆ y ∧ ∃ z (z = minus_class y (ym_window p k) ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n (ym_two (ym_space_load y (union_class (ym_deps d a) (ym_deps d b)) c) (ym_space_store z (union_class (ym_deps d a) (ym_deps d b)) c))) (pAdd n u2) j)) ∨ (¬ ym_window p k ⊆ y ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c u1 (bytes_cat t n (bytes_one (ym_space_load y (union_class (ym_deps d a) (ym_deps d b)) c))) (pAdd n u1) j))))) → ym_inv u)" (!! opsElim a (!! opsElim b (!! opsElim p (!! opsElim k (!! opsElim r l5))))))
				(by taut v l6)))
		(theorem F ym_inv_forget ((M class) (g d c e t n f j u set)) #"ym_deps_ok d c t n → ym_forget_step M g d c e t n f j u → ym_inv u"
			(proof
				(v #"ym_forget_step M g d c e t n f j u → ∃ a ∃ b ∃ p ∃ k ((f = ym_forget a b ∧ yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k) ∧ ∃ z ∃ w (ym_fill p k z empty_class c w ∧ u = ym_state g d c e (bytes_cat t n w) (pAdd n k) j))" Lid)
				(s1 #"ym_deps_ok d c t n → ym_deps d a ⊆ ym_loads t ∧ c ⊆ ym_loads t" ym_deps_in)
				(e0 #"empty_class ⊆ ym_loads t" empty_sub)
				(q #"ym_fill p k z empty_class c w → empty_class ⊆ ym_loads t ∧ c ⊆ ym_loads t → ym_adds w k (ym_loads t) c" (ym_adds_fill empty_is_set))
				(i #"ym_deps_ok d c t n → ym_adds w k (ym_loads t) c ∧ u = ym_state g d c e (bytes_cat t n w) (pAdd n k) j → ym_inv u" ym_do_adds)
				(l1 #"ym_deps_ok d c t n → (ym_fill p k z empty_class c w ∧ u = ym_state g d c e (bytes_cat t n w) (pAdd n k) j → ym_inv u)" (by taut s1 e0 q i))
				(l2 #"ym_deps_ok d c t n → (∃ z ∃ w (ym_fill p k z empty_class c w ∧ u = ym_state g d c e (bytes_cat t n w) (pAdd n k) j) → ym_inv u)" (!! opsElim z (!! opsElim w l1)))
				(l3 #"ym_deps_ok d c t n → ((f = ym_forget a b ∧ yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k) ∧ ∃ z ∃ w (ym_fill p k z empty_class c w ∧ u = ym_state g d c e (bytes_cat t n w) (pAdd n k) j) → ym_inv u)" (by taut l2))
				(l4 #"ym_deps_ok d c t n → (∃ a ∃ b ∃ p ∃ k ((f = ym_forget a b ∧ yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k) ∧ ∃ z ∃ w (ym_fill p k z empty_class c w ∧ u = ym_state g d c e (bytes_cat t n w) (pAdd n k) j)) → ym_inv u)" (!! opsElim a (!! opsElim b (!! opsElim p (!! opsElim k l3)))))
				(by taut v l4)))
		# Sets of dependencies on more than 1 action
		(theorem F ym_union_sets ((a b set)) #"is_set (union_class a b)"
			(proof
				(m1 #"a ∈ adjoin_class (adjoin_class empty_class a) b ↔ a ∈ adjoin_class empty_class a ∨ a = b" in_adjoin)
				(m2 #"a ∈ adjoin_class empty_class a ↔ a ∈ empty_class ∨ a = a" in_adjoin)
				(m3 #"b ∈ adjoin_class (adjoin_class empty_class a) b ↔ b ∈ adjoin_class empty_class a ∨ b = b" in_adjoin)
				(r1 #"a = a" mEqId)
				(r2 #"b = b" mEqId)
				(c1 #"d = adjoin_class (adjoin_class empty_class a) b → (a ∈ d ↔ a ∈ adjoin_class (adjoin_class empty_class a) b)" (by congr))
				(c2 #"d = adjoin_class (adjoin_class empty_class a) b → (b ∈ d ↔ b ∈ adjoin_class (adjoin_class empty_class a) b)" (by congr))
				(w1 #"a ∈ d ↔ a ∈_set d" (bitr set_mem mMember))
				(w2 #"b ∈ d ↔ b ∈_set d" (bitr set_mem mMember))
				(xa #"x ∈ a ↔ x ∈_set a" (bitr set_mem mMember))
				(xb #"x ∈ b ↔ x ∈_set b" (bitr set_mem mMember))
				(xu #"x ∈ u ↔ x ∈_set u" (bitr set_mem mMember))
				(u1 #"ym_union_in u d → x ∈_set a ∧ a ∈_set d → x ∈_set u" ym_union_at)
				(u2 #"ym_union_in u d → x ∈_set b ∧ b ∈_set d → x ∈_set u" ym_union_at)
				(g1 #"ym_union_in u d ∧ d = adjoin_class (adjoin_class empty_class a) b → (x ∈ a → x ∈ u)" (by taut m1 m2 r1 c1 w1 xa xu u1))
				(g2 #"ym_union_in u d ∧ d = adjoin_class (adjoin_class empty_class a) b → (x ∈ b → x ∈ u)" (by taut m3 r2 c2 w2 xb xu u2))
				(h1 #"ym_union_in u d ∧ d = adjoin_class (adjoin_class empty_class a) b → a ⊆ u" (!! iald x g1))
				(h2 #"ym_union_in u d ∧ d = adjoin_class (adjoin_class empty_class a) b → b ⊆ u" (!! iald x g2))
				(s #"a ⊆ u ∧ b ⊆ u → union_class a b ⊆ u" union_sub)
				(i #"union_class a b ⊆ u → is_set (union_class a b)" (ax_mp set_is_set sub_is_set))
				(k #"ym_union_in u d → (d = adjoin_class (adjoin_class empty_class a) b → is_set (union_class a b))" (by taut h1 h2 s i))
				(k2 #"d = adjoin_class (adjoin_class empty_class a) b → is_set (union_class a b)" (ax_mp (!! ax_un u x z) (!! eex u k)))
				(ax_mp (ax_mp (ax_mp empty_is_set ym_adjoin_set) ym_adjoin_set) (!! eex d k2))))
		(theorem F ym_union_set ((B class) (a set)) #"is_set B → is_set (union_class a B)"
			(proof
				(s #"is_set (union_class a b)" ym_union_sets)
				(c #"b = B → (is_set (union_class a b) ↔ is_set (union_class a B))" (by congr))
				(k #"b = B → is_set (union_class a B)" (by taut s c))
				(!! eex b k)))
		(theorem F ym_loads_bound ((s u v set)) #"ym_union_in u s ∧ ym_union_in v u → ym_loads s ⊆ v"
			(proof
				(m #"i ∈ ym_loads s ↔ ∃ z (bytes_at s i z ∧ ym_of_kind z kind_read)" (!! ym_loads_at z))
				(b #"bytes_at s i z ↔ pr i z ∈ s" xEdge)
				(b1 #"bytes_at s i z → pair i z ∈ s" (bi1i b))
				(q0 #"p = pair i z → (p ∈ s ↔ pair i z ∈ s)" (by congr))
				(pm #"p ∈ s ↔ p ∈_set s" (bitr set_mem mMember))
				(o #"q ∈_class pair i z ↔ upair i i q ∨ upair i z q" pair_at)
				(oe #"p = pair i z → (q ∈_class p ↔ q ∈_class pair i z)" bCEval)
				(om #"q ∈_class p ↔ q ∈_set p" mMember)
				(ur #"upair i z q → i ∈_set q" upLeft)
				(u1 #"ym_union_in u s → q ∈_set p ∧ p ∈_set s → q ∈_set u" ym_union_at)
				(u2 #"ym_union_in v u → i ∈_set q ∧ q ∈_set u → i ∈_set v" ym_union_at)
				(k1 #"upair i z q → p = pair i z → ym_union_in u s ∧ ym_union_in v u → pair i z ∈ s → i ∈_set v" (by taut q0 pm o oe om ur u1 u2))
				(k2 #"p = pair i z → ym_union_in u s ∧ ym_union_in v u → pair i z ∈ s → i ∈_set v" (ax_mp pairExists (!! eex q k1)))
				(k3 #"ym_union_in u s ∧ ym_union_in v u → pair i z ∈ s → i ∈_set v" (!! pair_name p k2))
				(vm #"i ∈ v ↔ i ∈_set v" (bitr set_mem mMember))
				(l #"ym_union_in u s ∧ ym_union_in v u → (bytes_at s i z ∧ ym_of_kind z kind_read → i ∈ v)" (by taut b1 k3 vm))
				(l2 #"ym_union_in u s ∧ ym_union_in v u → (∃ z (bytes_at s i z ∧ ym_of_kind z kind_read) → i ∈ v)" (!! opsElim z l))
				(k4 #"ym_union_in u s ∧ ym_union_in v u → (i ∈ ym_loads s → i ∈ v)" (by taut m l2))
				(!! iald i k4)))
		(theorem F ym_loads_set ((S N class)) #"seq_of S N seq_univ → is_set (ym_loads S)"
			(proof
				(a #"is_set (ym_loads s)" (!! ym_bound_set u v ym_loads_bound))
				(c #"s = S → (is_set (ym_loads s) ↔ is_set (ym_loads S))" (by congr))
				(k #"s = S → is_set (ym_loads S)" (by taut a c))
				(m #"seq_of S N seq_univ → ∃ s s = S" (!! seq_materialize s))
				(Lsyl (!! eex s k) m)))
		# Loads of octets
		(theorem F ym_filled_kind ((T P K Z A C class) (i v set) (ha #"is_set A") (hc #"is_set C")) #"bytes_at (ym_filled T P K Z A C) i v → ym_of_kind v T"
			(proof
				(a #"bytes_at (ym_filled T P K Z A C) i v ↔ word_below K i ∧ ∃ b (bytes_at Z i b ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) empty_class A C)" (!! ym_filled_at b))
				(k #"v = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) empty_class A C → ym_of_kind v T" (ym_kind_label empty_is_set ha hc))
				(l #"bytes_at Z i b ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) empty_class A C → ym_of_kind v T" (by taut k))
				(l2 #"∃ b (bytes_at Z i b ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) empty_class A C) → ym_of_kind v T" (!! eex b l))
				(by taut a l2)))
		(theorem F ym_adds_take ((P K Z A W B class) (c set) (ha #"is_set A")) #"ym_take P K Z A c W → A ⊆ B ∧ c ⊆ B → ym_adds W K B c"
			(proof
				(k0 #"kind_read = kind_read" mEqId)
				(k1 #"empty_class = empty_class" mEqId)
				(y #"ym_shape kind_read excl_no empty_class A" (by taut k0 k1 (ym_shape kind_read excl_no empty_class A)))
				(h #"bytes_seq Z K ∧ W = ym_filled kind_read P K Z A c → A ⊆ B ∧ c ⊆ B → ym_adds W K B c" (ym_adds_filled ym_read_set ha y))
				h))
		(theorem F ym_take_new ((P K Z A W S N class) (c set) (ha #"is_set A")) #"ym_take P K Z A c W → ym_new N K ⊆ ym_loads (bytes_cat S N W)"
			(proof
				(h #"ym_take P K Z A c W → bytes_seq Z K ∧ W = ym_filled kind_read P K Z A c" Lid)
				(s #"bytes_seq Z K → word_below K i → ∃ v bytes_at (ym_filled kind_read P K Z A c) i v" (!! ym_filled_some i v))
				(k #"bytes_at (ym_filled kind_read P K Z A c) i v → ym_of_kind v kind_read" (ym_filled_kind ha set_is_set))
				(e #"W = ym_filled kind_read P K Z A c → (bytes_at W i v ↔ bytes_at (ym_filled kind_read P K Z A c) i v)" (by congr))
				(o #"ym_take P K Z A c W → (bytes_at (ym_filled kind_read P K Z A c) i v → bytes_at W i v ∧ ym_of_kind v kind_read)" (by taut h k e))
				(o2 #"ym_take P K Z A c W → (∃ v bytes_at (ym_filled kind_read P K Z A c) i v → ∃ v (bytes_at W i v ∧ ym_of_kind v kind_read))" (!! eximd v o))
				(o3 #"ym_take P K Z A c W → (word_below K i → ∃ v (bytes_at W i v ∧ ym_of_kind v kind_read))" (by taut h s o2))
				(!! ym_new_loads i v o3)))
		# The update of `ym_io`
		(theorem F ym_rlx_set () #"is_set ord_rlx" (proof (s #"xSet (ms mz)" (xSetN (pSuccNat pZeroNat))) s))
		(theorem F ym_io_set () #"is_set ym_io" (proof (s #"is_set (pair (ms (ms (ms mz))) mz)" ym_pair_set) s))
		(theorem F ym_emit_adds ((E D B class) (y c set) (hd #"is_set D")) #"D ⊆ B ∧ c ⊆ B → ym_adds (ym_emit y E D c) u2 B c"
			(proof
				(k0 #"kind_read = kind_read" mEqId)
				(k1 #"empty_class = empty_class" mEqId)
				(k2 #"kind_write = kind_write" mEqId)
				(k3 #"excl_yes = excl_yes" mEqId)
				(h1 #"ym_shape kind_read excl_yes empty_class empty_class" (by taut k0 k1 k3 (ym_shape kind_read excl_yes empty_class empty_class)))
				(h2 #"ym_shape kind_write excl_yes D empty_class" (by taut k1 k2 k3 (ym_shape kind_write excl_yes D empty_class)))
				(e #"empty_class ⊆ B" empty_sub)
				(g1 #"ym_shape kind_read excl_yes empty_class empty_class ∧ ((empty_class ⊆ B ∧ empty_class ⊆ B) ∧ c ⊆ B) → (z = ym_action (pair kind_read (pair ym_io (pair ord_rlx (pair y excl_yes)))) empty_class empty_class c → ym_good z B c)"
					(ym_good_of ym_read_set ym_io_set ym_rlx_set set_is_set ym_yes_set empty_is_set empty_is_set))
				(g2 #"ym_shape kind_write excl_yes D empty_class ∧ ((D ⊆ B ∧ empty_class ⊆ B) ∧ c ⊆ B) → (z = ym_action (pair kind_write (pair ym_io (pair ord_rlx (pair (pair E y) excl_yes)))) D empty_class c → ym_good z B c)"
					(ym_good_of ym_write_set ym_io_set ym_rlx_set ym_pair_set ym_yes_set hd empty_is_set))
				(l1 #"z = ym_action (ym_label_ex kind_read ym_io ord_rlx y) empty_class empty_class c → z = ym_action (pair kind_read (pair ym_io (pair ord_rlx (pair y excl_yes)))) empty_class empty_class c" Lid)
				(l2 #"z = ym_action (ym_label_ex kind_write ym_io ord_rlx (pr E y)) D empty_class c → z = ym_action (pair kind_write (pair ym_io (pair ord_rlx (pair (pair E y) excl_yes)))) D empty_class c" Lid)
				(a1 #"D ⊆ B ∧ c ⊆ B → (z = ym_action (ym_label_ex kind_read ym_io ord_rlx y) empty_class empty_class c → ym_good z B c)" (by taut h1 e g1 l1))
				(a2 #"D ⊆ B ∧ c ⊆ B → (z = ym_action (ym_label_ex kind_write ym_io ord_rlx (pr E y)) D empty_class c → ym_good z B c)" (by taut h2 e g2 l2))
				(a #"D ⊆ B ∧ c ⊆ B → ym_adds (ym_two (ym_action (ym_label_ex kind_read ym_io ord_rlx y) empty_class empty_class c) (ym_action (ym_label_ex kind_write ym_io ord_rlx (pr E y)) D empty_class c)) u2 B c" (!! ym_adds_two z ym_action_set ym_action_set a1 a2))
				a))
		(theorem F ym_emit_updated ((E D T N class) (y c set) (hd #"is_set D")) #"D ⊆ ym_loads T ∧ c ⊆ ym_loads T → ym_updated u2 (ym_emit y E D c) T N c"
			(proof
				(a #"D ⊆ ym_loads T ∧ c ⊆ ym_loads T → ym_adds (ym_emit y E D c) u2 (ym_loads T) c" (ym_emit_adds hd))
				(m #"bytes_at (ym_two (ym_action (ym_label_ex kind_read ym_io ord_rlx y) empty_class empty_class c) (ym_action (ym_label_ex kind_write ym_io ord_rlx (pr E y)) D empty_class c)) j i ↔ (j = mz ∧ i = ym_action (ym_label_ex kind_read ym_io ord_rlx y) empty_class empty_class c) ∨ (j = u1 ∧ i = ym_action (ym_label_ex kind_write ym_io ord_rlx (pr E y)) D empty_class c)" ym_two_at)
				(q #"i = ym_action (ym_label_ex kind_read ym_io ord_rlx y) empty_class empty_class c → ym_of_kind i kind_read" (ym_kind_label_ex empty_is_set empty_is_set set_is_set))
				(f #"j = mz ∧ i = ym_action (ym_label_ex kind_read ym_io ord_rlx y) empty_class empty_class c → bytes_at (ym_two (ym_action (ym_label_ex kind_read ym_io ord_rlx y) empty_class empty_class c) (ym_action (ym_label_ex kind_write ym_io ord_rlx (pr E y)) D empty_class c)) j i ∧ ym_of_kind i kind_read" (by taut m q))
				(g0 #"ym_new N u1 ⊆ ym_loads (bytes_cat T N (ym_two (ym_action (ym_label_ex kind_read ym_io ord_rlx y) empty_class empty_class c) (ym_action (ym_label_ex kind_write ym_io ord_rlx (pr E y)) D empty_class c)))" (!! ym_first_load j i ym_action_set f))
				(g #"ym_new N u1 ⊆ ym_loads (bytes_cat T N (ym_emit y E D c))" g0)
				(by taut a g (ym_updated u2 (ym_emit y E D c) T N c))))
		# Where the dependencies are a set only by a premise
		(theorem F ym_emit_updated_if ((E D T N class) (y c set)) #"is_set D → D ⊆ ym_loads T ∧ c ⊆ ym_loads T → ym_updated u2 (ym_emit y E D c) T N c"
			(proof
				(a #"b ⊆ ym_loads T ∧ c ⊆ ym_loads T → ym_updated u2 (ym_emit y E b c) T N c" (ym_emit_updated set_is_set))
				(j1 #"b = D → (b ⊆ ym_loads T ↔ D ⊆ ym_loads T)" (by congr))
				(j2 #"b = D → (ym_updated u2 (ym_emit y E b c) T N c ↔ ym_updated u2 (ym_emit y E D c) T N c)" (by congr))
				(k #"b = D → (D ⊆ ym_loads T ∧ c ⊆ ym_loads T → ym_updated u2 (ym_emit y E D c) T N c)" (by taut a j1 j2))
				(!! eex b k)))
		(theorem F ym_deps_three ((d c t n i a b q set)) #"ym_deps_ok d c t n → q = union_class (ym_deps d i) (union_class (ym_deps d a) (ym_deps d b)) → q ⊆ ym_loads t ∧ c ⊆ ym_loads t"
			(proof
				(s0 #"ym_deps_ok d c t n → ym_deps d i ⊆ ym_loads t ∧ c ⊆ ym_loads t" ym_deps_in)
				(s1 #"ym_deps_ok d c t n → ym_deps d a ⊆ ym_loads t ∧ c ⊆ ym_loads t" ym_deps_in)
				(s2 #"ym_deps_ok d c t n → ym_deps d b ⊆ ym_loads t ∧ c ⊆ ym_loads t" ym_deps_in)
				(s3 #"ym_deps d a ⊆ ym_loads t ∧ ym_deps d b ⊆ ym_loads t → union_class (ym_deps d a) (ym_deps d b) ⊆ ym_loads t" union_sub)
				(s4 #"ym_deps d i ⊆ ym_loads t ∧ union_class (ym_deps d a) (ym_deps d b) ⊆ ym_loads t → union_class (ym_deps d i) (union_class (ym_deps d a) (ym_deps d b)) ⊆ ym_loads t" union_sub)
				(j #"q = union_class (ym_deps d i) (union_class (ym_deps d a) (ym_deps d b)) → (q ⊆ ym_loads t ↔ union_class (ym_deps d i) (union_class (ym_deps d a) (ym_deps d b)) ⊆ ym_loads t)" (by congr))
				(by taut s0 s1 s2 s3 s4 j)))
		(theorem F ym_deps_part ((d c t n i q m set)) #"ym_deps_ok d c t n → q ⊆ ym_loads t ∧ c ⊆ ym_loads t → m = q ∨ m = ym_deps d i → m ⊆ ym_loads t"
			(proof
				(s #"ym_deps_ok d c t n → ym_deps d i ⊆ ym_loads t ∧ c ⊆ ym_loads t" ym_deps_in)
				(j1 #"m = q → (m ⊆ ym_loads t ↔ q ⊆ ym_loads t)" (by congr))
				(j2 #"m = ym_deps d i → (m ⊆ ym_loads t ↔ ym_deps d i ⊆ ym_loads t)" (by congr))
				(by taut s j1 j2)))
		(theorem F ym_read_ok ((E P K Z V class) (d c t n x y q m set))
			#"ym_deps_ok d c t n → q ⊆ ym_loads t ∧ c ⊆ ym_loads t → m ⊆ ym_loads t → ym_fill P K Z (union_class m (ym_new n u1)) c V → ym_deps_ok (ym_deps_set d x (ym_new n u1)) c (bytes_cat t n (bytes_cat (ym_emit y E q c) u2 V)) (pAdd n (pAdd u2 K))"
			(proof
				(p #"q ⊆ ym_loads t ∧ c ⊆ ym_loads t → ym_updated u2 (ym_emit y E q c) t n c" (ym_emit_updated set_is_set))
				(k #"ym_updated u2 (ym_emit y E q c) t n c → ym_adds (ym_emit y E q c) u2 (ym_loads t) c ∧ ym_new n u1 ⊆ ym_loads (bytes_cat t n (ym_emit y E q c))" Lid)
				(lc #"ym_loads t ⊆ ym_loads (bytes_cat t n (ym_emit y E q c))" ym_loads_cat)
				(lt #"m ⊆ ym_loads t ∧ ym_loads t ⊆ ym_loads (bytes_cat t n (ym_emit y E q c)) → m ⊆ ym_loads (bytes_cat t n (ym_emit y E q c))" sub_trans)
				(un #"m ⊆ ym_loads (bytes_cat t n (ym_emit y E q c)) ∧ ym_new n u1 ⊆ ym_loads (bytes_cat t n (ym_emit y E q c)) → union_class m (ym_new n u1) ⊆ ym_loads (bytes_cat t n (ym_emit y E q c))" union_sub)
				(a #"ym_deps_ok d c t n → ym_updated u2 (ym_emit y E q c) t n c → union_class m (ym_new n u1) ⊆ ym_loads (bytes_cat t n (ym_emit y E q c)) → ym_fill P K Z (union_class m (ym_new n u1)) c V → ym_deps_ok (ym_deps_set d x (ym_new n u1)) c (bytes_cat t n (bytes_cat (ym_emit y E q c) u2 V)) (pAdd n (pAdd u2 K))" (ym_append_stores (ax_mp ym_new_set ym_union_set)))
				(by taut p k lc lt un a)))
		(theorem F ym_write_ok ((E P K Z W class) (d c t n x y q m set))
			#"ym_deps_ok d c t n → q ⊆ ym_loads t ∧ c ⊆ ym_loads t → m ⊆ ym_loads t → ym_take P K Z m c W → ym_deps_ok (ym_deps_set d x (ym_new (pAdd n K) u1)) c (bytes_cat t n (bytes_cat W K (ym_emit y E (union_class q (ym_new n K)) c))) (pAdd n (pAdd K u2))"
			(proof
				(a1 #"ym_take P K Z m c W → m ⊆ ym_loads t ∧ c ⊆ ym_loads t → ym_adds W K (ym_loads t) c" (ym_adds_take set_is_set))
				(r #"ym_deps_ok d c t n → range_class d ⊆ ym_loads (bytes_cat t n W)" ym_range_cat)
				(a2 #"(ym_deps_ok d c t n ∧ ym_adds W K (ym_loads t) c) ∧ range_class d ⊆ ym_loads (bytes_cat t n W) → ym_deps_ok d c (bytes_cat t n W) (pAdd n K)" ym_append)
				(s1 #"ym_deps_ok d c (bytes_cat t n W) (pAdd n K) → seq_of (bytes_cat t n W) (pAdd n K) seq_univ ∧ (range_class d ⊆ ym_loads (bytes_cat t n W) ∧ c ⊆ ym_loads (bytes_cat t n W))" ym_ok_seq)
				(nw #"ym_take P K Z m c W → ym_new n K ⊆ ym_loads (bytes_cat t n W)" (ym_take_new set_is_set))
				(lc #"ym_loads t ⊆ ym_loads (bytes_cat t n W)" ym_loads_cat)
				(lt #"q ⊆ ym_loads t ∧ ym_loads t ⊆ ym_loads (bytes_cat t n W) → q ⊆ ym_loads (bytes_cat t n W)" sub_trans)
				(un #"q ⊆ ym_loads (bytes_cat t n W) ∧ ym_new n K ⊆ ym_loads (bytes_cat t n W) → union_class q (ym_new n K) ⊆ ym_loads (bytes_cat t n W)" union_sub)
				(i1 #"seq_of (bytes_cat t n W) (pAdd n K) seq_univ → is_set (ym_loads (bytes_cat t n W))" ym_loads_set)
				(i2 #"is_set (ym_loads (bytes_cat t n W)) → union_class q (ym_new n K) ⊆ ym_loads (bytes_cat t n W) → is_set (union_class q (ym_new n K))" sub_is_set)
				(p #"is_set (union_class q (ym_new n K)) → union_class q (ym_new n K) ⊆ ym_loads (bytes_cat t n W) ∧ c ⊆ ym_loads (bytes_cat t n W) → ym_updated u2 (ym_emit y E (union_class q (ym_new n K)) c) (bytes_cat t n W) (pAdd n K) c" ym_emit_updated_if)
				(k #"ym_updated u2 (ym_emit y E (union_class q (ym_new n K)) c) (bytes_cat t n W) (pAdd n K) c → ym_adds (ym_emit y E (union_class q (ym_new n K)) c) u2 (ym_loads (bytes_cat t n W)) c ∧ ym_new (pAdd n K) u1 ⊆ ym_loads (bytes_cat (bytes_cat t n W) (pAdd n K) (ym_emit y E (union_class q (ym_new n K)) c))" Lid)
				(a3 #"ym_deps_ok d c (bytes_cat t n W) (pAdd n K) → ym_updated u2 (ym_emit y E (union_class q (ym_new n K)) c) (bytes_cat t n W) (pAdd n K) c → ym_deps_ok (ym_deps_set d x (ym_new (pAdd n K) u1)) c (bytes_cat (bytes_cat t n W) (pAdd n K) (ym_emit y E (union_class q (ym_new n K)) c)) (pAdd (pAdd n K) u2)" ym_append_new)
				(q1 #"ym_deps_ok d c t n → seq_of t n seq_univ ∧ (range_class d ⊆ ym_loads t ∧ c ⊆ ym_loads t)" ym_ok_seq)
				(q2 #"ym_adds W K (ym_loads t) c → seq_of W K seq_univ ∧ (bytes_at W i z → ym_good z (ym_loads t) c)" ym_adds_at)
				(q3 #"ym_adds (ym_emit y E (union_class q (ym_new n K)) c) u2 (ym_loads (bytes_cat t n W)) c → seq_of (ym_emit y E (union_class q (ym_new n K)) c) u2 seq_univ ∧ (bytes_at (ym_emit y E (union_class q (ym_new n K)) c) i z → ym_good z (ym_loads (bytes_cat t n W)) c)" ym_adds_at)
				(j #"seq_of t n seq_univ → seq_of W K seq_univ → seq_of (ym_emit y E (union_class q (ym_new n K)) c) u2 seq_univ → ym_deps_ok (ym_deps_set d x (ym_new (pAdd n K) u1)) c (bytes_cat (bytes_cat t n W) (pAdd n K) (ym_emit y E (union_class q (ym_new n K)) c)) (pAdd (pAdd n K) u2) → ym_deps_ok (ym_deps_set d x (ym_new (pAdd n K) u1)) c (bytes_cat t n (bytes_cat W K (ym_emit y E (union_class q (ym_new n K)) c))) (pAdd n (pAdd K u2))" ym_ok_assoc)
				(g1 #"ym_deps_ok d c t n ∧ (q ⊆ ym_loads t ∧ c ⊆ ym_loads t) ∧ m ⊆ ym_loads t ∧ ym_take P K Z m c W → ym_adds W K (ym_loads t) c ∧ ym_deps_ok d c (bytes_cat t n W) (pAdd n K)" (by taut a1 r a2))
				(g2 #"ym_deps_ok d c t n ∧ (q ⊆ ym_loads t ∧ c ⊆ ym_loads t) ∧ m ⊆ ym_loads t ∧ ym_take P K Z m c W → ym_updated u2 (ym_emit y E (union_class q (ym_new n K)) c) (bytes_cat t n W) (pAdd n K) c" (by taut g1 s1 nw lc lt un i1 i2 p))
				(by taut g1 g2 k a3 q1 q2 q3 j)))
		(theorem F ym_inv_read ((M class) (g d c e t n x f j u set)) #"ym_deps_ok d c t n → ym_read_step M g d c e t n x f j u → ym_inv u"
			(proof
				(v0 #"ym_read_step M g d c e t n x f j u → ∃ i ∃ a ∃ b ∃ v ∃ p ∃ k ((yb_at g i (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k) ∧ ∃ r ∃ y ∃ z ∃ h ∃ o ∃ w ∃ q ∃ m ((ym_running y ∧ bytes_seq z k) ∧ ((linux_amd64_count k r ∧ h = bytes_slice z mz r ∧ m = q) ∨ (linux_amd64_error r ∧ h = bytes_empty ∧ m = ym_deps d i)) ∧ ((f = linux_amd64_read i a b ∧ o = linux_amd64_readEvent v k r h) ∨ (f = linux_amd64_list i a b ∧ o = linux_amd64_listEvent v k r h)) ∧ q = union_class (ym_deps d i) (union_class (ym_deps d a) (ym_deps d b)) ∧ ym_fill p k z (union_class m (ym_new n u1)) c w ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n (bytes_cat (ym_emit y o q c) u2 w)) (pAdd n (pAdd u2 k)) j))" Lid)
				(s #"ym_deps_ok d c t n → q = union_class (ym_deps d i) (union_class (ym_deps d a) (ym_deps d b)) → q ⊆ ym_loads t ∧ c ⊆ ym_loads t" ym_deps_three)
				(s1 #"ym_deps_ok d c t n → q ⊆ ym_loads t ∧ c ⊆ ym_loads t → m = q ∨ m = ym_deps d i → m ⊆ ym_loads t" ym_deps_part)
				(b1 #"ym_deps_ok d c t n → q ⊆ ym_loads t ∧ c ⊆ ym_loads t → m ⊆ ym_loads t → ym_fill p k z (union_class m (ym_new n u1)) c w → ym_deps_ok (ym_deps_set d x (ym_new n u1)) c (bytes_cat t n (bytes_cat (ym_emit y o q c) u2 w)) (pAdd n (pAdd u2 k))" ym_read_ok)
				(b2 #"ym_deps_ok (ym_deps_set d x (ym_new n u1)) c (bytes_cat t n (bytes_cat (ym_emit y o q c) u2 w)) (pAdd n (pAdd u2 k)) ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n (bytes_cat (ym_emit y o q c) u2 w)) (pAdd n (pAdd u2 k)) j → ym_inv u" (ym_inv_of set_is_set))
				(l1 #"ym_deps_ok d c t n → ((ym_running y ∧ bytes_seq z k) ∧ ((linux_amd64_count k r ∧ h = bytes_slice z mz r ∧ m = q) ∨ (linux_amd64_error r ∧ h = bytes_empty ∧ m = ym_deps d i)) ∧ ((f = linux_amd64_read i a b ∧ o = linux_amd64_readEvent v k r h) ∨ (f = linux_amd64_list i a b ∧ o = linux_amd64_listEvent v k r h)) ∧ q = union_class (ym_deps d i) (union_class (ym_deps d a) (ym_deps d b)) ∧ ym_fill p k z (union_class m (ym_new n u1)) c w ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n (bytes_cat (ym_emit y o q c) u2 w)) (pAdd n (pAdd u2 k)) j → ym_inv u)" (by taut s s1 b1 b2))
				(l2 #"ym_deps_ok d c t n → (∃ r ∃ y ∃ z ∃ h ∃ o ∃ w ∃ q ∃ m ((ym_running y ∧ bytes_seq z k) ∧ ((linux_amd64_count k r ∧ h = bytes_slice z mz r ∧ m = q) ∨ (linux_amd64_error r ∧ h = bytes_empty ∧ m = ym_deps d i)) ∧ ((f = linux_amd64_read i a b ∧ o = linux_amd64_readEvent v k r h) ∨ (f = linux_amd64_list i a b ∧ o = linux_amd64_listEvent v k r h)) ∧ q = union_class (ym_deps d i) (union_class (ym_deps d a) (ym_deps d b)) ∧ ym_fill p k z (union_class m (ym_new n u1)) c w ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n (bytes_cat (ym_emit y o q c) u2 w)) (pAdd n (pAdd u2 k)) j) → ym_inv u)"
					(!! opsElim r (!! opsElim y (!! opsElim z (!! opsElim h (!! opsElim o (!! opsElim w (!! opsElim q (!! opsElim m l1)))))))))
				(l3 #"ym_deps_ok d c t n → ((yb_at g i (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k) ∧ ∃ r ∃ y ∃ z ∃ h ∃ o ∃ w ∃ q ∃ m ((ym_running y ∧ bytes_seq z k) ∧ ((linux_amd64_count k r ∧ h = bytes_slice z mz r ∧ m = q) ∨ (linux_amd64_error r ∧ h = bytes_empty ∧ m = ym_deps d i)) ∧ ((f = linux_amd64_read i a b ∧ o = linux_amd64_readEvent v k r h) ∨ (f = linux_amd64_list i a b ∧ o = linux_amd64_listEvent v k r h)) ∧ q = union_class (ym_deps d i) (union_class (ym_deps d a) (ym_deps d b)) ∧ ym_fill p k z (union_class m (ym_new n u1)) c w ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n (bytes_cat (ym_emit y o q c) u2 w)) (pAdd n (pAdd u2 k)) j) → ym_inv u)" (by taut l2))
				(l4 #"ym_deps_ok d c t n → (∃ i ∃ a ∃ b ∃ v ∃ p ∃ k ((yb_at g i (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k) ∧ ∃ r ∃ y ∃ z ∃ h ∃ o ∃ w ∃ q ∃ m ((ym_running y ∧ bytes_seq z k) ∧ ((linux_amd64_count k r ∧ h = bytes_slice z mz r ∧ m = q) ∨ (linux_amd64_error r ∧ h = bytes_empty ∧ m = ym_deps d i)) ∧ ((f = linux_amd64_read i a b ∧ o = linux_amd64_readEvent v k r h) ∨ (f = linux_amd64_list i a b ∧ o = linux_amd64_listEvent v k r h)) ∧ q = union_class (ym_deps d i) (union_class (ym_deps d a) (ym_deps d b)) ∧ ym_fill p k z (union_class m (ym_new n u1)) c w ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n (bytes_cat (ym_emit y o q c) u2 w)) (pAdd n (pAdd u2 k)) j)) → ym_inv u)"
					(!! opsElim i (!! opsElim a (!! opsElim b (!! opsElim v (!! opsElim p (!! opsElim k l3)))))))
				(by taut v0 l4)))
		(theorem F ym_inv_write ((M class) (g d c e t n x f j u set)) #"ym_deps_ok d c t n → ym_write_step M g d c e t n x f j u → ym_inv u"
			(proof
				(v0 #"ym_write_step M g d c e t n x f j u → ∃ i ∃ a ∃ b ∃ v ∃ p ∃ k ((f = linux_amd64_write i a b ∧ yb_at g i (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k) ∧ ∃ r ∃ y ∃ z ∃ w ∃ q ∃ m ((ym_running y ∧ ((linux_amd64_count k r ∧ m = q) ∨ (linux_amd64_error r ∧ m = ym_deps d i))) ∧ q = union_class (ym_deps d i) (union_class (ym_deps d a) (ym_deps d b)) ∧ ym_take p k z m c w ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new (pAdd n k) u1)) c e (bytes_cat t n (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v z r) (union_class q (ym_new n k)) c))) (pAdd n (pAdd k u2)) j))" Lid)
				(s #"ym_deps_ok d c t n → q = union_class (ym_deps d i) (union_class (ym_deps d a) (ym_deps d b)) → q ⊆ ym_loads t ∧ c ⊆ ym_loads t" ym_deps_three)
				(s1 #"ym_deps_ok d c t n → q ⊆ ym_loads t ∧ c ⊆ ym_loads t → m = q ∨ m = ym_deps d i → m ⊆ ym_loads t" ym_deps_part)
				(b1 #"ym_deps_ok d c t n → q ⊆ ym_loads t ∧ c ⊆ ym_loads t → m ⊆ ym_loads t → ym_take p k z m c w → ym_deps_ok (ym_deps_set d x (ym_new (pAdd n k) u1)) c (bytes_cat t n (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v z r) (union_class q (ym_new n k)) c))) (pAdd n (pAdd k u2))" ym_write_ok)
				(b2 #"ym_deps_ok (ym_deps_set d x (ym_new (pAdd n k) u1)) c (bytes_cat t n (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v z r) (union_class q (ym_new n k)) c))) (pAdd n (pAdd k u2)) ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new (pAdd n k) u1)) c e (bytes_cat t n (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v z r) (union_class q (ym_new n k)) c))) (pAdd n (pAdd k u2)) j → ym_inv u" (ym_inv_of set_is_set))
				(l1 #"ym_deps_ok d c t n → ((ym_running y ∧ ((linux_amd64_count k r ∧ m = q) ∨ (linux_amd64_error r ∧ m = ym_deps d i))) ∧ q = union_class (ym_deps d i) (union_class (ym_deps d a) (ym_deps d b)) ∧ ym_take p k z m c w ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new (pAdd n k) u1)) c e (bytes_cat t n (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v z r) (union_class q (ym_new n k)) c))) (pAdd n (pAdd k u2)) j → ym_inv u)" (by taut s s1 b1 b2))
				(l2 #"ym_deps_ok d c t n → (∃ r ∃ y ∃ z ∃ w ∃ q ∃ m ((ym_running y ∧ ((linux_amd64_count k r ∧ m = q) ∨ (linux_amd64_error r ∧ m = ym_deps d i))) ∧ q = union_class (ym_deps d i) (union_class (ym_deps d a) (ym_deps d b)) ∧ ym_take p k z m c w ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new (pAdd n k) u1)) c e (bytes_cat t n (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v z r) (union_class q (ym_new n k)) c))) (pAdd n (pAdd k u2)) j) → ym_inv u)"
					(!! opsElim r (!! opsElim y (!! opsElim z (!! opsElim w (!! opsElim q (!! opsElim m l1)))))))
				(l3 #"ym_deps_ok d c t n → ((f = linux_amd64_write i a b ∧ yb_at g i (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k) ∧ ∃ r ∃ y ∃ z ∃ w ∃ q ∃ m ((ym_running y ∧ ((linux_amd64_count k r ∧ m = q) ∨ (linux_amd64_error r ∧ m = ym_deps d i))) ∧ q = union_class (ym_deps d i) (union_class (ym_deps d a) (ym_deps d b)) ∧ ym_take p k z m c w ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new (pAdd n k) u1)) c e (bytes_cat t n (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v z r) (union_class q (ym_new n k)) c))) (pAdd n (pAdd k u2)) j) → ym_inv u)" (by taut l2))
				(l4 #"ym_deps_ok d c t n → (∃ i ∃ a ∃ b ∃ v ∃ p ∃ k ((f = linux_amd64_write i a b ∧ yb_at g i (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k) ∧ ∃ r ∃ y ∃ z ∃ w ∃ q ∃ m ((ym_running y ∧ ((linux_amd64_count k r ∧ m = q) ∨ (linux_amd64_error r ∧ m = ym_deps d i))) ∧ q = union_class (ym_deps d i) (union_class (ym_deps d a) (ym_deps d b)) ∧ ym_take p k z m c w ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new (pAdd n k) u1)) c e (bytes_cat t n (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v z r) (union_class q (ym_new n k)) c))) (pAdd n (pAdd k u2)) j)) → ym_inv u)"
					(!! opsElim i (!! opsElim a (!! opsElim b (!! opsElim v (!! opsElim p (!! opsElim k l3)))))))
				(by taut v0 l4)))
		(theorem F ym_inv_exit ((g d c e t n k u set)) #"ym_deps_ok d c t n → ym_exit_step g d c e t n k u → ym_inv u"
			(proof
				(v0 #"ym_exit_step g d c e t n k u → ∃ a ∃ v ∃ y ((k = linux_amd64_exit a ∧ yb_at g a (yb_bv u40) v) ∧ ym_running y ∧ u = ym_state g d c e (bytes_cat t n (ym_emit y (linux_amd64_exitEvent v) (ym_deps d a) c)) (pAdd n u2) mz)" Lid)
				(s #"ym_deps_ok d c t n → ym_deps d a ⊆ ym_loads t ∧ c ⊆ ym_loads t" ym_deps_in)
				(p #"ym_deps d a ⊆ ym_loads t ∧ c ⊆ ym_loads t → ym_adds (ym_emit y (linux_amd64_exitEvent v) (ym_deps d a) c) u2 (ym_loads t) c" (ym_emit_adds ym_deps_set_is_set))
				(r #"ym_deps_ok d c t n → range_class d ⊆ ym_loads (bytes_cat t n (ym_emit y (linux_amd64_exitEvent v) (ym_deps d a) c))" ym_range_cat)
				(b #"(ym_deps_ok d c t n ∧ ym_adds (ym_emit y (linux_amd64_exitEvent v) (ym_deps d a) c) u2 (ym_loads t) c) ∧ range_class d ⊆ ym_loads (bytes_cat t n (ym_emit y (linux_amd64_exitEvent v) (ym_deps d a) c)) → ym_deps_ok d c (bytes_cat t n (ym_emit y (linux_amd64_exitEvent v) (ym_deps d a) c)) (pAdd n u2)" ym_append)
				(z #"is_set mz" ym_no_set)
				(i #"ym_deps_ok d c (bytes_cat t n (ym_emit y (linux_amd64_exitEvent v) (ym_deps d a) c)) (pAdd n u2) ∧ u = ym_state g d c e (bytes_cat t n (ym_emit y (linux_amd64_exitEvent v) (ym_deps d a) c)) (pAdd n u2) mz → ym_inv u" (ym_inv_of z))
				(l #"ym_deps_ok d c t n → ((k = linux_amd64_exit a ∧ yb_at g a (yb_bv u40) v) ∧ ym_running y ∧ u = ym_state g d c e (bytes_cat t n (ym_emit y (linux_amd64_exitEvent v) (ym_deps d a) c)) (pAdd n u2) mz → ym_inv u)" (by taut s p r b i))
				(l2 #"ym_deps_ok d c t n → (∃ a ∃ v ∃ y ((k = linux_amd64_exit a ∧ yb_at g a (yb_bv u40) v) ∧ ym_running y ∧ u = ym_state g d c e (bytes_cat t n (ym_emit y (linux_amd64_exitEvent v) (ym_deps d a) c)) (pAdd n u2) mz) → ym_inv u)" (!! opsElim a (!! opsElim v (!! opsElim y l))))
				(by taut v0 l2)))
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
				(m0 #"related (relation p q (∃ g ∃ d ∃ c ∃ e ∃ t ∃ n ∃ k (p = ym_state g d c e t n k ∧ (∃ x ∃ f ∃ j (k = yb_let x f j ∧ ym_lets P L M g d c e t n x f j q) ∨ ym_exit_step g d c e t n k q ∨ ∃ f ∃ j (k = yb_do f j ∧ ym_dos M g d c e t n f j q) ∨ ∃ x ∃ i ∃ j (k = yb_branch x i j ∧ ∃ z ((yb_at g x (yb_bv u1) u1 ∧ z = i ∨ yb_at g x (yb_bv u1) mz ∧ z = j) ∧ q = ym_state g d (union_class c (ym_deps d x)) e t n z)) ∨ ∃ a ∃ j (yb_argsOk g a ∧ (∃ b (k = yb_jump b a ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P ∧ q = ym_state (yb_args g a) (ym_deps_args d a) c e t n j) ∨ ∃ x ∃ w (k = yb_jumpInd x a ∧ (yb_at g x (yb_code (yb_types (yb_args g a))) w ∧ yb_blockAt P L (yb_types (yb_args g a)) w j) ∧ q = ym_state (yb_args g a) (ym_deps_args d a) (union_class c (ym_deps d x)) e t n j))))))) s u ↔ ∃ p ∃ q (pair s u = pair p q ∧ ∃ g ∃ d ∃ c ∃ e ∃ t ∃ n ∃ k (p = ym_state g d c e t n k ∧ (∃ x ∃ f ∃ j (k = yb_let x f j ∧ ym_lets P L M g d c e t n x f j q) ∨ ym_exit_step g d c e t n k q ∨ ∃ f ∃ j (k = yb_do f j ∧ ym_dos M g d c e t n f j q) ∨ ∃ x ∃ i ∃ j (k = yb_branch x i j ∧ ∃ z ((yb_at g x (yb_bv u1) u1 ∧ z = i ∨ yb_at g x (yb_bv u1) mz ∧ z = j) ∧ q = ym_state g d (union_class c (ym_deps d x)) e t n z)) ∨ ∃ a ∃ j (yb_argsOk g a ∧ (∃ b (k = yb_jump b a ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P ∧ q = ym_state (yb_args g a) (ym_deps_args d a) c e t n j) ∨ ∃ x ∃ w (k = yb_jumpInd x a ∧ (yb_at g x (yb_code (yb_types (yb_args g a))) w ∧ yb_blockAt P L (yb_types (yb_args g a)) w j) ∧ q = ym_state (yb_args g a) (ym_deps_args d a) (union_class c (ym_deps d x)) e t n j))))))"
					(ax_mp ym_pair_set (!! in_relation p q)))
				(m #"related (ym_step P L M) s u → ∃ p ∃ q (pair s u = pair p q ∧ ∃ g ∃ d ∃ c ∃ e ∃ t ∃ n ∃ k (p = ym_state g d c e t n k ∧ (∃ x ∃ f ∃ j (k = yb_let x f j ∧ ym_lets P L M g d c e t n x f j q) ∨ ym_exit_step g d c e t n k q ∨ ∃ f ∃ j (k = yb_do f j ∧ ym_dos M g d c e t n f j q) ∨ ∃ x ∃ i ∃ j (k = yb_branch x i j ∧ ∃ z ((yb_at g x (yb_bv u1) u1 ∧ z = i ∨ yb_at g x (yb_bv u1) mz ∧ z = j) ∧ q = ym_state g d (union_class c (ym_deps d x)) e t n z)) ∨ ∃ a ∃ j (yb_argsOk g a ∧ (∃ b (k = yb_jump b a ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P ∧ q = ym_state (yb_args g a) (ym_deps_args d a) c e t n j) ∨ ∃ x ∃ w (k = yb_jumpInd x a ∧ (yb_at g x (yb_code (yb_types (yb_args g a))) w ∧ yb_blockAt P L (yb_types (yb_args g a)) w j) ∧ q = ym_state (yb_args g a) (ym_deps_args d a) (union_class c (ym_deps d x)) e t n j))))))" (bi1i m0))
				(l1 #"ym_deps_ok d c t n → ym_let_step P L M g d c e t n x f j q → ym_inv q" ym_inv_let)
				(la #"ym_deps_ok d c t n → ym_update_step M g d c e t n x f j q → ym_inv q" ym_inv_update)
				(oa #"ym_deps_ok d c t n → ym_fence_step g d c e t n f j q → ym_inv q" ym_inv_fence)
				(lb #"ym_deps_ok d c t n → ym_mmap_step g d c e t n x f j q → ym_inv q" ym_inv_mmap)
				(lc #"ym_deps_ok d c t n → ym_munmap_step g d c e t n x f j q → ym_inv q" ym_inv_munmap)
				(ld #"ym_deps_ok d c t n → ym_read_step M g d c e t n x f j q → ym_inv q" ym_inv_read)
				(le #"ym_deps_ok d c t n → ym_write_step M g d c e t n x f j q → ym_inv q" ym_inv_write)
				(lx #"ym_deps_ok d c t n → ym_exit_step g d c e t n k q → ym_inv q" ym_inv_exit)
				(ob #"ym_deps_ok d c t n → ym_forget_step M g d c e t n f j q → ym_inv q" ym_inv_forget)
				(l2 #"ym_deps_ok d c t n → (k = yb_let x f j ∧ ym_lets P L M g d c e t n x f j q → ym_inv q)" (by taut l1 la lb lc ld le (ym_lets P L M g d c e t n x f j q)))
				(l3 #"ym_deps_ok d c t n → (∃ x ∃ f ∃ j (k = yb_let x f j ∧ ym_lets P L M g d c e t n x f j q) → ym_inv q)" (!! opsElim x (!! opsElim f (!! opsElim j l2))))
				(o1 #"ym_deps_ok d c t n → ym_do_step M g d c e t n f j q → ym_inv q" ym_inv_do)
				(o2 #"ym_deps_ok d c t n → (k = yb_do f j ∧ ym_dos M g d c e t n f j q → ym_inv q)" (by taut o1 oa ob (ym_dos M g d c e t n f j q)))
				(o3 #"ym_deps_ok d c t n → (∃ f ∃ j (k = yb_do f j ∧ ym_dos M g d c e t n f j q) → ym_inv q)" (!! opsElim f (!! opsElim j o2)))
				(b3 #"ym_deps_ok d c t n → (∃ x ∃ i ∃ j (k = yb_branch x i j ∧ ∃ z ((yb_at g x (yb_bv u1) u1 ∧ z = i ∨ yb_at g x (yb_bv u1) mz ∧ z = j) ∧ q = ym_state g d (union_class c (ym_deps d x)) e t n z)) → ym_inv q)" (!! ym_inv_branch x i j z))
				(j3 #"ym_deps_ok d c t n → (∃ a ∃ j (yb_argsOk g a ∧ (∃ b (k = yb_jump b a ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P ∧ q = ym_state (yb_args g a) (ym_deps_args d a) c e t n j) ∨ ∃ x ∃ w (k = yb_jumpInd x a ∧ (yb_at g x (yb_code (yb_types (yb_args g a))) w ∧ yb_blockAt P L (yb_types (yb_args g a)) w j) ∧ q = ym_state (yb_args g a) (ym_deps_args d a) (union_class c (ym_deps d x)) e t n j))) → ym_inv q)" (!! ym_inv_jump x a b w j))
				(at #"ym_inv p → p = ym_state g d c e t n k → ym_deps_ok d c t n" ym_inv_at)
				(k1 #"ym_inv p → (p = ym_state g d c e t n k ∧ (∃ x ∃ f ∃ j (k = yb_let x f j ∧ ym_lets P L M g d c e t n x f j q) ∨ ym_exit_step g d c e t n k q ∨ ∃ f ∃ j (k = yb_do f j ∧ ym_dos M g d c e t n f j q) ∨ ∃ x ∃ i ∃ j (k = yb_branch x i j ∧ ∃ z ((yb_at g x (yb_bv u1) u1 ∧ z = i ∨ yb_at g x (yb_bv u1) mz ∧ z = j) ∧ q = ym_state g d (union_class c (ym_deps d x)) e t n z)) ∨ ∃ a ∃ j (yb_argsOk g a ∧ (∃ b (k = yb_jump b a ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P ∧ q = ym_state (yb_args g a) (ym_deps_args d a) c e t n j) ∨ ∃ x ∃ w (k = yb_jumpInd x a ∧ (yb_at g x (yb_code (yb_types (yb_args g a))) w ∧ yb_blockAt P L (yb_types (yb_args g a)) w j) ∧ q = ym_state (yb_args g a) (ym_deps_args d a) (union_class c (ym_deps d x)) e t n j)))) → ym_inv q)" (by taut at l3 lx o3 b3 j3))
				(k2 #"ym_inv p → (∃ g ∃ d ∃ c ∃ e ∃ t ∃ n ∃ k (p = ym_state g d c e t n k ∧ (∃ x ∃ f ∃ j (k = yb_let x f j ∧ ym_lets P L M g d c e t n x f j q) ∨ ym_exit_step g d c e t n k q ∨ ∃ f ∃ j (k = yb_do f j ∧ ym_dos M g d c e t n f j q) ∨ ∃ x ∃ i ∃ j (k = yb_branch x i j ∧ ∃ z ((yb_at g x (yb_bv u1) u1 ∧ z = i ∨ yb_at g x (yb_bv u1) mz ∧ z = j) ∧ q = ym_state g d (union_class c (ym_deps d x)) e t n z)) ∨ ∃ a ∃ j (yb_argsOk g a ∧ (∃ b (k = yb_jump b a ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P ∧ q = ym_state (yb_args g a) (ym_deps_args d a) c e t n j) ∨ ∃ x ∃ w (k = yb_jumpInd x a ∧ (yb_at g x (yb_code (yb_types (yb_args g a))) w ∧ yb_blockAt P L (yb_types (yb_args g a)) w j) ∧ q = ym_state (yb_args g a) (ym_deps_args d a) (union_class c (ym_deps d x)) e t n j))))) → ym_inv q)"
					(!! opsElim g (!! opsElim d (!! opsElim c (!! opsElim e (!! opsElim t (!! opsElim n (!! opsElim k k1))))))))
				(pi #"pair s u = pair p q → s = p ∧ u = q" pair_inj_set)
				(c1 #"s = p → (ym_inv s ↔ ym_inv p)" (by congr))
				(c2 #"u = q → (ym_inv u ↔ ym_inv q)" (by congr))
				(k3 #"ym_inv s → (pair s u = pair p q ∧ ∃ g ∃ d ∃ c ∃ e ∃ t ∃ n ∃ k (p = ym_state g d c e t n k ∧ (∃ x ∃ f ∃ j (k = yb_let x f j ∧ ym_lets P L M g d c e t n x f j q) ∨ ym_exit_step g d c e t n k q ∨ ∃ f ∃ j (k = yb_do f j ∧ ym_dos M g d c e t n f j q) ∨ ∃ x ∃ i ∃ j (k = yb_branch x i j ∧ ∃ z ((yb_at g x (yb_bv u1) u1 ∧ z = i ∨ yb_at g x (yb_bv u1) mz ∧ z = j) ∧ q = ym_state g d (union_class c (ym_deps d x)) e t n z)) ∨ ∃ a ∃ j (yb_argsOk g a ∧ (∃ b (k = yb_jump b a ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P ∧ q = ym_state (yb_args g a) (ym_deps_args d a) c e t n j) ∨ ∃ x ∃ w (k = yb_jumpInd x a ∧ (yb_at g x (yb_code (yb_types (yb_args g a))) w ∧ yb_blockAt P L (yb_types (yb_args g a)) w j) ∧ q = ym_state (yb_args g a) (ym_deps_args d a) (union_class c (ym_deps d x)) e t n j))))) → ym_inv u)" (by taut k2 pi c1 c2))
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
