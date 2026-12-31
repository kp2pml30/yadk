(define-library (model yair raw compose)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(prefix (only (model yair raw bodies) F) model/yair/raw/bodies:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/compose"))
		(import-unit F model/yair/raw/bodies:F)
		(def F yk_all ((dummy x set)) class
			#"{x | x = x}")
		(def F yk_here ((X G K M H class) (dummy g k m h d c e t n s set)) wff
			#"∃ g ∃ k ∃ m ∃ h ∃ d ∃ c ∃ e ∃ t ∃ n ∃ s (((g = G ∧ k = K) ∧ (m = M ∧ h = H)) ∧ ((s = ym_state g d c e t n k ∧ X = pair s (pair m h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ ¬ e = u1)))")
		(def F yk_from ((P L J E class) (x set)) wff
			#"yi_from P L yk_all yk_all x → yi_from P L J E x")
		(def F yk_body ((P L J E G K M H class) (dummy x set)) wff
			#"∀ x (yk_here x G K M H → yk_from P L J E x)")
		(def F yk_state ((P L J E X class) (dummy b a m h k set)) wff
			#"∀ b ∀ a ∀ m ∀ h ∀ k (X = pair b (pair a (pair m h)) ∧ pr b (pr (yb_types a) k) ∈ P → yk_body P L J E a k m h)")
		(def F yk_part ((P L W J E class) (dummy x set)) wff
			#"∀ x (x ∈ W → yk_state P L J E x)")
		(def F yk_but ((Y class) (dummy z set)) class
			#"{z | ¬ z = Y}")
		(def F yk_next ((P L class) (dummy x y set)) class
			#"relation x y (¬ yk_state P L (yk_but y) yk_all x)")
		(def F yk_before ((P L Q class) (dummy x y set)) class
			#"relation x y (related (yk_next P L) x y ∧ ¬ x ∈ Q)")
		(def F yk_until ((P L I E Q class) (dummy x y set)) class
			#"{x | ∀ y (reaches (yk_before P L Q) x y → y ∈ Q ∨ (y ∈ I ∧ yk_state P L yk_all E y))}")
		(def F yk_calls ((P L I E B C class) (dummy x y set)) wff
			#"∀ x (x ∈ B → x ∈ yk_until P L I E {y | pair x y ∈ C})")
		(define F (congr-lemmas F '((yk_here 5 #t)(yk_body 8 #t) (yk_state 5 #t) (yk_part 5 #t) (yk_but 1 #f) (yk_next 2 #f) (yk_before 3 #f) (yk_until 5 #f) (yk_calls 6 #t))))
		# --Classes
		(theorem F yk_in_all ((a set)) #"a ∈ yk_all"
			(proof
				(m #"a ∈ yk_all ↔ a = a" (by member))
				(e #"a = a" mEqId)
				(by taut m e)))
		(theorem F yk_sub ((A B class) (G wff) (bound x set) (h #"G → x ∈ A → x ∈ B")) #"G → A ⊆ B"
			(proof
				(a #"G → ∀ x (x ∈ A → x ∈ B)" (!! iald x h))
				a))
		(theorem F yk_sub_all ((A class)) #"A ⊆ yk_all"
			(proof
				(i #"x ∈ yk_all" yk_in_all)
				(a #"T. → x ∈ A → x ∈ yk_all" (by taut i))
				(b #"T. → A ⊆ yk_all" (!! yk_sub x a))
				(ax_mp tru b)))
		(theorem F yk_but_sub ((J class) (y set)) #"¬ y ∈ J → J ⊆ yk_but y"
			(proof
				(m #"x ∈ yk_but y ↔ ¬ x = y" (by member))
				(c #"x = y → (x ∈ J ↔ y ∈ J)" (by congr))
				(a #"¬ y ∈ J → x ∈ J → x ∈ yk_but y" (by taut m c))
				(!! yk_sub x a)))
		(theorem F yk_in_both ((A B Q class)) #"is_set Q → Q ∈ A ∧ Q ∈ B → Q ∈ inter_class A B"
			(proof
				(m #"q ∈ inter_class A B ↔ q ∈ A ∧ q ∈ B" in_inter)
				(c1 #"q = Q → (q ∈ inter_class A B ↔ Q ∈ inter_class A B)" (by congr))
				(c2 #"q = Q → (q ∈ A ↔ Q ∈ A)" (by congr))
				(c3 #"q = Q → (q ∈ B ↔ Q ∈ B)" (by congr))
				(a #"q = Q → Q ∈ A ∧ Q ∈ B → Q ∈ inter_class A B" (by taut m c1 c2 c3))
				(!! yi_val0 q a)))
		# --States before a body
		(theorem F yk_here_use ((Q wff) (K M H class) (x set) (G class) (bound g k m h d c e t n s set)
				(q #"((g = G ∧ k = K) ∧ (m = M ∧ h = H)) ∧ ((s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ ¬ e = u1)) → Q"))
			#"yk_here x G K M H → Q"
			(proof
				(a #"(∃ g ∃ k ∃ m ∃ h ∃ d ∃ c ∃ e ∃ t ∃ n ∃ s (((g = G ∧ k = K) ∧ (m = M ∧ h = H)) ∧ ((s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ ¬ e = u1)))) → Q"
					(!! eex g (!! eex k (!! eex m (!! eex h (!! eex d (!! eex c (!! eex e (!! eex t (!! eex n (!! eex s q)))))))))))
				(b #"yk_here x G K M H → ∃ g ∃ k ∃ m ∃ h ∃ d ∃ c ∃ e ∃ t ∃ n ∃ s (((g = G ∧ k = K) ∧ (m = M ∧ h = H)) ∧ ((s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ ¬ e = u1)))" Lid)
				(by taut a b)))
		(theorem F yk_here_of ((G K M H class) (x g k m h d c e t n s set))
			#"((g = G ∧ k = K) ∧ (m = M ∧ h = H)) ∧ ((s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ ¬ e = u1)) → yk_here x G K M H"
			(proof
				(a #"((g = G ∧ k = K) ∧ (m = M ∧ h = H)) ∧ ((s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ ¬ e = u1)) → ((g = G ∧ k = K) ∧ (m = M ∧ h = H)) ∧ ((s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ ¬ e = u1))" Lid)
				(b #"((g = G ∧ k = K) ∧ (m = M ∧ h = H)) ∧ ((s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ ¬ e = u1)) → ∃ g1 ∃ k1 ∃ m1 ∃ h1 ∃ d1 ∃ c1 ∃ e1 ∃ t1 ∃ n1 ∃ s1 (((g1 = G ∧ k1 = K) ∧ (m1 = M ∧ h1 = H)) ∧ ((s1 = ym_state g1 d1 c1 e1 t1 n1 k1 ∧ x = pair s1 (pair m1 h1)) ∧ (((ym_inv s1 ∧ yi_env g1) ∧ yi_memory m1) ∧ ¬ e1 = u1)))" (by exi a g k m h d c e t n s))
				b))
		(theorem F yk_body_at ((P L J E G K M H class) (x set)) #"yk_body P L J E G K M H → yk_here x G K M H → yi_from P L yk_all yk_all x → yi_from P L J E x"
			(proof
				(a #"yk_body P L J E G K M H → yk_here x G K M H → yk_from P L J E x" (by inst (yk_body P L J E G K M H) x))
				a))
		(theorem F yk_body_of ((P L J E G K M H class) (D wff) (bound x set) (h #"D → yk_here x G K M H → yi_from P L yk_all yk_all x → yi_from P L J E x")) #"D → yk_body P L J E G K M H"
			(proof
				(a #"D → yk_here x G K M H → yk_from P L J E x" h)
				(b #"D → ∀ x (yk_here x G K M H → yk_from P L J E x)" (!! iald x a))
				b))
		(theorem F yk_sound_at ((P L I F G K M H class) (x set)) #"yi_body P L I F G K M H → yk_here x G K M H → yi_from P L I F x"
			(proof
				(a #"yi_body P L I F G K M H → ((g = G ∧ k = K) ∧ (m = M ∧ h = H)) ∧ ((s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ ¬ e = u1)) → yi_from P L I F x" yi_body_at)
				(b #"((g = G ∧ k = K) ∧ (m = M ∧ h = H)) ∧ ((s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ ¬ e = u1)) → yi_body P L I F G K M H → yi_from P L I F x" (by taut a))
				(z #"yk_here x G K M H → yi_body P L I F G K M H → yi_from P L I F x" (!! yk_here_use g k m h d c e t n s b))
				(by taut z)))
		(theorem F yk_sound_of ((P L I F G K M H class) (D wff) (bound x set) (a #"D → yk_here x G K M H → yi_from P L I F x")) #"D → yi_body P L I F G K M H"
			(proof
				(o #"((g = G ∧ k = K) ∧ (m = M ∧ h = H)) ∧ ((s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ ¬ e = u1)) → yk_here x G K M H" yk_here_of)
				(b #"D → ((g = G ∧ k = K) ∧ (m = M ∧ h = H)) ∧ ((s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ ¬ e = u1)) → yi_from P L I F x" (by taut o a))
				(l #"D → ∀ g ∀ k ∀ m ∀ h ∀ d ∀ c ∀ e ∀ t ∀ n ∀ s ∀ x (((g = G ∧ k = K) ∧ (m = M ∧ h = H)) ∧ ((s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ ¬ e = u1)) → yi_from P L I F x)" (!! iald g (!! iald k (!! iald m (!! iald h (!! iald d (!! iald c (!! iald e (!! iald t (!! iald n (!! iald s (!! iald x b))))))))))))
				l))
		# --`yi_fine` with other ends
		(theorem F yk_goes_at ((P L I class) (x s g d c e t n k m h b a s1 g1 d1 c1 e1 t1 n1 k1 m1 h1 set) (bound b1 a1 set))
			#"((x = pair s1 (pair m1 h1) ∧ s1 = ym_state g1 d1 c1 e1 t1 n1 k1) ∧ ∀ b1 ∀ a1 (yi_goes P L g1 k1 b1 a1 → pair b1 (pair a1 (pair m1 h1)) ∈ I)) ∧ (x = pair s (pair m h) ∧ s = ym_state g d c e t n k) → yi_goes P L g k b a → pair b (pair a (pair m h)) ∈ I"
			(proof
				(i1 #"x = pair s1 (pair m1 h1) ∧ x = pair s (pair m h) → s1 = s ∧ (m1 = m ∧ h1 = h)" (by cases))
				(i2 #"s1 = ym_state g1 d1 c1 e1 t1 n1 k1 ∧ s1 = s → s = ym_state g1 d1 c1 e1 t1 n1 k1" (mEqTrd (opsSym anr) anl))
				(i3 #"s = ym_state g1 d1 c1 e1 t1 n1 k1 ∧ s = ym_state g d c e t n k → g1 = g ∧ k1 = k" (by cases))
				(l0 #"∀ b1 ∀ a1 (yi_goes P L g1 k1 b1 a1 → pair b1 (pair a1 (pair m1 h1)) ∈ I) → ∀ b1 ∀ a1 (yi_goes P L g1 k1 b1 a1 → pair b1 (pair a1 (pair m1 h1)) ∈ I)" Lid)
				(l1 #"∀ b1 ∀ a1 (yi_goes P L g1 k1 b1 a1 → pair b1 (pair a1 (pair m1 h1)) ∈ I) → yi_goes P L g1 k1 b a → pair b (pair a (pair m1 h1)) ∈ I" (by inst l0 b a))
				(z1 #"g1 = g ∧ k1 = k → (yi_goes P L g1 k1 b a ↔ yi_goes P L g k b a)" (by congr))
				(z2 #"m1 = m ∧ h1 = h → (pair b (pair a (pair m1 h1)) ∈ I ↔ pair b (pair a (pair m h)) ∈ I)" (by congr))
				(by taut i1 i2 i3 l1 z1 z2)))
		(theorem F yk_fine_goes ((P L I F class) (x s g d c e t n k m h b a set)) #"(x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ yi_goes P L g k b a → yi_fine P L I F x → pair b (pair a (pair m h)) ∈ I"
			(proof
				(g0 #"((x = pair s1 (pair m1 h1) ∧ s1 = ym_state g1 d1 c1 e1 t1 n1 k1) ∧ ∀ b1 ∀ a1 (yi_goes P L g1 k1 b1 a1 → pair b1 (pair a1 (pair m1 h1)) ∈ I)) ∧ (x = pair s (pair m h) ∧ s = ym_state g d c e t n k) → yi_goes P L g k b a → pair b (pair a (pair m h)) ∈ I" (!! yk_goes_at b1 a1))
				(q #"((x = pair s1 (pair m1 h1) ∧ s1 = ym_state g1 d1 c1 e1 t1 n1 k1) ∧ ((ym_inv s1 ∧ yi_env g1) ∧ yi_memory m1)) ∧ ((¬ ym_stuck P L m1 s1 ∧ ¬ ym_wrong s1) ∧ ∀ b1 ∀ a1 (yi_goes P L g1 k1 b1 a1 → pair b1 (pair a1 (pair m1 h1)) ∈ I) ∧ (k1 = mz → ∃ z ∃ y (h1 = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m1 y) ∈ F))) → (x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ yi_goes P L g k b a → pair b (pair a (pair m h)) ∈ I" (by taut g0))
				(r #"yi_fine P L I F x → (x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ yi_goes P L g k b a → pair b (pair a (pair m h)) ∈ I" (!! yi_fine_use s1 g1 d1 c1 e1 t1 n1 k1 m1 h1 b1 a1 z y q))
				(by taut r)))
		(theorem F yk_fine_ends ((P L I F class) (x s g d c e t n k m h set) (bound z y set)) #"(x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ k = mz → yi_fine P L I F x → ∃ z ∃ y (h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F)"
			(proof
				(a #"yi_fine P L I F x → x = pair s (pair m h) → (¬ ym_stuck P L m s ∧ ¬ ym_wrong s) ∧ ((∃ g1 ∃ d1 ∃ c1 ∃ e1 ∃ t1 ∃ n1 s = ym_state g1 d1 c1 e1 t1 n1 mz) → ∃ z ∃ y (h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F))" (!! yi_fine_says z y g1 d1 c1 e1 t1 n1))
				(b0 #"s = ym_state g d c e t n k ∧ k = mz → s = ym_state g d c e t n mz" yi_state_body)
				(b #"s = ym_state g d c e t n k ∧ k = mz → ∃ g1 ∃ d1 ∃ c1 ∃ e1 ∃ t1 ∃ n1 s = ym_state g1 d1 c1 e1 t1 n1 mz" (by exi b0 g d c e t n))
				(by taut a b)))
		(theorem F yk_fine_by ((P L I F J E class) (D wff) (x set) (bound s g d c e t n k m h b a z y b1 a1 z1 y1 set)
				(hj #"(x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ yi_goes P L g k b1 a1 → D → pair b1 (pair a1 (pair m h)) ∈ J")
				(he #"(x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ k = mz → D → ∃ z1 ∃ y1 (h = pr (linux_amd64_exitEvent z1) y1 ∧ pair z1 (pair m y1) ∈ E)"))
			#"yi_fine P L I F x → D → yi_fine P L J E x"
			(proof
				(j1 #"(x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ D → yi_goes P L g k b1 a1 → pair b1 (pair a1 (pair m h)) ∈ J" (by taut hj))
				(j2 #"(x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ D → ∀ b1 ∀ a1 (yi_goes P L g k b1 a1 → pair b1 (pair a1 (pair m h)) ∈ J)" (!! iald b1 (!! iald a1 j1)))
				(o0 #"(((x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ ((ym_inv s ∧ yi_env g) ∧ yi_memory m)) ∧ ((¬ ym_stuck P L m s ∧ ¬ ym_wrong s) ∧ ∀ b ∀ a (yi_goes P L g k b a → pair b (pair a (pair m h)) ∈ I) ∧ (k = mz → ∃ z ∃ y (h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F)))) ∧ D → (((x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ ((ym_inv s ∧ yi_env g) ∧ yi_memory m)) ∧ ((¬ ym_stuck P L m s ∧ ¬ ym_wrong s) ∧ ∀ b1 ∀ a1 (yi_goes P L g k b1 a1 → pair b1 (pair a1 (pair m h)) ∈ J) ∧ (k = mz → ∃ z1 ∃ y1 (h = pr (linux_amd64_exitEvent z1) y1 ∧ pair z1 (pair m y1) ∈ E))))" (by taut j2 he))
				(o1 #"(((x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ ((ym_inv s ∧ yi_env g) ∧ yi_memory m)) ∧ ((¬ ym_stuck P L m s ∧ ¬ ym_wrong s) ∧ ∀ b ∀ a (yi_goes P L g k b a → pair b (pair a (pair m h)) ∈ I) ∧ (k = mz → ∃ z ∃ y (h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F)))) ∧ D → yi_fine P L J E x" (!! yi_fine_of b1 a1 z1 y1 o0))
				(!! yi_fine_use s g d c e t n k m h b a z y (exp o1))))
		(theorem F yk_fine_both ((P L I F J E class) (x set)) #"yi_fine P L I F x → yi_fine P L J E x → yi_fine P L (inter_class I J) (inter_class F E) x"
			(proof
				(a1 #"(x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ yi_goes P L g k b a → yi_fine P L I F x → pair b (pair a (pair m h)) ∈ I" yk_fine_goes)
				(a2 #"(x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ yi_goes P L g k b a → yi_fine P L J E x → pair b (pair a (pair m h)) ∈ J" yk_fine_goes)
				(is #"is_set (pair b (pair a (pair m h)))" ym_pair_set)
				(m0 #"is_set (pair b (pair a (pair m h))) → pair b (pair a (pair m h)) ∈ I ∧ pair b (pair a (pair m h)) ∈ J → pair b (pair a (pair m h)) ∈ inter_class I J" yk_in_both)
				(hj #"(x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ yi_goes P L g k b a → yi_fine P L I F x ∧ yi_fine P L J E x → pair b (pair a (pair m h)) ∈ inter_class I J" (by taut a1 a2 is m0))
				(b1 #"(x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ k = mz → yi_fine P L I F x → ∃ z ∃ y (h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F)" (!! yk_fine_ends z y))
				(b2 #"(x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ k = mz → yi_fine P L J E x → ∃ z1 ∃ y1 (h = pr (linux_amd64_exitEvent z1) y1 ∧ pair z1 (pair m y1) ∈ E)" (!! yk_fine_ends z1 y1))
				(i #"h = pr (linux_amd64_exitEvent z) y ∧ h = pr (linux_amd64_exitEvent z1) y1 → z1 = z ∧ y1 = y" (by cases))
				(c1 #"z1 = z ∧ y1 = y → (pair z1 (pair m y1) ∈ E ↔ pair z (pair m y) ∈ E)" (by congr))
				(is2 #"is_set (pair z (pair m y))" ym_pair_set)
				(m1 #"is_set (pair z (pair m y)) → pair z (pair m y) ∈ F ∧ pair z (pair m y) ∈ E → pair z (pair m y) ∈ inter_class F E" yk_in_both)
				(k0 #"(h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F) ∧ (h = pr (linux_amd64_exitEvent z1) y1 ∧ pair z1 (pair m y1) ∈ E) → h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ inter_class F E" (by taut i c1 is2 m1))
				(k1 #"(h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F) ∧ (h = pr (linux_amd64_exitEvent z1) y1 ∧ pair z1 (pair m y1) ∈ E) → ∃ z2 ∃ y2 (h = pr (linux_amd64_exitEvent z2) y2 ∧ pair z2 (pair m y2) ∈ inter_class F E)" (by exi k0 z y))
				(k2 #"h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F → (∃ z1 ∃ y1 (h = pr (linux_amd64_exitEvent z1) y1 ∧ pair z1 (pair m y1) ∈ E)) → ∃ z2 ∃ y2 (h = pr (linux_amd64_exitEvent z2) y2 ∧ pair z2 (pair m y2) ∈ inter_class F E)" (!! opsElim z1 (!! opsElim y1 (exp k1))))
				(k3 #"(∃ z ∃ y (h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F)) → (∃ z1 ∃ y1 (h = pr (linux_amd64_exitEvent z1) y1 ∧ pair z1 (pair m y1) ∈ E)) → ∃ z2 ∃ y2 (h = pr (linux_amd64_exitEvent z2) y2 ∧ pair z2 (pair m y2) ∈ inter_class F E)" (!! eex z (!! eex y k2)))
				(he #"(x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ k = mz → yi_fine P L I F x ∧ yi_fine P L J E x → ∃ z2 ∃ y2 (h = pr (linux_amd64_exitEvent z2) y2 ∧ pair z2 (pair m y2) ∈ inter_class F E)" (by taut b1 b2 k3))
				(r #"yi_fine P L I F x → yi_fine P L I F x ∧ yi_fine P L J E x → yi_fine P L (inter_class I J) (inter_class F E) x" (!! yk_fine_by s g d c e t n k m h b3 a3 z y b a z2 y2 hj he))
				(by taut r)))
		(theorem F yk_from_both ((P L I F J E class) (x set)) #"yi_from P L I F x → yi_from P L J E x → yi_from P L (inter_class I J) (inter_class F E) x"
			(proof
				(a #"yi_from P L I F x → reaches (yi_inner P L) x y → yi_fine P L I F y" yi_from_at)
				(b #"yi_from P L J E x → reaches (yi_inner P L) x y → yi_fine P L J E y" yi_from_at)
				(f #"yi_fine P L I F y → yi_fine P L J E y → yi_fine P L (inter_class I J) (inter_class F E) y" yk_fine_both)
				(k #"yi_from P L I F x ∧ yi_from P L J E x → reaches (yi_inner P L) x y → yi_fine P L (inter_class I J) (inter_class F E) y" (by taut a b f))
				(k2 #"yi_from P L I F x ∧ yi_from P L J E x → ∀ y (reaches (yi_inner P L) x y → yi_fine P L (inter_class I J) (inter_class F E) y)" (!! iald y k))
				(exp k2)))
		# --The weaker judgement
		(theorem F yk_all_more ((I F class)) #"I ⊆ yk_all ∧ F ⊆ yk_all" (proof (a #"I ⊆ yk_all" yk_sub_all) (b #"F ⊆ yk_all" yk_sub_all) (by taut a b)))
		(theorem F yk_from_all ((P L I F class) (x set)) #"yi_from P L I F x → yi_from P L yk_all yk_all x"
			(proof
				(a #"I ⊆ yk_all ∧ F ⊆ yk_all → yi_from P L I F x → yi_from P L yk_all yk_all x" yi_from_more)
				(ax_mp yk_all_more a)))
		(theorem F pub yk_of_safe ((P L J E G K M H class)) #"yi_body P L J E G K M H → yk_body P L J E G K M H"
			(proof
				(a #"yi_body P L J E G K M H → yk_here x G K M H → yi_from P L J E x" yk_sound_at)
				(b #"yi_body P L J E G K M H → yk_here x G K M H → yi_from P L yk_all yk_all x → yi_from P L J E x" (by taut a))
				(!! yk_body_of x b)))
		(theorem F pub yk_more ((P L I J F E G K M H class)) #"I ⊆ J ∧ F ⊆ E → yk_body P L I F G K M H → yk_body P L J E G K M H"
			(proof
				(a #"yk_body P L I F G K M H → yk_here x G K M H → yi_from P L yk_all yk_all x → yi_from P L I F x" yk_body_at)
				(m #"I ⊆ J ∧ F ⊆ E → yi_from P L I F x → yi_from P L J E x" yi_from_more)
				(b #"(I ⊆ J ∧ F ⊆ E) ∧ yk_body P L I F G K M H → yk_here x G K M H → yi_from P L yk_all yk_all x → yi_from P L J E x" (by taut a m))
				(exp (!! yk_body_of x b))))
		(theorem F pub yk_both ((P L I J F E G K M H class)) #"yk_body P L I F G K M H ∧ yk_body P L J E G K M H → yk_body P L (inter_class I J) (inter_class F E) G K M H"
			(proof
				(a #"yk_body P L I F G K M H → yk_here x G K M H → yi_from P L yk_all yk_all x → yi_from P L I F x" yk_body_at)
				(b #"yk_body P L J E G K M H → yk_here x G K M H → yi_from P L yk_all yk_all x → yi_from P L J E x" yk_body_at)
				(i #"yi_from P L I F x → yi_from P L J E x → yi_from P L (inter_class I J) (inter_class F E) x" yk_from_both)
				(c #"yk_body P L I F G K M H ∧ yk_body P L J E G K M H → yk_here x G K M H → yi_from P L yk_all yk_all x → yi_from P L (inter_class I J) (inter_class F E) x" (by taut a b i))
				(!! yk_body_of x c)))
		(theorem F pub yk_join_body ((P L I J F E G K M H class)) #"yi_body P L I F G K M H ∧ yk_body P L J E G K M H → yi_body P L (inter_class I J) (inter_class F E) G K M H"
			(proof
				(a #"yi_body P L I F G K M H → yk_here x G K M H → yi_from P L I F x" yk_sound_at)
				(b #"yk_body P L J E G K M H → yk_here x G K M H → yi_from P L yk_all yk_all x → yi_from P L J E x" yk_body_at)
				(d #"yi_from P L I F x → yi_from P L yk_all yk_all x" yk_from_all)
				(i #"yi_from P L I F x → yi_from P L J E x → yi_from P L (inter_class I J) (inter_class F E) x" yk_from_both)
				(c #"yi_body P L I F G K M H ∧ yk_body P L J E G K M H → yk_here x G K M H → yi_from P L (inter_class I J) (inter_class F E) x" (by taut a b d i))
				(!! yk_sound_of x c)))
		# --Blocks
		(theorem F yk_state_at ((P L J E class) (x b a m h k set)) #"yk_state P L J E x → x = pair b (pair a (pair m h)) ∧ pr b (pr (yb_types a) k) ∈ P → yk_body P L J E a k m h"
			(proof (by inst (yk_state P L J E x) b a m h k)))
		(theorem F yk_state_of ((P L J E class) (x set) (D wff) (bound b a m h k set) (q #"D → x = pair b (pair a (pair m h)) ∧ pr b (pr (yb_types a) k) ∈ P → yk_body P L J E a k m h")) #"D → yk_state P L J E x"
			(proof
				(l #"D → ∀ b ∀ a ∀ m ∀ h ∀ k (x = pair b (pair a (pair m h)) ∧ pr b (pr (yb_types a) k) ∈ P → yk_body P L J E a k m h)" (!! iald b (!! iald a (!! iald m (!! iald h (!! iald k q))))))
				l))
		(theorem F yk_state_more ((P L I J F E class) (x set)) #"I ⊆ J ∧ F ⊆ E → yk_state P L I F x → yk_state P L J E x"
			(proof
				(w1 #"yk_state P L I F x → x = pair b (pair a (pair m h)) ∧ pr b (pr (yb_types a) k) ∈ P → yk_body P L I F a k m h" yk_state_at)
				(w2 #"I ⊆ J ∧ F ⊆ E → yk_body P L I F a k m h → yk_body P L J E a k m h" yk_more)
				(w3 #"(I ⊆ J ∧ F ⊆ E) ∧ yk_state P L I F x → x = pair b (pair a (pair m h)) ∧ pr b (pr (yb_types a) k) ∈ P → yk_body P L J E a k m h" (by taut w1 w2))
				(exp (!! yk_state_of b a m h k w3))))
		(theorem F yk_state_both ((P L I J F E class) (x set)) #"yk_state P L I F x ∧ yk_state P L J E x → yk_state P L (inter_class I J) (inter_class F E) x"
			(proof
				(w1 #"yk_state P L I F x → x = pair b (pair a (pair m h)) ∧ pr b (pr (yb_types a) k) ∈ P → yk_body P L I F a k m h" yk_state_at)
				(w2 #"yk_state P L J E x → x = pair b (pair a (pair m h)) ∧ pr b (pr (yb_types a) k) ∈ P → yk_body P L J E a k m h" yk_state_at)
				(w3 #"yk_body P L I F a k m h ∧ yk_body P L J E a k m h → yk_body P L (inter_class I J) (inter_class F E) a k m h" yk_both)
				(w4 #"yk_state P L I F x ∧ yk_state P L J E x → x = pair b (pair a (pair m h)) ∧ pr b (pr (yb_types a) k) ∈ P → yk_body P L (inter_class I J) (inter_class F E) a k m h" (by taut w1 w2 w3))
				(!! yk_state_of b a m h k w4)))
		(theorem F yk_part_at ((P L W J E class) (x set)) #"yk_part P L W J E → x ∈ W → yk_state P L J E x"
			(proof (by inst (yk_part P L W J E) x)))
		(theorem F yk_part_of ((P L W J E class) (D wff) (bound x set) (h #"D → x ∈ W → yk_state P L J E x")) #"D → yk_part P L W J E"
			(proof (a #"D → ∀ x (x ∈ W → yk_state P L J E x)" (!! iald x h)) a))
		(theorem F pub yk_part_use ((P L W J E class) (b a m h k set)) #"yk_part P L W J E → pr b (pr (yb_types a) k) ∈ P ∧ pair b (pair a (pair m h)) ∈ W → yk_body P L J E a k m h"
			(proof
				(a1 #"yk_part P L W J E → x ∈ W → yk_state P L J E x" yk_part_at)
				(b1 #"yk_state P L J E x → x = pair b (pair a (pair m h)) ∧ pr b (pr (yb_types a) k) ∈ P → yk_body P L J E a k m h" yk_state_at)
				(c1 #"x = pair b (pair a (pair m h)) → (x ∈ W ↔ pair b (pair a (pair m h)) ∈ W)" (by congr))
				(d #"x = pair b (pair a (pair m h)) → yk_part P L W J E → pr b (pr (yb_types a) k) ∈ P ∧ pair b (pair a (pair m h)) ∈ W → yk_body P L J E a k m h" (by taut a1 b1 c1))
				(ax_mp ym_pair_set (!! eex x d))))
		(theorem F pub yk_part_by ((P L W J E class) (D wff) (bound b a m h k set) (q #"D → pr b (pr (yb_types a) k) ∈ P ∧ pair b (pair a (pair m h)) ∈ W → yk_body P L J E a k m h")) #"D → yk_part P L W J E"
			(proof
				(c1 #"x = pair b (pair a (pair m h)) → (x ∈ W ↔ pair b (pair a (pair m h)) ∈ W)" (by congr))
				(d #"D ∧ x ∈ W → x = pair b (pair a (pair m h)) ∧ pr b (pr (yb_types a) k) ∈ P → yk_body P L J E a k m h" (by taut q c1))
				(!! yk_part_of x (exp (!! yk_state_of b a m h k d)))))
		(theorem F pub yk_part_more ((P L W V I J F E class)) #"W ⊆ V ∧ (I ⊆ J ∧ F ⊆ E) → yk_part P L V I F → yk_part P L W J E"
			(proof
				(a #"yk_part P L V I F → x ∈ V → yk_state P L I F x" yk_part_at)
				(s #"W ⊆ V → x ∈ W → x ∈ V" sub_mem)
				(m #"I ⊆ J ∧ F ⊆ E → yk_state P L I F x → yk_state P L J E x" yk_state_more)
				(b #"(W ⊆ V ∧ (I ⊆ J ∧ F ⊆ E)) ∧ yk_part P L V I F → x ∈ W → yk_state P L J E x" (by taut a s m))
				(exp (!! yk_part_of x b))))
		(theorem F pub yk_part_union ((P L W V J E class)) #"yk_part P L W J E ∧ yk_part P L V J E → yk_part P L (union_class W V) J E"
			(proof
				(a #"yk_part P L W J E → x ∈ W → yk_state P L J E x" yk_part_at)
				(b #"yk_part P L V J E → x ∈ V → yk_state P L J E x" yk_part_at)
				(u #"x ∈ union_class W V ↔ x ∈ W ∨ x ∈ V" in_union)
				(c #"yk_part P L W J E ∧ yk_part P L V J E → x ∈ union_class W V → yk_state P L J E x" (by taut a b u))
				(!! yk_part_of x c)))
		(theorem F pub yk_part_both ((P L W I J F E class)) #"yk_part P L W I F ∧ yk_part P L W J E → yk_part P L W (inter_class I J) (inter_class F E)"
			(proof
				(a #"yk_part P L W I F → x ∈ W → yk_state P L I F x" yk_part_at)
				(b #"yk_part P L W J E → x ∈ W → yk_state P L J E x" yk_part_at)
				(m #"yk_state P L I F x ∧ yk_state P L J E x → yk_state P L (inter_class I J) (inter_class F E) x" yk_state_both)
				(c #"yk_part P L W I F ∧ yk_part P L W J E → x ∈ W → yk_state P L (inter_class I J) (inter_class F E) x" (by taut a b m))
				(!! yk_part_of x c)))
		(theorem F pub yk_part_safe ((P L I F class)) #"yi_program P L I F → yk_part P L I I F"
			(proof
				(v #"yi_program P L I F → pr b (pr (yb_types a) k) ∈ P ∧ pair b (pair a (pair m h)) ∈ I → yi_body P L I F a k m h" yi_program_at)
				(w #"yi_body P L I F a k m h → yk_body P L I F a k m h" yk_of_safe)
				(c #"yi_program P L I F → pr b (pr (yb_types a) k) ∈ P ∧ pair b (pair a (pair m h)) ∈ I → yk_body P L I F a k m h" (by taut v w))
				(!! yk_part_by b a m h k c)))
		(theorem F yk_program_of ((P L I F class) (D wff) (bound b k a m h set) (q #"D → pr b (pr (yb_types a) k) ∈ P ∧ pair b (pair a (pair m h)) ∈ I → yi_body P L I F a k m h")) #"D → yi_program P L I F"
			(proof
				(l #"D → ∀ b ∀ k ∀ a ∀ m ∀ h (pr b (pr (yb_types a) k) ∈ P ∧ pair b (pair a (pair m h)) ∈ I → yi_body P L I F a k m h)" (!! iald b (!! iald k (!! iald a (!! iald m (!! iald h q))))))
				l))
		(theorem F yk_out_both ((A B Q class)) #"is_set Q → Q ∈ inter_class A B → Q ∈ A ∧ Q ∈ B"
			(proof
				(m #"q ∈ inter_class A B ↔ q ∈ A ∧ q ∈ B" in_inter)
				(c1 #"q = Q → (q ∈ inter_class A B ↔ Q ∈ inter_class A B)" (by congr))
				(c2 #"q = Q → (q ∈ A ↔ Q ∈ A)" (by congr))
				(c3 #"q = Q → (q ∈ B ↔ Q ∈ B)" (by congr))
				(a #"q = Q → Q ∈ inter_class A B → Q ∈ A ∧ Q ∈ B" (by taut m c1 c2 c3))
				(!! yi_val0 q a)))
		# --Parts that are safe
		(def F yk_safe ((P L W J E class) (dummy b k a m h set)) wff
			#"∀ b ∀ k ∀ a ∀ m ∀ h (pr b (pr (yb_types a) k) ∈ P ∧ pair b (pair a (pair m h)) ∈ W → yi_body P L J E a k m h)")
		(theorem F yk_safe_at ((P L W J E class) (b k a m h set)) #"yk_safe P L W J E → pr b (pr (yb_types a) k) ∈ P ∧ pair b (pair a (pair m h)) ∈ W → yi_body P L J E a k m h"
			(proof (by inst (yk_safe P L W J E) b k a m h)))
		(theorem F yk_safe_of ((P L W J E class) (D wff) (bound b k a m h set) (q #"D → pr b (pr (yb_types a) k) ∈ P ∧ pair b (pair a (pair m h)) ∈ W → yi_body P L J E a k m h")) #"D → yk_safe P L W J E"
			(proof
				(l #"D → ∀ b ∀ k ∀ a ∀ m ∀ h (pr b (pr (yb_types a) k) ∈ P ∧ pair b (pair a (pair m h)) ∈ W → yi_body P L J E a k m h)" (!! iald b (!! iald k (!! iald a (!! iald m (!! iald h q))))))
				l))
		(theorem F pub yk_safe_program ((P L I F class)) #"yi_program P L I F ↔ yk_safe P L I I F"
			(proof
				(a1 #"yi_program P L I F → pr b (pr (yb_types a) k) ∈ P ∧ pair b (pair a (pair m h)) ∈ I → yi_body P L I F a k m h" yi_program_at)
				(b1 #"yk_safe P L I I F → pr b (pr (yb_types a) k) ∈ P ∧ pair b (pair a (pair m h)) ∈ I → yi_body P L I F a k m h" yk_safe_at)
				(ibii (!! yk_safe_of b k a m h a1) (!! yk_program_of b k a m h b1))))
		(theorem F pub yk_safe_part ((P L W J E class)) #"yk_safe P L W J E → yk_part P L W J E"
			(proof
				(v #"yk_safe P L W J E → pr b (pr (yb_types a) k) ∈ P ∧ pair b (pair a (pair m h)) ∈ W → yi_body P L J E a k m h" yk_safe_at)
				(w #"yi_body P L J E a k m h → yk_body P L J E a k m h" yk_of_safe)
				(c #"yk_safe P L W J E → pr b (pr (yb_types a) k) ∈ P ∧ pair b (pair a (pair m h)) ∈ W → yk_body P L J E a k m h" (by taut v w))
				(!! yk_part_by b a m h k c)))
		(theorem F pub yk_safe_more ((P L W V I J F E class)) #"W ⊆ V ∧ (I ⊆ J ∧ F ⊆ E) → yk_safe P L V I F → yk_safe P L W J E"
			(proof
				(v #"yk_safe P L V I F → pr b (pr (yb_types a) k) ∈ P ∧ pair b (pair a (pair m h)) ∈ V → yi_body P L I F a k m h" yk_safe_at)
				(s #"W ⊆ V → pair b (pair a (pair m h)) ∈ W → pair b (pair a (pair m h)) ∈ V" sub_mem)
				(w #"I ⊆ J ∧ F ⊆ E → yi_body P L I F a k m h → yi_body P L J E a k m h" yi_more)
				(c #"(W ⊆ V ∧ (I ⊆ J ∧ F ⊆ E)) ∧ yk_safe P L V I F → pr b (pr (yb_types a) k) ∈ P ∧ pair b (pair a (pair m h)) ∈ W → yi_body P L J E a k m h" (by taut v s w))
				(exp (!! yk_safe_of b k a m h c))))
		(theorem F pub yk_safe_union ((P L W V J E class)) #"yk_safe P L W J E ∧ yk_safe P L V J E → yk_safe P L (union_class W V) J E"
			(proof
				(v #"yk_safe P L W J E → pr b (pr (yb_types a) k) ∈ P ∧ pair b (pair a (pair m h)) ∈ W → yi_body P L J E a k m h" yk_safe_at)
				(w #"yk_safe P L V J E → pr b (pr (yb_types a) k) ∈ P ∧ pair b (pair a (pair m h)) ∈ V → yi_body P L J E a k m h" yk_safe_at)
				(u #"q ∈ union_class W V ↔ q ∈ W ∨ q ∈ V" in_union)
				(c1 #"q = pair b (pair a (pair m h)) → (q ∈ union_class W V ↔ pair b (pair a (pair m h)) ∈ union_class W V)" (by congr))
				(c2 #"q = pair b (pair a (pair m h)) → (q ∈ W ↔ pair b (pair a (pair m h)) ∈ W)" (by congr))
				(c3 #"q = pair b (pair a (pair m h)) → (q ∈ V ↔ pair b (pair a (pair m h)) ∈ V)" (by congr))
				(d #"q = pair b (pair a (pair m h)) → pair b (pair a (pair m h)) ∈ union_class W V → pair b (pair a (pair m h)) ∈ W ∨ pair b (pair a (pair m h)) ∈ V" (by taut u c1 c2 c3))
				(g #"pair b (pair a (pair m h)) ∈ union_class W V → pair b (pair a (pair m h)) ∈ W ∨ pair b (pair a (pair m h)) ∈ V" (ax_mp ym_pair_set (!! eex q d)))
				(c #"yk_safe P L W J E ∧ yk_safe P L V J E → pr b (pr (yb_types a) k) ∈ P ∧ pair b (pair a (pair m h)) ∈ union_class W V → yi_body P L J E a k m h" (by taut v w g))
				(!! yk_safe_of b k a m h c)))
		(theorem F pub yk_safe_both ((P L W I J F E class)) #"yk_safe P L W I F ∧ yk_part P L W J E → yk_safe P L W (inter_class I J) (inter_class F E)"
			(proof
				(v #"yk_safe P L W I F → pr b (pr (yb_types a) k) ∈ P ∧ pair b (pair a (pair m h)) ∈ W → yi_body P L I F a k m h" yk_safe_at)
				(w #"yk_part P L W J E → pr b (pr (yb_types a) k) ∈ P ∧ pair b (pair a (pair m h)) ∈ W → yk_body P L J E a k m h" yk_part_use)
				(j #"yi_body P L I F a k m h ∧ yk_body P L J E a k m h → yi_body P L (inter_class I J) (inter_class F E) a k m h" yk_join_body)
				(c #"yk_safe P L W I F ∧ yk_part P L W J E → pr b (pr (yb_types a) k) ∈ P ∧ pair b (pair a (pair m h)) ∈ W → yi_body P L (inter_class I J) (inter_class F E) a k m h" (by taut v w j))
				(!! yk_safe_of b k a m h c)))
		(theorem F pub yk_join ((P L I J F E class)) #"yi_program P L I F → yk_part P L (inter_class I J) J E → yi_program P L (inter_class I J) (inter_class F E)"
			(proof
				(a1 #"yi_program P L I F → pr b (pr (yb_types a) k) ∈ P ∧ pair b (pair a (pair m h)) ∈ I → yi_body P L I F a k m h" yi_program_at)
				(b1 #"yk_part P L (inter_class I J) J E → pr b (pr (yb_types a) k) ∈ P ∧ pair b (pair a (pair m h)) ∈ inter_class I J → yk_body P L J E a k m h" yk_part_use)
				(is #"is_set (pair b (pair a (pair m h)))" ym_pair_set)
				(o #"is_set (pair b (pair a (pair m h))) → pair b (pair a (pair m h)) ∈ inter_class I J → pair b (pair a (pair m h)) ∈ I ∧ pair b (pair a (pair m h)) ∈ J" yk_out_both)
				(j #"yi_body P L I F a k m h ∧ yk_body P L J E a k m h → yi_body P L (inter_class I J) (inter_class F E) a k m h" yk_join_body)
				(c #"yi_program P L I F ∧ yk_part P L (inter_class I J) J E → pr b (pr (yb_types a) k) ∈ P ∧ pair b (pair a (pair m h)) ∈ inter_class I J → yi_body P L (inter_class I J) (inter_class F E) a k m h" (by taut a1 b1 is o j))
				(exp (!! yk_program_of b k a m h c))))
		# --Steps from block to block
		(theorem F yk_next_is ((P L class) (x y set)) #"related (yk_next P L) x y ↔ ¬ yk_state P L (yk_but y) yk_all x"
			(proof (by member)))
		(theorem F yk_state_next ((P L J E class) (x y set)) #"yk_state P L J E x → related (yk_next P L) x y → y ∈ J"
			(proof
				(d #"related (yk_next P L) x y ↔ ¬ yk_state P L (yk_but y) yk_all x" yk_next_is)
				(s #"¬ y ∈ J → J ⊆ yk_but y" yk_but_sub)
				(t #"E ⊆ yk_all" yk_sub_all)
				(m #"J ⊆ yk_but y ∧ E ⊆ yk_all → yk_state P L J E x → yk_state P L (yk_but y) yk_all x" yk_state_more)
				(by taut d s t m)))
		# If each state that the body at x comes to is in J, then its jumps are to J
		(theorem F yk_next_fine ((P L I J E class) (x v w b a m h k set) (bound y set))
			#"(∀ y (related (yk_next P L) x y → y ∈ J) ∧ ((x = pair b (pair a (pair m h)) ∧ pr b (pr (yb_types a) k) ∈ P) ∧ yk_here v a k m h)) ∧ (yi_from P L yk_all yk_all v ∧ reaches (yi_inner P L) v w) → yi_fine P L I E w → yi_fine P L J E w"
			(proof
				(al0 #"∀ y (related (yk_next P L) x y → y ∈ J) → ∀ y (related (yk_next P L) x y → y ∈ J)" Lid)
				(al #"∀ y (related (yk_next P L) x y → y ∈ J) → related (yk_next P L) x q → q ∈ J" (by inst al0 q))
				(d #"related (yk_next P L) x q ↔ ¬ yk_state P L (yk_but q) yk_all x" yk_next_is)
				(o1 #"yk_state P L (yk_but q) yk_all x → x = pair b (pair a (pair m h)) ∧ pr b (pr (yb_types a) k) ∈ P → yk_body P L (yk_but q) yk_all a k m h" yk_state_at)
				(o2 #"yk_body P L (yk_but q) yk_all a k m h → yk_here v a k m h → yi_from P L yk_all yk_all v → yi_from P L (yk_but q) yk_all v" yk_body_at)
				(o3 #"yi_from P L (yk_but q) yk_all v → reaches (yi_inner P L) v w → yi_fine P L (yk_but q) yk_all w" yi_from_at)
				(g #"(w = pair s2 (pair m2 h2) ∧ s2 = ym_state g2 d2 c2 e2 t2 n2 k2) ∧ yi_goes P L g2 k2 b2 a2 → yi_fine P L (yk_but q) yk_all w → pair b2 (pair a2 (pair m2 h2)) ∈ yk_but q" yk_fine_goes)
				(n #"q ∈ yk_but q ↔ ¬ q = q" (by member))
				(e #"q = q" mEqId)
				(c1 #"q = pair b2 (pair a2 (pair m2 h2)) → (q ∈ yk_but q ↔ pair b2 (pair a2 (pair m2 h2)) ∈ yk_but q)" (by congr))
				(c2b #"q = pair b2 (pair a2 (pair m2 h2)) → (q ∈ J ↔ pair b2 (pair a2 (pair m2 h2)) ∈ J)" (by congr))
				(k1 #"q = pair b2 (pair a2 (pair m2 h2)) → (w = pair s2 (pair m2 h2) ∧ s2 = ym_state g2 d2 c2 e2 t2 n2 k2) ∧ yi_goes P L g2 k2 b2 a2 → (∀ y (related (yk_next P L) x y → y ∈ J) ∧ ((x = pair b (pair a (pair m h)) ∧ pr b (pr (yb_types a) k) ∈ P) ∧ yk_here v a k m h)) ∧ (yi_from P L yk_all yk_all v ∧ reaches (yi_inner P L) v w) → pair b2 (pair a2 (pair m2 h2)) ∈ J" (by taut al d o1 o2 o3 g n e c1 c2b))
				(hj #"(w = pair s2 (pair m2 h2) ∧ s2 = ym_state g2 d2 c2 e2 t2 n2 k2) ∧ yi_goes P L g2 k2 b2 a2 → (∀ y (related (yk_next P L) x y → y ∈ J) ∧ ((x = pair b (pair a (pair m h)) ∧ pr b (pr (yb_types a) k) ∈ P) ∧ yk_here v a k m h)) ∧ (yi_from P L yk_all yk_all v ∧ reaches (yi_inner P L) v w) → pair b2 (pair a2 (pair m2 h2)) ∈ J" (ax_mp ym_pair_set (!! eex q k1)))
				(f0 #"(w = pair s2 (pair m2 h2) ∧ s2 = ym_state g2 d2 c2 e2 t2 n2 k2) ∧ k2 = mz → yi_fine P L I E w → ∃ z ∃ p (h2 = pr (linux_amd64_exitEvent z) p ∧ pair z (pair m2 p) ∈ E)" (!! yk_fine_ends z p))
				(hj2 #"(w = pair s2 (pair m2 h2) ∧ s2 = ym_state g2 d2 c2 e2 t2 n2 k2) ∧ yi_goes P L g2 k2 b2 a2 → yi_fine P L I E w ∧ ((∀ y (related (yk_next P L) x y → y ∈ J) ∧ ((x = pair b (pair a (pair m h)) ∧ pr b (pr (yb_types a) k) ∈ P) ∧ yk_here v a k m h)) ∧ (yi_from P L yk_all yk_all v ∧ reaches (yi_inner P L) v w)) → pair b2 (pair a2 (pair m2 h2)) ∈ J" (by taut hj))
				(he #"(w = pair s2 (pair m2 h2) ∧ s2 = ym_state g2 d2 c2 e2 t2 n2 k2) ∧ k2 = mz → yi_fine P L I E w ∧ ((∀ y (related (yk_next P L) x y → y ∈ J) ∧ ((x = pair b (pair a (pair m h)) ∧ pr b (pr (yb_types a) k) ∈ P) ∧ yk_here v a k m h)) ∧ (yi_from P L yk_all yk_all v ∧ reaches (yi_inner P L) v w)) → ∃ z ∃ p (h2 = pr (linux_amd64_exitEvent z) p ∧ pair z (pair m2 p) ∈ E)" (by taut f0))
				(r #"yi_fine P L I E w → yi_fine P L I E w ∧ ((∀ y (related (yk_next P L) x y → y ∈ J) ∧ ((x = pair b (pair a (pair m h)) ∧ pr b (pr (yb_types a) k) ∈ P) ∧ yk_here v a k m h)) ∧ (yi_from P L yk_all yk_all v ∧ reaches (yi_inner P L) v w)) → yi_fine P L J E w" (!! yk_fine_by s2 g2 d2 c2 e2 t2 n2 k2 m2 h2 b3 a3 z3 p3 b2 a2 z p hj2 he))
				(by taut r)))
		(theorem F yk_next_state ((P L I J E class) (x set) (bound y set)) #"yk_state P L I E x ∧ ∀ y (related (yk_next P L) x y → y ∈ J) → yk_state P L J E x"
			(proof
				(f #"(∀ y (related (yk_next P L) x y → y ∈ J) ∧ ((x = pair b (pair a (pair m h)) ∧ pr b (pr (yb_types a) k) ∈ P) ∧ yk_here v a k m h)) ∧ (yi_from P L yk_all yk_all v ∧ reaches (yi_inner P L) v w) → yi_fine P L I E w → yi_fine P L J E w" (!! yk_next_fine y))
				(a1 #"yk_state P L I E x → x = pair b (pair a (pair m h)) ∧ pr b (pr (yb_types a) k) ∈ P → yk_body P L I E a k m h" yk_state_at)
				(a2 #"yk_body P L I E a k m h → yk_here v a k m h → yi_from P L yk_all yk_all v → yi_from P L I E v" yk_body_at)
				(a3 #"yi_from P L I E v → reaches (yi_inner P L) v w → yi_fine P L I E w" yi_from_at)
				(b1 #"(((yk_state P L I E x ∧ ∀ y (related (yk_next P L) x y → y ∈ J)) ∧ (x = pair b (pair a (pair m h)) ∧ pr b (pr (yb_types a) k) ∈ P)) ∧ yk_here v a k m h) ∧ yi_from P L yk_all yk_all v → reaches (yi_inner P L) v w → yi_fine P L J E w" (by taut f a1 a2 a3))
				(b2 #"(((yk_state P L I E x ∧ ∀ y (related (yk_next P L) x y → y ∈ J)) ∧ (x = pair b (pair a (pair m h)) ∧ pr b (pr (yb_types a) k) ∈ P)) ∧ yk_here v a k m h) ∧ yi_from P L yk_all yk_all v → ∀ w (reaches (yi_inner P L) v w → yi_fine P L J E w)" (!! iald w b1))
				(b3 #"(((yk_state P L I E x ∧ ∀ y (related (yk_next P L) x y → y ∈ J)) ∧ (x = pair b (pair a (pair m h)) ∧ pr b (pr (yb_types a) k) ∈ P)) ∧ yk_here v a k m h) ∧ yi_from P L yk_all yk_all v → yi_from P L J E v" b2)
				(b4 #"(yk_state P L I E x ∧ ∀ y (related (yk_next P L) x y → y ∈ J)) ∧ (x = pair b (pair a (pair m h)) ∧ pr b (pr (yb_types a) k) ∈ P) → yk_body P L J E a k m h" (!! yk_body_of v (exp (exp b3))))
				(!! yk_state_of b a m h k (exp b4))))
		# --What holds until a state in Q is reached
		(theorem F yk_before_is ((P L Q class) (x y set)) #"related (yk_before P L Q) x y ↔ related (yk_next P L) x y ∧ ¬ x ∈ Q"
			(proof (by member)))
		(theorem F yk_until_is ((P L I E Q class) (x set) (bound y set)) #"x ∈ yk_until P L I E Q ↔ ∀ y (reaches (yk_before P L Q) x y → y ∈ Q ∨ (y ∈ I ∧ yk_state P L yk_all E y))"
			(proof (by member)))
		(theorem F yk_until_at ((P L I E Q class) (x y set)) #"x ∈ yk_until P L I E Q → reaches (yk_before P L Q) x y → y ∈ Q ∨ (y ∈ I ∧ yk_state P L yk_all E y)"
			(proof
				(m #"x ∈ yk_until P L I E Q ↔ ∀ y1 (reaches (yk_before P L Q) x y1 → y1 ∈ Q ∨ (y1 ∈ I ∧ yk_state P L yk_all E y1))" (!! yk_until_is y1))
				(m2 #"x ∈ yk_until P L I E Q → ∀ y1 (reaches (yk_before P L Q) x y1 → y1 ∈ Q ∨ (y1 ∈ I ∧ yk_state P L yk_all E y1))" (by taut m))
				(by inst m2 y)))
		(theorem F yk_until_of ((P L I E Q class) (x set) (D wff) (bound y set) (h #"D → reaches (yk_before P L Q) x y → y ∈ Q ∨ (y ∈ I ∧ yk_state P L yk_all E y)")) #"D → x ∈ yk_until P L I E Q"
			(proof
				(m #"x ∈ yk_until P L I E Q ↔ ∀ y (reaches (yk_before P L Q) x y → y ∈ Q ∨ (y ∈ I ∧ yk_state P L yk_all E y))" (!! yk_until_is y))
				(a #"D → ∀ y (reaches (yk_before P L Q) x y → y ∈ Q ∨ (y ∈ I ∧ yk_state P L yk_all E y))" (!! iald y h))
				(by taut m a)))
		(theorem F yk_until_here ((P L I E Q class) (x set)) #"x ∈ yk_until P L I E Q → x ∈ Q ∨ (x ∈ I ∧ yk_state P L yk_all E x)"
			(proof
				(a #"x ∈ yk_until P L I E Q → reaches (yk_before P L Q) x x → x ∈ Q ∨ (x ∈ I ∧ yk_state P L yk_all E x)" yk_until_at)
				(r #"reaches (yk_before P L Q) x x" reaches_refl)
				(by taut a r)))
		(theorem F yk_until_next ((P L I E Q class) (x y set)) #"(x ∈ yk_until P L I E Q ∧ ¬ x ∈ Q) ∧ related (yk_next P L) x y → y ∈ yk_until P L I E Q"
			(proof
				(s #"related (yk_before P L Q) x y ↔ related (yk_next P L) x y ∧ ¬ x ∈ Q" yk_before_is)
				(f #"related (yk_before P L Q) x y ∧ reaches (yk_before P L Q) y z → reaches (yk_before P L Q) x z" yi_reaches_first)
				(a #"x ∈ yk_until P L I E Q → reaches (yk_before P L Q) x z → z ∈ Q ∨ (z ∈ I ∧ yk_state P L yk_all E z)" yk_until_at)
				(k #"(x ∈ yk_until P L I E Q ∧ ¬ x ∈ Q) ∧ related (yk_next P L) x y → reaches (yk_before P L Q) y z → z ∈ Q ∨ (z ∈ I ∧ yk_state P L yk_all E z)" (by taut s f a))
				(!! yk_until_of z k)))
		(theorem F yk_until_state ((P L I E Q class) (x set)) #"x ∈ yk_until P L I E Q ∧ ¬ x ∈ Q → yk_state P L (yk_until P L I E Q) E x"
			(proof
				(h #"x ∈ yk_until P L I E Q → x ∈ Q ∨ (x ∈ I ∧ yk_state P L yk_all E x)" yk_until_here)
				(n #"(x ∈ yk_until P L I E Q ∧ ¬ x ∈ Q) ∧ related (yk_next P L) x y → y ∈ yk_until P L I E Q" yk_until_next)
				(n2b #"x ∈ yk_until P L I E Q ∧ ¬ x ∈ Q → ∀ y (related (yk_next P L) x y → y ∈ yk_until P L I E Q)" (!! iald y (exp n)))
				(b #"yk_state P L yk_all E x ∧ ∀ y (related (yk_next P L) x y → y ∈ yk_until P L I E Q) → yk_state P L (yk_until P L I E Q) E x" (!! yk_next_state y))
				(by taut h n2b b)))
		(theorem F pub yk_until_end ((P L I E Q class)) #"Q ⊆ yk_until P L I E Q"
			(proof
				(mz1 #"z ∈ {q | q = x} ↔ z = x" (by member))
				(mx #"x ∈ {q | q = x} ↔ x = x" (by member))
				(my #"y ∈ {q | q = x} ↔ y = x" (by member))
				(mw #"w ∈ {q | q = x} ↔ w = x" (by member))
				(e #"x = x" mEqId)
				(c #"z = x → (z ∈ Q ↔ x ∈ Q)" (by congr))
				(c2b #"y = x → (y ∈ Q ↔ x ∈ Q)" (by congr))
				(s #"related (yk_before P L Q) z w ↔ related (yk_next P L) z w ∧ ¬ z ∈ Q" yk_before_is)
				(k #"x ∈ Q → (z ∈ {q | q = x} ∧ related (yk_before P L Q) z w → w ∈ {q | q = x})" (by taut mz1 mw c s))
				(k2 #"x ∈ Q → ∀ z ∀ w (z ∈ {q | q = x} ∧ related (yk_before P L Q) z w → w ∈ {q | q = x})" (!! iald z (!! iald w k)))
				(i #"x ∈ {q | q = x} → ∀ z ∀ w (z ∈ {q | q = x} ∧ related (yk_before P L Q) z w → w ∈ {q | q = x}) → reaches (yk_before P L Q) x y → y ∈ {q | q = x}" (!! reaches_induction z w))
				(l #"x ∈ Q → reaches (yk_before P L Q) x y → y ∈ Q ∨ (y ∈ I ∧ yk_state P L yk_all E y)" (by taut mx e k2 i my c2b))
				(a #"x ∈ Q → x ∈ yk_until P L I E Q" (!! yk_until_of y l))
				(b #"T. → x ∈ Q → x ∈ yk_until P L I E Q" (La1i a))
				(ax_mp tru (!! yk_sub x b))))
		(theorem F pub yk_until_in ((P L I E Q class)) #"yk_until P L I E Q ⊆ union_class I Q"
			(proof
				(h #"x ∈ yk_until P L I E Q → x ∈ Q ∨ (x ∈ I ∧ yk_state P L yk_all E x)" yk_until_here)
				(u #"x ∈ union_class I Q ↔ x ∈ I ∨ x ∈ Q" in_union)
				(b #"T. → x ∈ yk_until P L I E Q → x ∈ union_class I Q" (by taut h u))
				(ax_mp tru (!! yk_sub x b))))
		# The rule: W is what holds at blocks that are known, K at all, which its blocks keep
		(theorem F pub yk_until_by ((P L K W I E Q class))
			#"((yk_part P L K K yk_all ∧ W ⊆ I) ∧ yk_part P L (inter_class K W) (yk_until P L I E (union_class W Q)) E) → inter_class K (yk_until P L I E (union_class W Q)) ⊆ yk_until P L I E Q"
			(proof
				(mz1 #"z ∈ inter_class K (yk_until P L I E (union_class W Q)) ↔ z ∈ K ∧ z ∈ yk_until P L I E (union_class W Q)" in_inter)
				(mw #"w ∈ inter_class K (yk_until P L I E (union_class W Q)) ↔ w ∈ K ∧ w ∈ yk_until P L I E (union_class W Q)" in_inter)
				(my #"y ∈ inter_class K (yk_until P L I E (union_class W Q)) ↔ y ∈ K ∧ y ∈ yk_until P L I E (union_class W Q)" in_inter)
				(uz #"z ∈ union_class W Q ↔ z ∈ W ∨ z ∈ Q" in_union)
				(uy #"y ∈ union_class W Q ↔ y ∈ W ∨ y ∈ Q" in_union)
				(iz #"z ∈ inter_class K W ↔ z ∈ K ∧ z ∈ W" in_inter)
				(iy #"y ∈ inter_class K W ↔ y ∈ K ∧ y ∈ W" in_inter)
				(s #"related (yk_before P L Q) z w ↔ related (yk_next P L) z w ∧ ¬ z ∈ Q" yk_before_is)
				(k1 #"yk_part P L K K yk_all → z ∈ K → yk_state P L K yk_all z" yk_part_at)
				(k2 #"yk_state P L K yk_all z → related (yk_next P L) z w → w ∈ K" yk_state_next)
				(w1 #"yk_part P L (inter_class K W) (yk_until P L I E (union_class W Q)) E → z ∈ inter_class K W → yk_state P L (yk_until P L I E (union_class W Q)) E z" yk_part_at)
				(w2 #"yk_state P L (yk_until P L I E (union_class W Q)) E z → related (yk_next P L) z w → w ∈ yk_until P L I E (union_class W Q)" yk_state_next)
				(n #"(z ∈ yk_until P L I E (union_class W Q) ∧ ¬ z ∈ union_class W Q) ∧ related (yk_next P L) z w → w ∈ yk_until P L I E (union_class W Q)" yk_until_next)
				(st #"((yk_part P L K K yk_all ∧ W ⊆ I) ∧ yk_part P L (inter_class K W) (yk_until P L I E (union_class W Q)) E) → (z ∈ inter_class K (yk_until P L I E (union_class W Q)) ∧ related (yk_before P L Q) z w → w ∈ inter_class K (yk_until P L I E (union_class W Q)))" (by taut mz1 mw uz iz s k1 k2 w1 w2 n))
				(st2 #"((yk_part P L K K yk_all ∧ W ⊆ I) ∧ yk_part P L (inter_class K W) (yk_until P L I E (union_class W Q)) E) → ∀ z ∀ w (z ∈ inter_class K (yk_until P L I E (union_class W Q)) ∧ related (yk_before P L Q) z w → w ∈ inter_class K (yk_until P L I E (union_class W Q)))" (!! iald z (!! iald w st)))
				(i #"x ∈ inter_class K (yk_until P L I E (union_class W Q)) → ∀ z ∀ w (z ∈ inter_class K (yk_until P L I E (union_class W Q)) ∧ related (yk_before P L Q) z w → w ∈ inter_class K (yk_until P L I E (union_class W Q))) → reaches (yk_before P L Q) x y → y ∈ inter_class K (yk_until P L I E (union_class W Q))" (!! reaches_induction z w))
				(h #"y ∈ yk_until P L I E (union_class W Q) → y ∈ union_class W Q ∨ (y ∈ I ∧ yk_state P L yk_all E y)" yk_until_here)
				(wi1 #"W ⊆ I → y ∈ W → y ∈ I" sub_mem)
				(p1 #"yk_part P L (inter_class K W) (yk_until P L I E (union_class W Q)) E → y ∈ inter_class K W → yk_state P L (yk_until P L I E (union_class W Q)) E y" yk_part_at)
				(m1 #"yk_until P L I E (union_class W Q) ⊆ yk_all" yk_sub_all)
				(m2 #"E ⊆ E" sub_refl)
				(m3 #"yk_until P L I E (union_class W Q) ⊆ yk_all ∧ E ⊆ E → yk_state P L (yk_until P L I E (union_class W Q)) E y → yk_state P L yk_all E y" yk_state_more)
				(l #"((yk_part P L K K yk_all ∧ W ⊆ I) ∧ yk_part P L (inter_class K W) (yk_until P L I E (union_class W Q)) E) ∧ x ∈ inter_class K (yk_until P L I E (union_class W Q)) → reaches (yk_before P L Q) x y → y ∈ Q ∨ (y ∈ I ∧ yk_state P L yk_all E y)" (by taut st2 i my h uy iy wi1 p1 m1 m2 m3))
				(!! yk_sub x (exp (!! yk_until_of y l)))))
		(theorem F pub yk_until_more ((P L I J F E Q R class)) #"(I ⊆ J ∧ F ⊆ E) ∧ Q ⊆ R → yk_until P L I F Q ⊆ yk_until P L J E R"
			(proof
				(sz #"related (yk_before P L R) z w ↔ related (yk_next P L) z w ∧ ¬ z ∈ R" yk_before_is)
				(q #"Q ⊆ R → z ∈ Q → z ∈ R" sub_mem)
				(n #"(z ∈ yk_until P L I F Q ∧ ¬ z ∈ Q) ∧ related (yk_next P L) z w → w ∈ yk_until P L I F Q" yk_until_next)
				(st #"(I ⊆ J ∧ F ⊆ E) ∧ Q ⊆ R → (z ∈ yk_until P L I F Q ∧ related (yk_before P L R) z w → w ∈ yk_until P L I F Q)" (by taut sz q n))
				(st2 #"(I ⊆ J ∧ F ⊆ E) ∧ Q ⊆ R → ∀ z ∀ w (z ∈ yk_until P L I F Q ∧ related (yk_before P L R) z w → w ∈ yk_until P L I F Q)" (!! iald z (!! iald w st)))
				(i #"x ∈ yk_until P L I F Q → ∀ z ∀ w (z ∈ yk_until P L I F Q ∧ related (yk_before P L R) z w → w ∈ yk_until P L I F Q) → reaches (yk_before P L R) x y → y ∈ yk_until P L I F Q" (!! reaches_induction z w))
				(h #"y ∈ yk_until P L I F Q → y ∈ Q ∨ (y ∈ I ∧ yk_state P L yk_all F y)" yk_until_here)
				(qy #"Q ⊆ R → y ∈ Q → y ∈ R" sub_mem)
				(iy #"I ⊆ J → y ∈ I → y ∈ J" sub_mem)
				(m1 #"yk_all ⊆ yk_all" sub_refl)
				(m3 #"yk_all ⊆ yk_all ∧ F ⊆ E → yk_state P L yk_all F y → yk_state P L yk_all E y" yk_state_more)
				(l #"((I ⊆ J ∧ F ⊆ E) ∧ Q ⊆ R) ∧ x ∈ yk_until P L I F Q → reaches (yk_before P L R) x y → y ∈ R ∨ (y ∈ J ∧ yk_state P L yk_all E y)" (by taut st2 i h qy iy m1 m3))
				(!! yk_sub x (exp (!! yk_until_of y l)))))
		(theorem F pub yk_until_then ((P L I J E Q class)) #"I ⊆ J → yk_until P L I E (yk_until P L J E Q) ⊆ yk_until P L J E Q"
			(proof
				(ez #"yk_until P L J E Q ⊆ yk_until P L I E (yk_until P L J E Q)" yk_until_end)
				(ew #"yk_until P L J E Q ⊆ yk_until P L I E (yk_until P L J E Q) → w ∈ yk_until P L J E Q → w ∈ yk_until P L I E (yk_until P L J E Q)" sub_mem)
				(s #"related (yk_before P L Q) z w ↔ related (yk_next P L) z w ∧ ¬ z ∈ Q" yk_before_is)
				(n1 #"(z ∈ yk_until P L I E (yk_until P L J E Q) ∧ ¬ z ∈ yk_until P L J E Q) ∧ related (yk_next P L) z w → w ∈ yk_until P L I E (yk_until P L J E Q)" yk_until_next)
				(n2 #"(z ∈ yk_until P L J E Q ∧ ¬ z ∈ Q) ∧ related (yk_next P L) z w → w ∈ yk_until P L J E Q" yk_until_next)
				(st #"I ⊆ J → (z ∈ yk_until P L I E (yk_until P L J E Q) ∧ related (yk_before P L Q) z w → w ∈ yk_until P L I E (yk_until P L J E Q))" (by taut ez ew s n1 n2))
				(st2 #"I ⊆ J → ∀ z ∀ w (z ∈ yk_until P L I E (yk_until P L J E Q) ∧ related (yk_before P L Q) z w → w ∈ yk_until P L I E (yk_until P L J E Q))" (!! iald z (!! iald w st)))
				(i #"x ∈ yk_until P L I E (yk_until P L J E Q) → ∀ z ∀ w (z ∈ yk_until P L I E (yk_until P L J E Q) ∧ related (yk_before P L Q) z w → w ∈ yk_until P L I E (yk_until P L J E Q)) → reaches (yk_before P L Q) x y → y ∈ yk_until P L I E (yk_until P L J E Q)" (!! reaches_induction z w))
				(h1 #"y ∈ yk_until P L I E (yk_until P L J E Q) → y ∈ yk_until P L J E Q ∨ (y ∈ I ∧ yk_state P L yk_all E y)" yk_until_here)
				(h2 #"y ∈ yk_until P L J E Q → y ∈ Q ∨ (y ∈ J ∧ yk_state P L yk_all E y)" yk_until_here)
				(iy #"I ⊆ J → y ∈ I → y ∈ J" sub_mem)
				(l #"I ⊆ J ∧ x ∈ yk_until P L I E (yk_until P L J E Q) → reaches (yk_before P L Q) x y → y ∈ Q ∨ (y ∈ J ∧ yk_state P L yk_all E y)" (by taut st2 i h1 h2 iy))
				(!! yk_sub x (exp (!! yk_until_of y l)))))
		# 1 block: a step of the rule, for procedures without loops
		(theorem F yk_until_go ((P L I E Q class) (x set)) #"x ∈ I ∧ yk_state P L (yk_until P L I E Q) E x → x ∈ yk_until P L I E Q"
			(proof
				(mz1 #"z ∈ {q | q = x ∨ q ∈ yk_until P L I E Q} ↔ z = x ∨ z ∈ yk_until P L I E Q" (by member))
				(mw #"w ∈ {q | q = x ∨ q ∈ yk_until P L I E Q} ↔ w = x ∨ w ∈ yk_until P L I E Q" (by member))
				(mx #"x ∈ {q | q = x ∨ q ∈ yk_until P L I E Q} ↔ x = x ∨ x ∈ yk_until P L I E Q" (by member))
				(my #"y ∈ {q | q = x ∨ q ∈ yk_until P L I E Q} ↔ y = x ∨ y ∈ yk_until P L I E Q" (by member))
				(e #"x = x" mEqId)
				(s #"related (yk_before P L Q) z w ↔ related (yk_next P L) z w ∧ ¬ z ∈ Q" yk_before_is)
				(n1 #"(z ∈ yk_until P L I E Q ∧ ¬ z ∈ Q) ∧ related (yk_next P L) z w → w ∈ yk_until P L I E Q" yk_until_next)
				(n2 #"yk_state P L (yk_until P L I E Q) E z → related (yk_next P L) z w → w ∈ yk_until P L I E Q" yk_state_next)
				(c1 #"z = x → (yk_state P L (yk_until P L I E Q) E z ↔ yk_state P L (yk_until P L I E Q) E x)" (by congr))
				(st #"x ∈ I ∧ yk_state P L (yk_until P L I E Q) E x → (z ∈ {q | q = x ∨ q ∈ yk_until P L I E Q} ∧ related (yk_before P L Q) z w → w ∈ {q | q = x ∨ q ∈ yk_until P L I E Q})" (by taut mz1 mw s n1 n2 c1))
				(st2 #"x ∈ I ∧ yk_state P L (yk_until P L I E Q) E x → ∀ z ∀ w (z ∈ {q | q = x ∨ q ∈ yk_until P L I E Q} ∧ related (yk_before P L Q) z w → w ∈ {q | q = x ∨ q ∈ yk_until P L I E Q})" (!! iald z (!! iald w st)))
				(i #"x ∈ {q | q = x ∨ q ∈ yk_until P L I E Q} → ∀ z ∀ w (z ∈ {q | q = x ∨ q ∈ yk_until P L I E Q} ∧ related (yk_before P L Q) z w → w ∈ {q | q = x ∨ q ∈ yk_until P L I E Q}) → reaches (yk_before P L Q) x y → y ∈ {q | q = x ∨ q ∈ yk_until P L I E Q}" (!! reaches_induction z w))
				(h #"y ∈ yk_until P L I E Q → y ∈ Q ∨ (y ∈ I ∧ yk_state P L yk_all E y)" yk_until_here)
				(m1 #"yk_until P L I E Q ⊆ yk_all" yk_sub_all)
				(m2 #"E ⊆ E" sub_refl)
				(m3 #"yk_until P L I E Q ⊆ yk_all ∧ E ⊆ E → yk_state P L (yk_until P L I E Q) E x → yk_state P L yk_all E x" yk_state_more)
				(c2b #"y = x → (y ∈ I ↔ x ∈ I)" (by congr))
				(c3 #"y = x → (yk_state P L yk_all E y ↔ yk_state P L yk_all E x)" (by congr))
				(l #"x ∈ I ∧ yk_state P L (yk_until P L I E Q) E x → reaches (yk_before P L Q) x y → y ∈ Q ∨ (y ∈ I ∧ yk_state P L yk_all E y)" (by taut mx e st2 i my h m1 m2 m3 c2b c3))
				(!! yk_until_of y l)))
		(theorem F yk_body_env ((P L J E G K M H class)) #"(yi_env G ∧ yi_memory M → yk_body P L J E G K M H) → yk_body P L J E G K M H"
			(proof
				(a #"yk_body P L J E G K M H → yk_here x G K M H → yi_from P L yk_all yk_all x → yi_from P L J E x" yk_body_at)
				(c1 #"g = G → (yi_env g ↔ yi_env G)" (by congr))
				(c2b #"m = M → (yi_memory m ↔ yi_memory M)" (by congr))
				(b #"((g = G ∧ k = K) ∧ (m = M ∧ h = H)) ∧ ((s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ ¬ e = u1)) → yi_env G ∧ yi_memory M" (by taut c1 c2b))
				(w #"yk_here x G K M H → yi_env G ∧ yi_memory M" (!! yk_here_use g k m h d c e t n s b))
				(q #"(yi_env G ∧ yi_memory M → yk_body P L J E G K M H) → yk_here x G K M H → yi_from P L yk_all yk_all x → yi_from P L J E x" (by taut a w))
				(!! yk_body_of x q)))
		(theorem F yk_block_is ((P S K class) (b a k set) (hs #"is_set S") (hk #"is_set K")) #"(yi_env P ∧ pr b (pr S K) ∈ P) ∧ pr b (pr (yb_types a) k) ∈ P → k = K"
			(proof
				(d #"yi_env P → ∀ x ∀ y ∀ z (pr x y ∈ P ∧ pr x z ∈ P → y = z)" Lid)
				(i #"yi_env P → pr b y ∈ P ∧ pr b z ∈ P → y = z" (by inst d b y z))
				(c1 #"y = pr (yb_types a) k → (pr b y ∈ P ↔ pr b (pr (yb_types a) k) ∈ P)" (by congr))
				(c2b #"z = pr S K → (pr b z ∈ P ↔ pr b (pr S K) ∈ P)" (by congr))
				(c3 #"y = pr (yb_types a) k ∧ z = pr S K → (y = z ↔ pr (yb_types a) k = pr S K)" (by congr))
				(q1 #"y = pr (yb_types a) k → z = pr S K → (yi_env P ∧ pr b (pr S K) ∈ P) ∧ pr b (pr (yb_types a) k) ∈ P → pr (yb_types a) k = pr S K" (by taut i c1 c2b c3))
				(q2 #"z = pr S K → (yi_env P ∧ pr b (pr S K) ∈ P) ∧ pr b (pr (yb_types a) k) ∈ P → pr (yb_types a) k = pr S K" (ax_mp ym_pair_set (!! yi_val0 y q1)))
				(q3 #"(yi_env P ∧ pr b (pr S K) ∈ P) ∧ pr b (pr (yb_types a) k) ∈ P → pr (yb_types a) k = pr S K" (ax_mp ym_pair_set (!! yi_val0 z q2)))
				(j #"pr (yb_types a) k = pr u K → yb_types a = u ∧ k = K" (ym_pair_sets set_is_set hk))
				(j1 #"u = S → (pr (yb_types a) k = pr S K ↔ pr (yb_types a) k = pr u K)" (by congr))
				(j2 #"u = S → pr (yb_types a) k = pr S K → k = K" (by taut j j1))
				(j3 #"pr (yb_types a) k = pr S K → k = K" (ax_mp hs (!! yi_val0 u j2)))
				(by taut q3 j3)))
		(theorem F yk_until_block0 ((P L I E Q S K class) (b a m h set) (hs #"is_set S") (hk #"is_set K"))
			#"((yi_env P ∧ pr b (pr S K) ∈ P) ∧ pair b (pair a (pair m h)) ∈ I) ∧ (yi_env a ∧ yi_memory m → yk_body P L (yk_until P L I E Q) E a K m h) → pair b (pair a (pair m h)) ∈ yk_until P L I E Q"
			(proof
				(g #"x ∈ I ∧ yk_state P L (yk_until P L I E Q) E x → x ∈ yk_until P L I E Q" yk_until_go)
				(i1 #"x = pair b (pair a (pair m h)) ∧ x = pair b1 (pair a1 (pair m1 h1)) → (b = b1 ∧ a = a1) ∧ (m = m1 ∧ h = h1)" (by cases))
				(bk #"(yi_env P ∧ pr b (pr S K) ∈ P) ∧ pr b (pr (yb_types a) k) ∈ P → k = K" (yk_block_is hs hk))
				(n #"(yi_env a ∧ yi_memory m → yk_body P L (yk_until P L I E Q) E a K m h) → yk_body P L (yk_until P L I E Q) E a K m h" yk_body_env)
				(c1 #"b = b1 ∧ a = a1 → (pr b (pr (yb_types a) k) ∈ P ↔ pr b1 (pr (yb_types a1) k) ∈ P)" (by congr))
				(c2b #"((b = b1 ∧ a = a1) ∧ (m = m1 ∧ h = h1)) ∧ k = K → (yk_body P L (yk_until P L I E Q) E a1 k m1 h1 ↔ yk_body P L (yk_until P L I E Q) E a K m h)" (by congr))
				(q #"x = pair b (pair a (pair m h)) ∧ (((yi_env P ∧ pr b (pr S K) ∈ P) ∧ pair b (pair a (pair m h)) ∈ I) ∧ (yi_env a ∧ yi_memory m → yk_body P L (yk_until P L I E Q) E a K m h)) → x = pair b1 (pair a1 (pair m1 h1)) ∧ pr b1 (pr (yb_types a1) k) ∈ P → yk_body P L (yk_until P L I E Q) E a1 k m1 h1" (by taut i1 bk n c1 c2b))
				(s #"x = pair b (pair a (pair m h)) ∧ (((yi_env P ∧ pr b (pr S K) ∈ P) ∧ pair b (pair a (pair m h)) ∈ I) ∧ (yi_env a ∧ yi_memory m → yk_body P L (yk_until P L I E Q) E a K m h)) → yk_state P L (yk_until P L I E Q) E x" (!! yk_state_of b1 a1 m1 h1 k q))
				(c3 #"x = pair b (pair a (pair m h)) → (x ∈ I ↔ pair b (pair a (pair m h)) ∈ I)" (by congr))
				(c4 #"x = pair b (pair a (pair m h)) → (x ∈ yk_until P L I E Q ↔ pair b (pair a (pair m h)) ∈ yk_until P L I E Q)" (by congr))
				(r #"x = pair b (pair a (pair m h)) → (((yi_env P ∧ pr b (pr S K) ∈ P) ∧ pair b (pair a (pair m h)) ∈ I) ∧ (yi_env a ∧ yi_memory m → yk_body P L (yk_until P L I E Q) E a K m h)) → pair b (pair a (pair m h)) ∈ yk_until P L I E Q" (by taut g s c3 c4))
				(ax_mp ym_pair_set (!! yi_val0 x r))))
		(theorem F pub yk_until_block ((P L I E Q B A M H S K class) (hb #"is_set B") (ha #"is_set A") (hs #"is_set S") (hk #"is_set K"))
			#"is_set M ∧ is_set H → ((yi_env P ∧ pr B (pr S K) ∈ P) ∧ pair B (pair A (pair M H)) ∈ I) ∧ (yi_env A ∧ yi_memory M → yk_body P L (yk_until P L I E Q) E A K M H) → pair B (pair A (pair M H)) ∈ yk_until P L I E Q"
			(proof
				(z #"((yi_env P ∧ pr b (pr S K) ∈ P) ∧ pair b (pair a (pair m h)) ∈ I) ∧ (yi_env a ∧ yi_memory m → yk_body P L (yk_until P L I E Q) E a K m h) → pair b (pair a (pair m h)) ∈ yk_until P L I E Q" (yk_until_block0 hs hk))
				(c #"((b = B ∧ a = A) ∧ (m = M ∧ h = H)) → (((yi_env P ∧ pr b (pr S K) ∈ P) ∧ pair b (pair a (pair m h)) ∈ I) ∧ (yi_env a ∧ yi_memory m → yk_body P L (yk_until P L I E Q) E a K m h) → pair b (pair a (pair m h)) ∈ yk_until P L I E Q ↔ ((yi_env P ∧ pr B (pr S K) ∈ P) ∧ pair B (pair A (pair M H)) ∈ I) ∧ (yi_env A ∧ yi_memory M → yk_body P L (yk_until P L I E Q) E A K M H) → pair B (pair A (pair M H)) ∈ yk_until P L I E Q)" (by congr))
				(c1 #"b = B → a = A → m = M → h = H → ((yi_env P ∧ pr B (pr S K) ∈ P) ∧ pair B (pair A (pair M H)) ∈ I) ∧ (yi_env A ∧ yi_memory M → yk_body P L (yk_until P L I E Q) E A K M H) → pair B (pair A (pair M H)) ∈ yk_until P L I E Q" (by taut z c))
				(c2b #"a = A → m = M → h = H → ((yi_env P ∧ pr B (pr S K) ∈ P) ∧ pair B (pair A (pair M H)) ∈ I) ∧ (yi_env A ∧ yi_memory M → yk_body P L (yk_until P L I E Q) E A K M H) → pair B (pair A (pair M H)) ∈ yk_until P L I E Q" (ax_mp hb (!! yi_val0 b c1)))
				(c3 #"m = M → h = H → ((yi_env P ∧ pr B (pr S K) ∈ P) ∧ pair B (pair A (pair M H)) ∈ I) ∧ (yi_env A ∧ yi_memory M → yk_body P L (yk_until P L I E Q) E A K M H) → pair B (pair A (pair M H)) ∈ yk_until P L I E Q" (ax_mp ha (!! yi_val0 a c2b)))
				(c4 #"is_set M → h = H → ((yi_env P ∧ pr B (pr S K) ∈ P) ∧ pair B (pair A (pair M H)) ∈ I) ∧ (yi_env A ∧ yi_memory M → yk_body P L (yk_until P L I E Q) E A K M H) → pair B (pair A (pair M H)) ∈ yk_until P L I E Q" (!! yi_val0 m c3))
				(c5 #"h = H → is_set M → ((yi_env P ∧ pr B (pr S K) ∈ P) ∧ pair B (pair A (pair M H)) ∈ I) ∧ (yi_env A ∧ yi_memory M → yk_body P L (yk_until P L I E Q) E A K M H) → pair B (pair A (pair M H)) ∈ yk_until P L I E Q" (by taut c4))
				(c6 #"is_set H → is_set M → ((yi_env P ∧ pr B (pr S K) ∈ P) ∧ pair B (pair A (pair M H)) ∈ I) ∧ (yi_env A ∧ yi_memory M → yk_body P L (yk_until P L I E Q) E A K M H) → pair B (pair A (pair M H)) ∈ yk_until P L I E Q" (!! yi_val0 h c5))
				(by taut c6)))
		# Contracts
		(theorem F pub yk_calls_by ((P L I E B C class) (D wff) (bound x y set) (h #"D → x ∈ B → x ∈ yk_until P L I E {y | pair x y ∈ C}")) #"D → yk_calls P L I E B C"
			(proof (a #"D → ∀ x (x ∈ B → x ∈ yk_until P L I E {y | pair x y ∈ C})" (!! iald x h)) a))
		(theorem F pub yk_calls_use ((P L I E B C J class) (x set) (bound y set)) #"yk_calls P L I E B C → x ∈ B ∧ ∀ y (pair x y ∈ C → y ∈ J) → x ∈ yk_until P L I E J"
			(proof
				(a0 #"yk_calls P L I E B C → ∀ x1 (x1 ∈ B → x1 ∈ yk_until P L I E {y1 | pair x1 y1 ∈ C})" Lid)
				(a #"yk_calls P L I E B C → x ∈ B → x ∈ yk_until P L I E {y1 | pair x y1 ∈ C}" (by inst a0 x))
				(m #"z ∈ {y1 | pair x y1 ∈ C} ↔ pair x z ∈ C" (by member))
				(i0 #"∀ y (pair x y ∈ C → y ∈ J) → ∀ y (pair x y ∈ C → y ∈ J)" Lid)
				(i #"∀ y (pair x y ∈ C → y ∈ J) → pair x z ∈ C → z ∈ J" (by inst i0 z))
				(j #"∀ y (pair x y ∈ C → y ∈ J) → z ∈ {y1 | pair x y1 ∈ C} → z ∈ J" (by taut m i))
				(s #"∀ y (pair x y ∈ C → y ∈ J) → {y1 | pair x y1 ∈ C} ⊆ J" (!! yk_sub z j))
				(r1 #"I ⊆ I" sub_refl)
				(r2 #"E ⊆ E" sub_refl)
				(u #"(I ⊆ I ∧ E ⊆ E) ∧ {y1 | pair x y1 ∈ C} ⊆ J → yk_until P L I E {y1 | pair x y1 ∈ C} ⊆ yk_until P L I E J" yk_until_more)
				(v #"yk_until P L I E {y1 | pair x y1 ∈ C} ⊆ yk_until P L I E J → x ∈ yk_until P L I E {y1 | pair x y1 ∈ C} → x ∈ yk_until P L I E J" sub_mem)
				(by taut a s r1 r2 u v)))
		(theorem F pub yk_until_part ((P L I J E K class)) #"yk_part P L (inter_class K J) (yk_until P L I E J) E → yk_part P L (inter_class K (yk_until P L I E J)) (yk_until P L I E J) E"
			(proof
				(a #"yk_part P L (inter_class K J) (yk_until P L I E J) E → x ∈ inter_class K J → yk_state P L (yk_until P L I E J) E x" yk_part_at)
				(m1 #"x ∈ inter_class K J ↔ x ∈ K ∧ x ∈ J" in_inter)
				(m2 #"x ∈ inter_class K (yk_until P L I E J) ↔ x ∈ K ∧ x ∈ yk_until P L I E J" in_inter)
				(b #"x ∈ yk_until P L I E J ∧ ¬ x ∈ J → yk_state P L (yk_until P L I E J) E x" yk_until_state)
				(c #"yk_part P L (inter_class K J) (yk_until P L I E J) E → x ∈ inter_class K (yk_until P L I E J) → yk_state P L (yk_until P L I E J) E x" (by taut a b m1 m2))
				(!! yk_part_of x c)))
		(theorem F pub yk_program ((P L I N J F E class))
			#"yi_program P L I F → yk_part P L (inter_class I J) (yk_until P L N E J) E → yi_program P L (inter_class I (yk_until P L N E J)) (inter_class F E)"
			(proof
				(a #"yk_part P L (inter_class I J) (yk_until P L N E J) E → yk_part P L (inter_class I (yk_until P L N E J)) (yk_until P L N E J) E" yk_until_part)
				(b #"yi_program P L I F → yk_part P L (inter_class I (yk_until P L N E J)) (yk_until P L N E J) E → yi_program P L (inter_class I (yk_until P L N E J)) (inter_class F E)" yk_join)
				(by taut a b)))
		))
