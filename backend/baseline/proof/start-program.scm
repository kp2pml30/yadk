# The compiler program from its entry block to the first `next`: `ys_from_start`, and that it is never stuck on the way: `ys_start_safe`
(define-library (backend baseline proof start-program)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) def-text)
		(only (backend baseline proof formulas) add-decls decls-text)
		(only (backend baseline proof closed) class-of set-of-block)
		(rename (only (backend baseline proof states) theorem) (theorem named))
		(only (backend baseline proof start-way) ready run run-of-given)
		(prefix (only (backend baseline proof start-front) F) backend/baseline/proof/start-front:)
		(prefix (only (backend baseline proof start-trace) F) backend/baseline/proof/start-trace:)
		(prefix (only (backend baseline proof start-way) F) backend/baseline/proof/start-way:))
	(export F mm0)
	(begin
		(define F (unit "backend/baseline/proof/start-program"))
		(import-unit F backend/baseline/proof/start-front:F)
		(import-unit F backend/baseline/proof/start-trace:F)
		(import-unit F backend/baseline/proof/start-way:F)
		(define str string-append)

		# --States. T is the trace at `start`. The sets s a i n r h are the memory at `compile`, its arguments and the trace
		(define run-here (run-of-given "s" "a" "i" "n" "r"))
		(define words "(sxd_from1 (sxd_cons (pr (yb_bv u40) a) mz))")
		(define words-compile "(sxd_from1 (sxd_cons (pr (yb_bv u40) a) (sxd_cons (pr (yb_bv u40) i) (sxd_cons (pr (yb_bv u40) n) (sxd_cons (pr (yb_bv u40) r) mz)))))")
		(define given "(ys_input T s i n h ∧ ys_given s a i n r)")
		(define (some x) (str "∃ s ∃ a ∃ i ∃ n ∃ r ∃ h (" x ")"))
		# at the first `next`, with all that `ys_first` says and the trace that the reads left
		(define begun (str "(Z = pair " words " (pair m h) ∧ (" given " ∧ ys_ready L m " run-here "))"))
		(define foreign (str "(Z = pair " words-compile " (pair s h) ∧ (ys_input T s i n h ∧ ¬ ys_headed s i n))"))
		(define (with-z x z) (list->string (foldr (λ (c r) (if (eqv? c #\Z) (append (string->list z) r) (cons c r))) '() (string->list x))))
		(define F
			(add-decls F
				(list
					(list 'def 'ys_is_begun 'pub
						(def-text 'ys_is_begun '((L T B Z class) (dummy s a i n r h m set)) 'wff (str "B = bln_next ∧ " (some (str "∃ m " begun)))) #false)
					# at `compile`, with an input for which nothing is said here
					(list 'def 'ys_is_foreign 'pub
						(def-text 'ys_is_foreign '((T B Z class) (dummy s a i n r h set)) 'wff (str "B = bln_compile ∧ " (some foreign))) #false)
					# between `compile` and the first `next`
					(list 'def 'ys_way 'pub
						(def-text 'ys_way '((L T class) (dummy x s a i n r h set)) 'class
							(str "{x | " (some (str given " ∧ x ∈ inter_class (ys_D L " run-here ") (ys_traced h)")) "}")) #false))))
		(define F (add-decls F (append (class-of 'ys_begun 'ys_is_begun '(L T)) (class-of 'ys_foreign 'ys_is_foreign '(T)))))
		(def F ys_before ((L T class)) class #"union_class (ys_front T) (ys_way L T)")
		(def F ys_after ((L T class)) class #"union_class (ys_begun L T) (ys_foreign T)")
		(def F ys_exits () class #"union_class ys_failed ys_refused")
		(define region "(union_class (ys_before L T) (ys_after L T))")

		# --From the states at `compile` on
		(theorem F ys_pairs_under ((Q wff) (A B class) (bound x y s set) (p "yi_pairs A") (h #"Q → pair x y ∈ A → pair x y ∈ B")) #"Q → A ⊆ B"
			(proof
				(a #"yi_pairs A → s ∈ A → ∃ x ∃ y s = pair x y" (by inst (yi_pairs A) s))
				(c1 #"s = pair x y → (s ∈ A ↔ pair x y ∈ A)" (by congr)) (c2 #"s = pair x y → (s ∈ B ↔ pair x y ∈ B)" (by congr))
				(k #"s = pair x y → Q → s ∈ A → s ∈ B" (by taut c1 c2 h))
				(e #"(∃ x ∃ y s = pair x y) → Q → s ∈ A → s ∈ B" (!! eex x (!! eex y k)))
				(i #"Q → s ∈ A → s ∈ B" (by taut a p e))
				(!! iald s i)))
		(theorem F ys_pairs_both ((A B class) (bound s x y set) (p "yi_pairs A")) #"yi_pairs (inter_class A B)"
			(proof
				(a #"yi_pairs A → s ∈ A → ∃ x ∃ y s = pair x y" (by inst (yi_pairs A) s))
				(m #"s ∈ inter_class A B ↔ s ∈ A ∧ s ∈ B" in_inter)
				(k #"s ∈ inter_class A B → ∃ x ∃ y s = pair x y" (by taut a p m))
				(!! ax_gen s k)))
		(define D-here (str "(inter_class (ys_D L " run-here ") (ys_traced h))"))
		(define N-here (str "(inter_class (ys_N L " run-here ") (ys_traced h))"))
		(define entry "pair bln_start (pair mz (pair M T))")
		(define traced (str "pair x y ∈ inter_class (ys_N L " run-here ") (ys_traced h)"))
		(define set-words '(yz_set_from1 (yz_set_cons ym_pair_set (ax_mp pZeroNat yn_number))))
		(define F
			(add-decls F
				(list
					(named 'ys_to_begun 'local '((L T class) (x y s a i n r h set) (bound m k c1 c2 c3 c4 c5 c6 c7 set)) (str given " ∧ " traced " → pair x y ∈ ys_begun L T")
						(let*
							((at (str "pair " words " (pair m k)")) (state (str "pair x (" at ")")) (Zy (with-z begun "y")) (is (str "(y = " at " ∧ ys_ready L m " run-here ")"))
								(ends (str "∃ c1 ∃ c2 ∃ c3 ∃ c4 ∃ c5 ∃ c6 ∃ c7 (y = pair (sxd_from1 (sxd_cons (pr (yb_bv u40) c2) mz)) (pair c7 c6) ∧ ((ys_input T c1 c3 c4 c6 ∧ ys_given c1 c2 c3 c4 c5) ∧ ys_ready L c7 "
									(run-of-given "c1" "c2" "c3" "c4" "c5") "))")))
							(list ':steps
								(list 'o (str traced " → pair x y ∈ ys_N L " run-here " ∧ pair x y ∈ ys_traced h") '(yk_out_both ym_pair_set))
								(list 'f0 (str "ys_N L " run-here " ⊆ ys_first L " run-here) '(!! ys_first_from c1 c2 c3 c4 c5 c6 c7))
								(list 'f (str "pair x y ∈ ys_N L " run-here " → pair x y ∈ ys_first L " run-here) '(ax_mp f0 sub_mem))
								(list 'g (str "pair x y ∈ ys_first L " run-here " ↔ ys_is_first L " run-here " x y") 'ys_first_is)
								(list 'u (str "ys_is_first L " run-here " x y ↔ x = bln_next ∧ ∃ m ∃ k " is) 'Lbiid)
								(list 't (str state " ∈ ys_traced h ↔ (ys_loud x ∨ k = h)") (list 'ys_traced_at 'set_is_set set-words 'set_is_set 'set_is_set))
								(list 'c (str "y = " at " → (pair x y ∈ ys_traced h ↔ " state " ∈ ys_traced h)") '(by congr))
								'(l "x = bln_next → (ys_loud x ↔ ys_loud bln_next)" (by congr)) '(n0 "¬ ys_loud bln_next" ys_calm_next)
								(list 'e (str "k = h → " at " = pair " words " (pair m h)") '(by congr))
								(list 'e1 (str "y = " at " ∧ k = h → y = pair " words " (pair m h)") '(mEqTrd anl (Lsyl e anr)))
								(list 'k0 (str "((" given " ∧ x = bln_next) ∧ pair x y ∈ ys_traced h) ∧ " is " → " Zy) '(by taut t c l n0 e1))
								(list 'k1 (str "((" given " ∧ x = bln_next) ∧ pair x y ∈ ys_traced h) ∧ " is " → " ends) '(by exi k0 s a i n r h m))
								(list 'k2 (str is " → (" given " ∧ x = bln_next) ∧ pair x y ∈ ys_traced h → " ends) '(by taut k1))
								(list 'k3 (str "(∃ m ∃ k " is ") → (" given " ∧ x = bln_next) ∧ pair x y ∈ ys_traced h → " ends) '(!! eex m (!! eex k k2)))
								(list 'b (str "ys_is_begun L T x y ↔ x = bln_next ∧ " ends) 'Lbiid)
								'(d "pair x y ∈ ys_begun L T ↔ ys_is_begun L T x y" ys_begun_is)
								'(by taut o f g u k3 b d))))
					(named 'ys_way_is 'local '((L T X class) (bound p s a i n r h set) (x "is_set X")) (str "X ∈ ys_way L T ↔ " (some (str given " ∧ X ∈ " D-here)))
						(list ':steps
							(list 'm (str "p ∈ ys_way L T ↔ " (some (str given " ∧ p ∈ " D-here))) '(by member))
							'(c "p = X → (p ∈ ys_way L T ↔ X ∈ ys_way L T)" (by congr))
							(list 'd (str "p = X → ((" (some (str given " ∧ p ∈ " D-here)) ") ↔ " (some (str given " ∧ X ∈ " D-here)) ")") '(by congr))
							(list 'k (str "p = X → (X ∈ ys_way L T ↔ " (some (str given " ∧ X ∈ " D-here)) ")") '(by taut m c d))
							'(ax_mp x (!! yi_val0 p k))))
					(named 'ys_way_in 'local '((L T X class) (s a i n r h set) (bound p c1 c2 c3 c4 c5 c6 set) (x "is_set X")) (str given " ∧ X ∈ " D-here " → X ∈ ys_way L T")
						(let
							((ends (str "∃ c1 ∃ c2 ∃ c3 ∃ c4 ∃ c5 ∃ c6 ((ys_input T c1 c3 c4 c6 ∧ ys_given c1 c2 c3 c4 c5) ∧ X ∈ inter_class (ys_D L " (run-of-given "c1" "c2" "c3" "c4" "c5") ") (ys_traced c6))"))
								(here (str given " ∧ X ∈ " D-here)))
							(list ':steps
								(list 'm (str "X ∈ ys_way L T ↔ " ends) '(!! ys_way_is p c1 c2 c3 c4 c5 c6 x))
								(list 'k0 (str here " → " here) 'Lid)
								(list 'k (str here " → " ends) '(by exi k0 s a i n r h))
								'(by taut m k))))
					(named 'ys_union_at 'local '((A B X class) (bound q set) (x "is_set X")) "X ∈ union_class A B ↔ X ∈ A ∨ X ∈ B"
						'(:steps
							(m "q ∈ union_class A B ↔ q ∈ A ∨ q ∈ B" in_union)
							(c "q = X → (q ∈ union_class A B ↔ X ∈ union_class A B)" (by congr))
							(a "q = X → (q ∈ A ↔ X ∈ A)" (by congr)) (b "q = X → (q ∈ B ↔ X ∈ B)" (by congr))
							(k "q = X → (X ∈ union_class A B ↔ X ∈ A ∨ X ∈ B)" (by taut m c a b))
							(ax_mp x (!! yi_val0 q k))))
					(named 'ys_region_at 'local '((L T X class) (bound q set) (x "is_set X")) (str "X ∈ " region " ↔ (X ∈ ys_front T ∨ X ∈ ys_way L T) ∨ (X ∈ ys_begun L T ∨ X ∈ ys_foreign T)")
						(list ':steps
							(list 'a (str "X ∈ " region " ↔ X ∈ ys_before L T ∨ X ∈ ys_after L T") '(!! ys_union_at q x))
							'(b0 "X ∈ union_class (ys_front T) (ys_way L T) ↔ X ∈ ys_front T ∨ X ∈ ys_way L T" (!! ys_union_at q x))
							'(b "X ∈ ys_before L T ↔ X ∈ ys_front T ∨ X ∈ ys_way L T" b0)
							'(c0 "X ∈ union_class (ys_begun L T) (ys_foreign T) ↔ X ∈ ys_begun L T ∨ X ∈ ys_foreign T" (!! ys_union_at q x))
							'(c "X ∈ ys_after L T ↔ X ∈ ys_begun L T ∨ X ∈ ys_foreign T" c0)
							'(by taut a b c)))
					(named 'ys_to_foreign 'local '((T class) (x y s a i n r h set) (bound c1 c2 c3 c4 c5 c6 set)) (str "x = bln_compile ∧ " (with-z foreign "y") " → pair x y ∈ ys_foreign T")
						(let
							((here (with-z foreign "y"))
								(ends (str "∃ c1 ∃ c2 ∃ c3 ∃ c4 ∃ c5 ∃ c6 (y = pair (sxd_from1 (sxd_cons (pr (yb_bv u40) c2) (sxd_cons (pr (yb_bv u40) c3) (sxd_cons (pr (yb_bv u40) c4) (sxd_cons (pr (yb_bv u40) c5) mz))))) (pair c1 c6) ∧ "
									"(ys_input T c1 c3 c4 c6 ∧ ¬ ys_headed c1 c3 c4))")))
							(list ':steps
								(list 'k0 (str here " → " here) 'Lid)
								(list 'k (str here " → " ends) '(by exi k0 s a i n r h))
								(list 'b (str "ys_is_foreign T x y ↔ x = bln_compile ∧ " ends) 'Lbiid)
								'(d "pair x y ∈ ys_foreign T ↔ ys_is_foreign T x y" ys_foreign_is)
								'(by taut k b d))))
					# each state at `compile`, by whether the input has such a header
					(named 'ys_compile_goes 'local '((L T class) (x y set) (bound s a i n r h c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 set)) (str "pair x y ∈ ys_compiles T → pair x y ∈ " region)
						(let*
							((state (str "pair " words-compile " (pair s h)")) (start (str "pair bln_compile (" state ")")) (U (str "(union_class (ys_D L " run-here ") (ys_N L " run-here "))"))
								(ok "(yb_bits u40 a ∧ (yb_bits u40 i ∧ (yb_bits u40 n ∧ (yb_bits u40 r ∧ (ys_input T s i n h ∧ (ys_headed s i n → ys_given s a i n r))))))")
								(is (str "(y = " state " ∧ " ok ")")) (goal (str "pair x y ∈ " region))
								(both (λ (C) (str "pair x y ∈ " C " ∧ pair x y ∈ ys_traced h → pair x y ∈ inter_class " C " (ys_traced h)"))))
							(list ':steps
								'(d "pair x y ∈ ys_compiles T ↔ ys_front_is_compile T x y" ys_compiles_is)
								(list 'u (str "ys_front_is_compile T x y ↔ x = bln_compile ∧ ∃ s ∃ h ∃ a ∃ i ∃ n ∃ r " is) 'Lbiid)
								(list 'g (str "ys_given s a i n r → " start " ∈ " U) '(!! ys_given_at c1 c2 c3 set_is_set set_is_set))
								(list 't (str "ys_given s a i n r → " start " ∈ ys_traced h")
									(list 'ys_traced_in (set-of-block 'compile) '(yz_set_from1 (yz_set_cons ym_pair_set (yz_set_cons ym_pair_set (yz_set_cons ym_pair_set (yz_set_cons ym_pair_set (ax_mp pZeroNat yn_number)))))) 'set_is_set 'set_is_set '(orrd (La1i mEqId))))
								(list 'e (str "x = bln_compile ∧ y = " state " → pair x y = " start) '(by congr))
								(list 'e1 (str "pair x y = " start " → (pair x y ∈ " U " ↔ " start " ∈ " U ")") '(by congr))
								(list 'e2 (str "pair x y = " start " → (pair x y ∈ ys_traced h ↔ " start " ∈ ys_traced h)") '(by congr))
								(list 'o (str "pair x y ∈ " U " ↔ pair x y ∈ ys_D L " run-here " ∨ pair x y ∈ ys_N L " run-here) '(!! ys_union_at c1 ym_pair_set))
								(list 'b1 (both (str "(ys_D L " run-here ")")) '(ys_in_both ym_pair_set anl anr))
								(list 'b2 (both (str "(ys_N L " run-here ")")) '(ys_in_both ym_pair_set anl anr))
								(list 'w (str given " ∧ pair x y ∈ " D-here " → pair x y ∈ ys_way L T") '(!! ys_way_in c1 c2 c3 c4 c5 c6 c7 ym_pair_set))
								(list 'f (str given " ∧ " traced " → pair x y ∈ ys_begun L T") '(!! ys_to_begun c1 c2 c3 c4 c5 c6 c7 c8 c9))
								(list 'z (str "x = bln_compile ∧ " (with-z foreign "y") " → pair x y ∈ ys_foreign T") '(!! ys_to_foreign c1 c2 c3 c4 c5 c6))
								(list 'r0 (str "pair x y ∈ " region " ↔ (pair x y ∈ ys_front T ∨ pair x y ∈ ys_way L T) ∨ (pair x y ∈ ys_begun L T ∨ pair x y ∈ ys_foreign T)") '(!! ys_region_at c1 ym_pair_set))
								(list 'k (str is " → x = bln_compile → " goal) '(by taut g t e e1 e2 o b1 b2 w f z r0))
								(list 'k1 (str "(∃ s ∃ h ∃ a ∃ i ∃ n ∃ r " is ") → x = bln_compile → " goal) '(!! eex s (!! eex h (!! eex a (!! eex i (!! eex n (!! eex r k)))))))
								'(by taut d u k1))))
					(named 'ys_compiles_in 'local '((L T class) (bound x y s a i n r h c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 set)) (str "union_class (ys_front T) (ys_compiles T) ⊆ " region)
						(list ':steps
							(list 'k0 (str "pair x y ∈ ys_compiles T → pair x y ∈ " region) '(!! ys_compile_goes s a i n r h c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12))
							'(p "yi_pairs (ys_compiles T)" (!! yi_rel_pairs c1 c2))
							(list 'b (str "ys_compiles T ⊆ " region) '(!! ys_pairs_in x y s p k0))
							(list 'c (str "x ∈ ys_compiles T → x ∈ " region) '(ax_mp b sub_mem))
							'(o "x ∈ union_class (ys_front T) (ys_compiles T) ↔ x ∈ ys_front T ∨ x ∈ ys_compiles T" in_union)
							(list 'r0 (str "x ∈ " region " ↔ (x ∈ ys_front T ∨ x ∈ ys_way L T) ∨ (x ∈ ys_begun L T ∨ x ∈ ys_foreign T)") '(!! ys_region_at c1 set_is_set))
							(list 'k (str "x ∈ union_class (ys_front T) (ys_compiles T) → x ∈ " region) '(by taut c o r0))
							'(!! ax_gen x k)))

					# --Never stuck
					(named 'ys_way_ends 'local '((L T class) (s a i n r h set) (bound x y c1 c2 c3 c4 c5 c6 c7 c8 c9 set)) (str given " → union_class " D-here " " N-here " ⊆ " region)
						(list ':steps
							(list 'f (str given " ∧ " traced " → pair x y ∈ ys_begun L T") '(!! ys_to_begun c1 c2 c3 c4 c5 c6 c7 c8 c9))
							(list 'p0 (str "yi_pairs (ys_N L " run-here ")") '(!! yi_rel_pairs c1 c2))
							(list 'p (str "yi_pairs " N-here) '(!! ys_pairs_both c1 x y p0))
							(list 'b (str given " → " N-here " ⊆ ys_begun L T") '(!! ys_pairs_under x y c1 p (exp f)))
							(list 'b1 (str N-here " ⊆ ys_begun L T → x ∈ " N-here " → x ∈ ys_begun L T") 'sub_mem)
							(list 'w (str given " ∧ x ∈ " D-here " → x ∈ ys_way L T") '(!! ys_way_in c1 c2 c3 c4 c5 c6 c7 set_is_set))
							(list 'o (str "x ∈ union_class " D-here " " N-here " ↔ x ∈ " D-here " ∨ x ∈ " N-here) 'in_union)
							(list 'r0 (str "x ∈ " region " ↔ (x ∈ ys_front T ∨ x ∈ ys_way L T) ∨ (x ∈ ys_begun L T ∨ x ∈ ys_foreign T)") '(!! ys_region_at c1 set_is_set))
							(list 'k (str given " → x ∈ union_class " D-here " " N-here " → x ∈ " region) '(by taut b b1 w o r0))
							'(!! iald x k)))
					(named 'ys_exit_2 'local '((bound x set)) "ys_failed ⊆ ys_exits"
						'(:steps (o "x ∈ union_class ys_failed ys_refused ↔ x ∈ ys_failed ∨ x ∈ ys_refused" in_union) (k "x ∈ ys_failed → x ∈ union_class ys_failed ys_refused" (by taut o)) (!! ax_gen x k)))
					(named 'ys_exit_1 'local '((bound x set)) "ys_refused ⊆ ys_exits"
						'(:steps (o "x ∈ union_class ys_failed ys_refused ↔ x ∈ ys_failed ∨ x ∈ ys_refused" in_union) (k "x ∈ ys_refused → x ∈ union_class ys_failed ys_refused" (by taut o)) (!! ax_gen x k)))
					(named 'ys_way_safe 'local '((P L T class) (bound q t y v w s a i n r h x c1 c2 c3 c4 c5 c6 c7 c8 c9 set) (has "blb_has P") (links "yw_links P L ∧ yw_alone L")) (str "yk_safe P L (ys_way L T) " region " ys_exits")
						(let*
							((state "pair q (pair y (pair v w))") (block "pr q (pr (yb_types y) t) ∈ P") (body (str "yi_body P L " region " ys_exits y t v w")) (is (str "(" given " ∧ " state " ∈ " D-here ")")))
							(list ':steps
								(list 'm0 (str "yk_safe P L " D-here " (union_class " D-here " " N-here ") ys_refused") '(ys_trace_safe has links))
								(list 'e (str given " → union_class " D-here " " N-here " ⊆ " region) '(!! ys_way_ends x y c1 c2 c3 c4 c5 c6 c7 c8 c9))
								(list 'm (str D-here " ⊆ " D-here " ∧ (union_class " D-here " " N-here " ⊆ " region " ∧ ys_refused ⊆ ys_exits) → yk_safe P L " D-here " (union_class " D-here " " N-here ") ys_refused → yk_safe P L " D-here " " region " ys_exits") 'yk_safe_more)
								(list 'm1 (str given " → " D-here " ⊆ " D-here " ∧ (union_class " D-here " " N-here " ⊆ " region " ∧ ys_refused ⊆ ys_exits)") '(iand (La1i sub_refl) (iand e (La1i (!! ys_exit_1 x)))))
								(list 'u0 (str "yk_safe P L " D-here " " region " ys_exits → ∀ q ∀ t ∀ y ∀ v ∀ w (" block " ∧ " state " ∈ " D-here " → " body ")") 'Lid)
								(list 'u (str "yk_safe P L " D-here " " region " ys_exits → " block " ∧ " state " ∈ " D-here " → " body)
									'(Lsyl (!! eal w) (Lsyl (!! eal v) (Lsyl (!! eal y) (Lsyl (!! eal t) (Lsyl (!! eal q) u0))))))
								(list 'k (str is " → " block " → " body) '(by taut m0 m m1 u))
								(list 'k1 (str "(" (some (str given " ∧ " state " ∈ " D-here)) ") → " block " → " body) '(!! eex s (!! eex a (!! eex i (!! eex n (!! eex r (!! eex h k)))))))
								(list 'j (str state " ∈ ys_way L T ↔ " (some (str given " ∧ " state " ∈ " D-here))) '(!! ys_way_is x s a i n r h ym_pair_set))
								(list 'z (str block " ∧ " state " ∈ ys_way L T → " body) '(by taut k1 j))
								'(!! ax_gen q (!! ax_gen t (!! ax_gen y (!! ax_gen v (!! ax_gen w z))))))))
					(named 'ys_start_safe0 'local '((P L T class) (bound x y s a i n r h c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 q t v w set) (has "blb_has P") (links "yw_links P L ∧ yw_alone L"))
						(str "yk_safe P L (ys_before L T) " region " ys_exits")
						(list ':steps
							'(one "yw_links P L → (yi_env P ∧ yi_env L) ∧ ∀ c1 ∀ c2 (pr c1 c2 ∈ P → ∃ c3 (yb_bits u40 c3 ∧ pr c1 c3 ∈ L))" Lid)
							'(env "yi_env P" (by taut one links))
							(list 'j (str "union_class (ys_front T) (ys_compiles T) ⊆ " region) '(!! ys_compiles_in x y s a i n r h c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12))
							(list 'f (str "yk_safe P L (ys_front T) " region " ys_exits") '(ax_mp (ys_front_safe has env) (ax_mp (iani sub_refl (iani j (!! ys_exit_2 x))) yk_safe_more)))
							(list 'b (str "yk_safe P L (ys_way L T) " region " ys_exits") '(!! ys_way_safe q t y v w s a i n r h x c1 c2 c3 c4 c5 c6 c7 c8 c9 has links))
							(list 'c (str "yk_safe P L (union_class (ys_front T) (ys_way L T)) " region " ys_exits") '(ax_mp (iani f b) yk_safe_union))
							'c))
					(named 'ys_start_safe 'pub '((P L T class) (has "blb_has P") (links "yw_links P L ∧ yw_alone L")) (str "yk_safe P L (ys_before L T) " region " ys_exits")
						'(:steps (!! ys_start_safe0 x y s a i n r h c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 q t v w has links)))

					# --From the entry block
					(named 'ys_to_compile0 'local '((P L M T class) (bound x y set) (has "blb_has P") (env "yi_env P") (sm "is_set M") (st "is_set T"))
						(str "yi_memory M → " entry " ∈ yk_until P L (union_class (ys_front T) (ys_compiles T)) ys_failed (ys_compiles T)")
						(list ':steps
							(list 'i (str "yi_memory M → " entry " ∈ union_class (ys_front T) (ys_compiles T)") '(!! ys_front_in_start x y sm st (iand Lid (La1i mEqId))))
							'(u "union_class (ys_front T) (ys_compiles T) ⊆ yk_until P L (union_class (ys_front T) (ys_compiles T)) ys_failed (ys_compiles T)" (!! ys_until_from x (ys_front_safe has env)))
							'(Lsyl (ax_mp u sub_mem) i)))
					(named 'ys_to_compile 'pub '((P L M T class) (has "blb_has P") (env "yi_env P") (sm "is_set M") (st "is_set T"))
						(str "yi_memory M → " entry " ∈ yk_until P L (union_class (ys_front T) (ys_compiles T)) ys_failed (ys_compiles T)") '(:steps (!! ys_to_compile0 x y has env sm st)))
					(named 'ys_from_start0 'local '((P L M T class) (bound x y s a i n r h c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 set) (has "blb_has P") (links "yw_links P L ∧ yw_alone L") (sm "is_set M") (st "is_set T"))
						(str "yi_memory M → " entry " ∈ yk_until P L " region " ys_exits (ys_after L T)")
						(list ':steps
							(list 'e (str "yi_memory M → " entry " ∈ union_class (ys_front T) (ys_compiles T)") '(!! ys_front_in_start x y sm st (iand Lid (La1i mEqId))))
							(list 'j (str "union_class (ys_front T) (ys_compiles T) ⊆ " region) '(!! ys_compiles_in x y s a i n r h c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12))
							(list 'u (str region " ⊆ yk_until P L " region " ys_exits (ys_after L T)") '(!! ys_until_from x (ys_start_safe has links)))
							'(Lsyl (ax_mp u sub_mem) (Lsyl (ax_mp j sub_mem) e))))
					(named 'ys_from_start 'pub '((P L M T class) (has "blb_has P") (links "yw_links P L ∧ yw_alone L") (sm "is_set M") (st "is_set T"))
						(str "yi_memory M → " entry " ∈ yk_until P L " region " ys_exits (ys_after L T)")
						'(:steps (!! ys_from_start0 x y s a i n r h c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 has links sm st))))))
		(define mm0 (decls-text F '("start-front.mm0" "start-trace.mm0" "start-way.mm0") "Written by `../tests/safe.sh`: the compiler program from its entry block to the first `next`"))
))
