(define-library (logic relation class)
	(import (owl toplevel)
		(core file)
		(only (logic nat peano logic cong) congr-lemmas)
		(prefix (only (logic relation tactic) F) logic/relation/tactic:))
	(export F)
	(begin
		(define F (unit "logic/relation/class"))
		(import-unit F logic/relation/tactic:F)
		(def F empty_class ((dummy x set)) class #"{x | ¬ x = x}")
		(def F union_class ((A B class) (dummy x set)) class #"{x | x ∈ A ∨ x ∈ B}")
		(def F inter_class ((A B class) (dummy x set)) class #"{x | x ∈ A ∧ x ∈ B}")
		(def F single_class ((A class) (dummy x set)) class #"{x | x = A}")
		(def F adjoin_class ((C A class)) class #"union_class C (single_class A)")
		(def F remove_class ((C A class) (dummy x set)) class #"{x | x ∈ C ∧ ¬ x = A}")
		(def F sub_class ((A B class) (dummy x set)) wff #"∀ x (x ∈ A → x ∈ B)")
		(infixl F sub_class #"⊆" 50)
		(def F proper_sub_class ((A B class)) wff #"A ⊆ B ∧ ¬ B ⊆ A")
		(infixl F proper_sub_class #"⊂" 50)
		(define F
			(congr-lemmas F
				'((union_class 2 #false) (inter_class 2 #false) (single_class 1 #false) (adjoin_class 2 #false) (remove_class 2 #false)
					(sub_class 2 #true) (proper_sub_class 2 #true))))
		# What is in a class that is given by a property, and classes with the same members
		(theorem F in_abs ((bound x set) (a set) (q wff) (p (wff x)) (c #"x = a → (p ↔ q)")) #"a ∈ {x | p} ↔ q"
			'(bitr set_mem (!! sub_at x (Lsyl c (bi2i mSetEq)))))
		(theorem F eq_of_mem ((bound x set) (G wff) (A B class) (h #"G → (x ∈ A ↔ x ∈ B)")) #"G → A = B"
			'(!! iald x (bitr3d (La1i set_mem) (bitrd h (La1i set_mem)))))
		(theorem F pub in_empty ((a set)) #"¬ a ∈ empty_class"
			(proof
				(c #"x = a → (¬ x = x ↔ ¬ a = a)" (by congr))
				(i #"a ∈ empty_class ↔ ¬ a = a" (!! in_abs x c))
				(e #"a = a" mEqId)
				(by taut i e)))
		(theorem F pub in_union ((A B class) (a set)) #"a ∈ union_class A B ↔ a ∈ A ∨ a ∈ B"
			(proof (c #"x = a → (x ∈ A ∨ x ∈ B ↔ a ∈ A ∨ a ∈ B)" (by congr)) (!! in_abs x c)))
		(theorem F pub in_inter ((A B class) (a set)) #"a ∈ inter_class A B ↔ a ∈ A ∧ a ∈ B"
			(proof (c #"x = a → (x ∈ A ∧ x ∈ B ↔ a ∈ A ∧ a ∈ B)" (by congr)) (!! in_abs x c)))
		(theorem F pub in_single ((A class) (a set)) #"a ∈ single_class A ↔ a = A"
			(proof (c #"x = a → (x = A ↔ a = A)" (by congr)) (!! in_abs x c)))
		(theorem F pub in_adjoin ((C A class) (a set)) #"a ∈ adjoin_class C A ↔ a ∈ C ∨ a = A"
			(proof
				(u #"a ∈ adjoin_class C A ↔ a ∈ C ∨ a ∈ single_class A" in_union)
				(s #"a ∈ single_class A ↔ a = A" in_single)
				(by taut u s)))
		(theorem F pub in_remove ((C A class) (a set)) #"a ∈ remove_class C A ↔ a ∈ C ∧ ¬ a = A"
			(proof (c #"x = a → (x ∈ C ∧ ¬ x = A ↔ a ∈ C ∧ ¬ a = A)" (by congr)) (!! in_abs x c)))
		(theorem F pub sub_mem ((A B Q class)) #"A ⊆ B → Q ∈ A → Q ∈ B"
			(proof
				(i #"(A ⊆ B ∧ Q ∈ A) ∧ q = Q → (q ∈ A → q ∈ B)" (by inst (sub_class A B) q))
				(e #"(A ⊆ B ∧ Q ∈ A) ∧ q = Q → (q ∈ A ↔ Q ∈ A)" (by congr))
				(f #"(A ⊆ B ∧ Q ∈ A) ∧ q = Q → (q ∈ B ↔ Q ∈ B)" (by congr))
				(k #"(A ⊆ B ∧ Q ∈ A) ∧ q = Q → Q ∈ B" (by taut i e f))
				(exp (!! opsUse q (Lsyl mem_is_set anr) k))))
		(theorem F pub sub_refl ((A class)) #"A ⊆ A" '(!! ax_gen x Lid))
		(theorem F pub sub_trans ((A B C class)) #"A ⊆ B ∧ B ⊆ C → A ⊆ C"
			(proof
				(i #"A ⊆ B ∧ B ⊆ C → (x ∈ A → x ∈ B)" (by inst (sub_class A B) x))
				(j #"A ⊆ B ∧ B ⊆ C → (x ∈ B → x ∈ C)" (by inst (sub_class B C) x))
				(k #"A ⊆ B ∧ B ⊆ C → (x ∈ A → x ∈ C)" (by taut i j))
				(!! iald x k)))
		(theorem F pub sub_antisym ((A B class)) #"A ⊆ B ∧ B ⊆ A → A = B"
			(proof
				(i #"A ⊆ B ∧ B ⊆ A → (x ∈ A → x ∈ B)" (by inst (sub_class A B) x))
				(j #"A ⊆ B ∧ B ⊆ A → (x ∈ B → x ∈ A)" (by inst (sub_class B A) x))
				(k #"A ⊆ B ∧ B ⊆ A → (x ∈ A ↔ x ∈ B)" (by taut i j))
				(!! eq_of_mem x k)))
		(theorem F pub sub_of_eq ((A B class)) #"A = B → A ⊆ B"
			(proof
				(e #"A = B → (x ∈ A ↔ x ∈ B)" (by congr))
				(k #"A = B → (x ∈ A → x ∈ B)" (by taut e))
				(!! iald x k)))
		(theorem F pub empty_sub ((A class)) #"empty_class ⊆ A"
			(proof
				(n #"¬ x ∈ empty_class" in_empty)
				(k #"x ∈ empty_class → x ∈ A" (by taut n))
				(!! ax_gen x k)))
		(theorem F pub sub_empty ((A class)) #"A ⊆ empty_class → A = empty_class" '(Lsyl sub_antisym (iand Lid (La1i empty_sub))))
		(theorem F pub sub_union_left ((A B class)) #"A ⊆ union_class A B"
			(proof (u #"x ∈ union_class A B ↔ x ∈ A ∨ x ∈ B" in_union) (k #"x ∈ A → x ∈ union_class A B" (by taut u)) (!! ax_gen x k)))
		(theorem F pub sub_union_right ((A B class)) #"B ⊆ union_class A B"
			(proof (u #"x ∈ union_class A B ↔ x ∈ A ∨ x ∈ B" in_union) (k #"x ∈ B → x ∈ union_class A B" (by taut u)) (!! ax_gen x k)))
		(theorem F pub union_sub ((A B C class)) #"A ⊆ C ∧ B ⊆ C → union_class A B ⊆ C"
			(proof
				(i #"A ⊆ C ∧ B ⊆ C → (x ∈ A → x ∈ C)" (by inst (sub_class A C) x))
				(j #"A ⊆ C ∧ B ⊆ C → (x ∈ B → x ∈ C)" (by inst (sub_class B C) x))
				(u #"x ∈ union_class A B ↔ x ∈ A ∨ x ∈ B" in_union)
				(k #"A ⊆ C ∧ B ⊆ C → (x ∈ union_class A B → x ∈ C)" (by taut i j u))
				(!! iald x k)))
		(theorem F pub inter_sub_left ((A B class)) #"inter_class A B ⊆ A"
			(proof (u #"x ∈ inter_class A B ↔ x ∈ A ∧ x ∈ B" in_inter) (k #"x ∈ inter_class A B → x ∈ A" (by taut u)) (!! ax_gen x k)))
		(theorem F pub inter_sub_right ((A B class)) #"inter_class A B ⊆ B"
			(proof (u #"x ∈ inter_class A B ↔ x ∈ A ∧ x ∈ B" in_inter) (k #"x ∈ inter_class A B → x ∈ B" (by taut u)) (!! ax_gen x k)))
		(theorem F pub sub_inter ((A B C class)) #"C ⊆ A ∧ C ⊆ B → C ⊆ inter_class A B"
			(proof
				(i #"C ⊆ A ∧ C ⊆ B → (x ∈ C → x ∈ A)" (by inst (sub_class C A) x))
				(j #"C ⊆ A ∧ C ⊆ B → (x ∈ C → x ∈ B)" (by inst (sub_class C B) x))
				(u #"x ∈ inter_class A B ↔ x ∈ A ∧ x ∈ B" in_inter)
				(k #"C ⊆ A ∧ C ⊆ B → (x ∈ C → x ∈ inter_class A B)" (by taut i j u))
				(!! iald x k)))
		(theorem F pub inter_of_sub ((A B class)) #"A ⊆ B → inter_class B A = A"
			(proof
				(i #"A ⊆ B → (x ∈ A → x ∈ B)" (by inst (sub_class A B) x))
				(u #"x ∈ inter_class B A ↔ x ∈ B ∧ x ∈ A" in_inter)
				(k #"A ⊆ B → (x ∈ inter_class B A ↔ x ∈ A)" (by taut i u))
				(!! eq_of_mem x k)))
		(theorem F pub sub_adjoin ((C A class)) #"C ⊆ adjoin_class C A"
			(proof (u #"x ∈ adjoin_class C A ↔ x ∈ C ∨ x = A" in_adjoin) (k #"x ∈ C → x ∈ adjoin_class C A" (by taut u)) (!! ax_gen x k)))
		(theorem F pub remove_sub ((C A class)) #"remove_class C A ⊆ C"
			(proof (u #"x ∈ remove_class C A ↔ x ∈ C ∧ ¬ x = A" in_remove) (k #"x ∈ remove_class C A → x ∈ C" (by taut u)) (!! ax_gen x k)))
		# Taking a member out and putting it back, and the other way round
		(theorem F pub adjoin_remove ((C class) (a set)) #"a ∈ C → adjoin_class (remove_class C a) a = C"
			(proof
				(u #"x ∈ adjoin_class (remove_class C a) a ↔ x ∈ remove_class C a ∨ x = a" in_adjoin)
				(v #"x ∈ remove_class C a ↔ x ∈ C ∧ ¬ x = a" in_remove)
				(e #"x = a → (x ∈ C ↔ a ∈ C)" (by congr))
				(k #"a ∈ C → (x ∈ adjoin_class (remove_class C a) a ↔ x ∈ C)" (by taut u v e))
				(!! eq_of_mem x k)))
		(theorem F pub remove_adjoin ((C class) (a set)) #"¬ a ∈ C → remove_class (adjoin_class C a) a = C"
			(proof
				(u #"x ∈ remove_class (adjoin_class C a) a ↔ x ∈ adjoin_class C a ∧ ¬ x = a" in_remove)
				(v #"x ∈ adjoin_class C a ↔ x ∈ C ∨ x = a" in_adjoin)
				(e #"x = a → (x ∈ C ↔ a ∈ C)" (by congr))
				(k #"¬ a ∈ C → (x ∈ remove_class (adjoin_class C a) a ↔ x ∈ C)" (by taut u v e))
				(!! eq_of_mem x k)))
		(theorem F pub adjoin_member ((C class) (a set)) #"a ∈ C → adjoin_class C a = C"
			(proof
				(v #"x ∈ adjoin_class C a ↔ x ∈ C ∨ x = a" in_adjoin)
				(e #"x = a → (x ∈ C ↔ a ∈ C)" (by congr))
				(k #"a ∈ C → (x ∈ adjoin_class C a ↔ x ∈ C)" (by taut v e))
				(!! eq_of_mem x k)))
		(theorem F pub proper_sub_irrefl ((A class)) #"¬ A ⊂ A" (proof (u #"A ⊂ A ↔ A ⊆ A ∧ ¬ A ⊆ A" Lbiid) (by taut u)))
		(theorem F pub proper_sub_witness ((A B class) (bound x set)) #"A ⊂ B → ∃ x (x ∈ B ∧ ¬ x ∈ A)"
			(proof
				(t #"¬ (x ∈ B → x ∈ A) → x ∈ B ∧ ¬ x ∈ A" (by taut))
				(n #"¬ B ⊆ A → ∃ x ¬ (x ∈ B → x ∈ A)" (bi2i (!! exnal x)))
				(Lsyl (!! eximi x t) (Lsyl n anr))))
		# A part of a set is a set, and so is a set with 1 more member
		(theorem F pub sub_is_set ((A B class)) #"is_set B → A ⊆ B → is_set A"
			(proof
				(s #"∃ y ∀ z (z ∈_set y ↔ z ∈_set b ∧ z ∈ A)" (!! separate y z))
				(h #"(((is_set B ∧ A ⊆ B) ∧ b = B) ∧ ∀ z (z ∈_set y ↔ z ∈_set b ∧ z ∈ A)) → ∀ z (z ∈_set y ↔ z ∈_set b ∧ z ∈ A)" anr)
				(i #"(((is_set B ∧ A ⊆ B) ∧ b = B) ∧ ∀ z (z ∈_set y ↔ z ∈_set b ∧ z ∈ A)) → (w ∈_set y ↔ w ∈_set b ∧ w ∈ A)" (by inst h w))
				(j #"(((is_set B ∧ A ⊆ B) ∧ b = B) ∧ ∀ z (z ∈_set y ↔ z ∈_set b ∧ z ∈ A)) → (w ∈ A → w ∈ B)" (by inst (sub_class A B) w))
				(e #"(((is_set B ∧ A ⊆ B) ∧ b = B) ∧ ∀ z (z ∈_set y ↔ z ∈_set b ∧ z ∈ A)) → (w ∈ b ↔ w ∈ B)" (by congr))
				(m1 #"w ∈ y ↔ w ∈_set y" (bitr set_mem mMember))
				(m2 #"w ∈ b ↔ w ∈_set b" (bitr set_mem mMember))
				(k #"(((is_set B ∧ A ⊆ B) ∧ b = B) ∧ ∀ z (z ∈_set y ↔ z ∈_set b ∧ z ∈ A)) → (w ∈ y ↔ w ∈ A)" (by taut i j e m1 m2))
				(q #"(((is_set B ∧ A ⊆ B) ∧ b = B) ∧ ∀ z (z ∈_set y ↔ z ∈_set b ∧ z ∈ A)) → y = A" (!! eq_of_mem w k))
				(r #"(((is_set B ∧ A ⊆ B) ∧ b = B) ∧ ∀ z (z ∈_set y ↔ z ∈_set b ∧ z ∈ A)) → is_set A" (Lsyl (!! iex y) q))
				(exp (!! opsUse b anl (!! opsUse y (La1i s) r)))))
		(theorem F pub empty_is_set () #"is_set empty_class"
			(proof
				(n #"¬ i ∈ empty_class" in_empty)
				(o #"zEmpty z → ¬ i ∈_set z" (!! eal i))
				(m #"i ∈ z ↔ i ∈_set z" (bitr set_mem mMember))
				(k #"zEmpty z → (i ∈ z ↔ i ∈ empty_class)" (by taut n o m))
				(q #"zEmpty z → z = empty_class" (!! eq_of_mem i k))
				(ax_mp (!! emptySet z) (!! eex z (Lsyl (!! iex z) q)))))
		(theorem F pub adjoin_is_set ((C class) (a set)) #"is_set C → is_set (adjoin_class C a)"
			(proof
				(s #"(is_set C ∧ c = C) ∧ zInsert c a b → (i ∈_set b ↔ i ∈_set c ∨ i =s a)" (Lsyl insertAt anr))
				(u #"i ∈ adjoin_class C a ↔ i ∈ C ∨ i = a" in_adjoin)
				(e #"(is_set C ∧ c = C) ∧ zInsert c a b → (i ∈ c ↔ i ∈ C)" (by congr))
				(m1 #"i ∈ b ↔ i ∈_set b" (bitr set_mem mMember))
				(m2 #"i ∈ c ↔ i ∈_set c" (bitr set_mem mMember))
				(m3 #"i = a ↔ i =s a" mSetEq)
				(k #"(is_set C ∧ c = C) ∧ zInsert c a b → (i ∈ b ↔ i ∈ adjoin_class C a)" (by taut s u e m1 m2 m3))
				(q #"(is_set C ∧ c = C) ∧ zInsert c a b → b = adjoin_class C a" (!! eq_of_mem i k))
				(!! opsUse c Lid (!! opsUse b (La1i insertExists) (Lsyl (!! iex b) q)))))
		(theorem F pub sub_adjoin_absent ((A C class) (a set)) #"A ⊆ adjoin_class C a ∧ ¬ a ∈ A → A ⊆ C"
			(proof
				(h #"A ⊆ adjoin_class C a ∧ ¬ a ∈ A → A ⊆ adjoin_class C a" anl)
				(j #"A ⊆ adjoin_class C a ∧ ¬ a ∈ A → (x ∈ A → x ∈ adjoin_class C a)" (by inst h x))
				(i #"x ∈ adjoin_class C a ↔ x ∈ C ∨ x = a" in_adjoin)
				(s #"x = a → (x ∈ A ↔ a ∈ A)" (by subst))
				(k #"A ⊆ adjoin_class C a ∧ ¬ a ∈ A → (x ∈ A → x ∈ C)" (by taut j i s))
				(!! iald x k)))
		(theorem F pub remove_sub_of ((A C E class)) #"A ⊆ adjoin_class C E → remove_class A E ⊆ C"
			(proof
				(h #"A ⊆ adjoin_class C E → A ⊆ adjoin_class C E" Lid)
				(j #"A ⊆ adjoin_class C E → (x ∈ A → x ∈ adjoin_class C E)" (by inst h x))
				(i #"x ∈ adjoin_class C E ↔ x ∈ C ∨ x = E" in_adjoin)
				(r #"x ∈ remove_class A E ↔ x ∈ A ∧ ¬ x = E" in_remove)
				(k #"A ⊆ adjoin_class C E → (x ∈ remove_class A E → x ∈ C)" (by taut j i r))
				(!! iald x k)))
		(theorem F pub adjoin_mono ((A B E class)) #"A ⊆ B → adjoin_class A E ⊆ adjoin_class B E"
			(proof
				(h #"A ⊆ B → A ⊆ B" Lid)
				(j #"A ⊆ B → (x ∈ A → x ∈ B)" (by inst h x))
				(i1 #"x ∈ adjoin_class A E ↔ x ∈ A ∨ x = E" in_adjoin)
				(i2 #"x ∈ adjoin_class B E ↔ x ∈ B ∨ x = E" in_adjoin)
				(k #"A ⊆ B → (x ∈ adjoin_class A E → x ∈ adjoin_class B E)" (by taut j i1 i2))
				(!! iald x k)))
		# `A ∈ {x | p}` for a class `A`, from what `p` is at `A` and at a set `z`
		(theorem F in_abs_class ((bound x z set) (A class) (p (wff x)) (pz (wff z)) (q wff) (hz #"x = z → (p ↔ pz)") (h #"x = A → (p ↔ q)"))
			#"A ∈ {x | p} ↔ is_set A ∧ q"
			(proof
				(iz #"z ∈ {x | p} ↔ pz" (!! in_abs x hz))
				(t #"x = z → z = A → x = A" Teqtr)
				(k #"z = A ∧ x = z → (pz ↔ q)" (by taut t hz h))
				(k2 #"z = A → (pz ↔ q)" (!! opsUse x (La1i set_is_set) k))
				(m #"z = A → (z ∈ {x | p} ↔ A ∈ {x | p})" mem_congr)
				(f1 #"z = A → (A ∈ {x | p} → q)" (by taut iz k2 m))
				(f2 #"z = A → (q → A ∈ {x | p})" (by taut iz k2 m))
				(g1 #"∃ z z = A → (A ∈ {x | p} → q)" (!! eex z f1))
				(g2 #"∃ z z = A → (q → A ∈ {x | p})" (!! eex z f2))
				(s #"A ∈ {x | p} → is_set A" mem_is_set)
				(u #"is_set A ↔ ∃ z z = A" Lbiid)
				(by taut g1 g2 s u)))))
