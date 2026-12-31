# The finished files that the memory still allows, and how steps make them fewer
(define-library (backend baseline proof labels-file)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend baseline proof regs-adds) rule stated-as)
		(only (backend baseline proof labels-state) at-site)
		(prefix (only (backend baseline proof labels-state) F)backend/baseline/proof/labels-state:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/labels-file"))
		(import-unit F backend/baseline/proof/labels-state:F)
		(define cat string-append)
		(define site "pair p (pair l k)")
		(define this "pair I (pair L K)")
		(define added "(adjoin_class S (pair I (pair L K)))")
		(define without "(remove_class S (pair I (pair L K)))")
		(define inside "(pNat a ∧ (¬ paLT a O ∧ paLT a P))")

		(def F ll_holes ((S class) (dummy a p l k set)) class "{a | ∃ p ∃ l ∃ k (pair p (pair l k) ∈ S ∧ a ∈ ym_window p u4)}")
		(def F ll_value ((B V P F class)) class "yw_trunc u40 u20 (ws_if (F = u1) (yw_sub u40 V (yw_add u40 (yw_add u40 P B) u4)) V)")
		(def F ll_filled ((U B Z T I L K class) (dummy v set)) wff "paLT L Z → ∃ v (pair L v ∈ T ∧ yw_low U I u4 (ll_value B v I K))")
		(def F ll_fits ((M O P B C Z S U T class) (dummy a b p l k v set)) wff
			"∀ a ∀ b ((pNat a ∧ (¬ paLT a O ∧ paLT a P)) ∧ ¬ a ∈ ll_holes S → (pr a b ∈ U ↔ pr a b ∈ M)) ∧ (∀ p ∀ l ∀ k (pair p (pair l k) ∈ S → ll_filled U B Z T p l k) ∧ ∀ l ∀ v ((pNat l ∧ paLT l Z) ∧ ll_set (ll_entry M C l) v → pair l v ∈ T))")
		(def F ll_less ((N R V M P S O B C Z class) (dummy u t set)) wff "∀ u ∀ t (ll_fits N O R B C Z V u t → ll_fits M O P B C Z S u t)")

		# --Out of the quantifiers
		(theorem F ll_fits_octet_1 ((M O P B C Z S U T class) (a b set) (bound x y p l k v set)) "ll_fits M O P B C Z S U T → (pNat a ∧ (¬ paLT a O ∧ paLT a P)) ∧ ¬ a ∈ ll_holes S → (pr a b ∈ U ↔ pr a b ∈ M)"
			(proof
				(d "ll_fits M O P B C Z S U T → ∀ x ∀ y ((pNat x ∧ (¬ paLT x O ∧ paLT x P)) ∧ ¬ x ∈ ll_holes S → (pr x y ∈ U ↔ pr x y ∈ M)) ∧ (∀ p ∀ l ∀ k (pair p (pair l k) ∈ S → ll_filled U B Z T p l k) ∧ ∀ l ∀ v ((pNat l ∧ paLT l Z) ∧ ll_set (ll_entry M C l) v → pair l v ∈ T))" Lid)
				(e "ll_fits M O P B C Z S U T → ∀ x ∀ y ((pNat x ∧ (¬ paLT x O ∧ paLT x P)) ∧ ¬ x ∈ ll_holes S → (pr x y ∈ U ↔ pr x y ∈ M))" (yz_left d))
				(by inst e a b)))
		(theorem F ll_fits_octet ((M O P B C Z S U T class) (a b set)) "ll_fits M O P B C Z S U T → (pNat a ∧ (¬ paLT a O ∧ paLT a P)) ∧ ¬ a ∈ ll_holes S → (pr a b ∈ U ↔ pr a b ∈ M)" '(!! ll_fits_octet_1 x y p l k v))
		(theorem F ll_fits_site_1 ((M O P B C Z S U T class) (p l k set) (bound a b x y z v set)) "ll_fits M O P B C Z S U T → pair p (pair l k) ∈ S → ll_filled U B Z T p l k"
			(proof
				(d "ll_fits M O P B C Z S U T → ∀ a ∀ b ((pNat a ∧ (¬ paLT a O ∧ paLT a P)) ∧ ¬ a ∈ ll_holes S → (pr a b ∈ U ↔ pr a b ∈ M)) ∧ (∀ x ∀ y ∀ z (pair x (pair y z) ∈ S → ll_filled U B Z T x y z) ∧ ∀ y ∀ v ((pNat y ∧ paLT y Z) ∧ ll_set (ll_entry M C y) v → pair y v ∈ T))" Lid)
				(e "ll_fits M O P B C Z S U T → ∀ x ∀ y ∀ z (pair x (pair y z) ∈ S → ll_filled U B Z T x y z)" (yz_left (yz_right d)))
				(by inst e p l k)))
		(theorem F ll_fits_site ((M O P B C Z S U T class) (p l k set)) "ll_fits M O P B C Z S U T → pair p (pair l k) ∈ S → ll_filled U B Z T p l k" '(!! ll_fits_site_1 a b x y z v))
		(theorem F ll_fits_label_1 ((M O P B C Z S U T class) (l v set) (bound a b x y z w set)) "ll_fits M O P B C Z S U T → (pNat l ∧ paLT l Z) ∧ ll_set (ll_entry M C l) v → pair l v ∈ T"
			(proof
				(d "ll_fits M O P B C Z S U T → ∀ a ∀ b ((pNat a ∧ (¬ paLT a O ∧ paLT a P)) ∧ ¬ a ∈ ll_holes S → (pr a b ∈ U ↔ pr a b ∈ M)) ∧ (∀ x ∀ y ∀ z (pair x (pair y z) ∈ S → ll_filled U B Z T x y z) ∧ ∀ y ∀ w ((pNat y ∧ paLT y Z) ∧ ll_set (ll_entry M C y) w → pair y w ∈ T))" Lid)
				(e "ll_fits M O P B C Z S U T → ∀ y ∀ w ((pNat y ∧ paLT y Z) ∧ ll_set (ll_entry M C y) w → pair y w ∈ T)" (yz_right (yz_right d)))
				(by inst e l v)))
		(theorem F ll_fits_label ((M O P B C Z S U T class) (l v set)) "ll_fits M O P B C Z S U T → (pNat l ∧ paLT l Z) ∧ ll_set (ll_entry M C l) v → pair l v ∈ T" '(!! ll_fits_label_1 a b x y z w))

		# --Out of what fits after a step, what fits before it
		(theorem F ll_less_grown ((P R class) (a set)) "((pNat a ∧ pNat P) ∧ pNat R) ∧ (¬ paLT R P ∧ paLT a P) → paLT a R" (proof (by lia :cert ((1 1) (0 1)))))
		(rule F ll_fits_back ((Q wff) (M N O P R B C Z S V U T class) (bound a b p l k v set) (n "Q → pNat P ∧ pNat R") (le "Q → ¬ paLT R P") (h "Q → ll_fits N O R B C Z V U T")
				(i ,(cat "(Q ∧ " inside ") ∧ ¬ a ∈ ll_holes S → ¬ a ∈ ll_holes V ∧ (pr a b ∈ N ↔ pr a b ∈ M)"))
				(j ,(cat "Q → " site " ∈ S → " site " ∈ V ∨ ll_filled U B Z T p l k"))
				(e "Q → (pNat l ∧ paLT l Z) ∧ ll_set (ll_entry M C l) v → ll_set (ll_entry N C l) v ∨ pair l v ∈ T")) "Q → ll_fits M O P B C Z S U T"
			`(:steps
				(lt "((pNat a ∧ pNat P) ∧ pNat R) ∧ (¬ paLT R P ∧ paLT a P) → paLT a R" ll_less_grown)
				(a1 "ll_fits N O R B C Z V U T → (pNat a ∧ (¬ paLT a O ∧ paLT a R)) ∧ ¬ a ∈ ll_holes V → (pr a b ∈ U ↔ pr a b ∈ N)" ll_fits_octet)
				(a2 ,(cat "Q → " inside " ∧ ¬ a ∈ ll_holes S → (pr a b ∈ U ↔ pr a b ∈ M)") (by taut n le h lt a1 i))
				(a3 ,(cat "Q → ∀ a ∀ b (" inside " ∧ ¬ a ∈ ll_holes S → (pr a b ∈ U ↔ pr a b ∈ M))") (!! iald a (!! iald b a2)))
				(b1 "ll_fits N O R B C Z V U T → pair p (pair l k) ∈ V → ll_filled U B Z T p l k" ll_fits_site)
				(b2 "Q → pair p (pair l k) ∈ S → ll_filled U B Z T p l k" (by taut h b1 j))
				(b3 "Q → ∀ p ∀ l ∀ k (pair p (pair l k) ∈ S → ll_filled U B Z T p l k)" (!! iald p (!! iald l (!! iald k b2))))
				(c1 "ll_fits N O R B C Z V U T → (pNat l ∧ paLT l Z) ∧ ll_set (ll_entry N C l) v → pair l v ∈ T" ll_fits_label)
				(c2 "Q → (pNat l ∧ paLT l Z) ∧ ll_set (ll_entry M C l) v → pair l v ∈ T" (by taut h c1 e))
				(c3 "Q → ∀ l ∀ v ((pNat l ∧ paLT l Z) ∧ ll_set (ll_entry M C l) v → pair l v ∈ T)" (!! iald l (!! iald v c2)))
				(iand a3 (iand b3 c3))))

		# --Files that fit, from state to state
		(theorem F ll_less_at_1 ((N R V M P S O B C Z class) (u t set) (bound x y set)) "ll_less N R V M P S O B C Z → ll_fits N O R B C Z V u t → ll_fits M O P B C Z S u t"
			(proof (d "ll_less N R V M P S O B C Z → ∀ x ∀ y (ll_fits N O R B C Z V x y → ll_fits M O P B C Z S x y)" Lid) (by inst d u t)))
		(theorem F ll_less_at ((N R V M P S O B C Z class) (u t set)) "ll_less N R V M P S O B C Z → ll_fits N O R B C Z V u t → ll_fits M O P B C Z S u t" '(!! ll_less_at_1 x y))
		(theorem F ll_less_of ((Q wff) (N R V M P S O B C Z class) (bound u t set) (h "Q → ll_fits N O R B C Z V u t → ll_fits M O P B C Z S u t")) "Q → ll_less N R V M P S O B C Z"
			(proof (a "Q → ∀ u ∀ t (ll_fits N O R B C Z V u t → ll_fits M O P B C Z S u t)" (!! iald u (!! iald t h))) a))
		(theorem F ll_less_same_1 ((Q wff) (M P S O B C Z class) (bound u t set)) "Q → ll_less M P S M P S O B C Z"
			(proof (a "ll_fits M O P B C Z S u t → ll_fits M O P B C Z S u t" Lid) (b "Q → ll_fits M O P B C Z S u t → ll_fits M O P B C Z S u t" (La1i a)) (!! ll_less_of u t b)))
		(theorem F ll_less_same ((Q wff) (M P S O B C Z class)) "Q → ll_less M P S M P S O B C Z" '(!! ll_less_same_1 u t))
		(theorem F ll_less_then_1 ((Q wff) (N R V M P S K I J O B C Z class) (bound u t set) (h "Q → ll_less N R V M P S O B C Z") (g "Q → ll_less K I J N R V O B C Z")) "Q → ll_less K I J M P S O B C Z"
			(proof
				(a "ll_less N R V M P S O B C Z → ll_fits N O R B C Z V u t → ll_fits M O P B C Z S u t" ll_less_at)
				(b "ll_less K I J N R V O B C Z → ll_fits K O I B C Z J u t → ll_fits N O R B C Z V u t" ll_less_at)
				(c "Q → ll_fits K O I B C Z J u t → ll_fits M O P B C Z S u t" (by taut h g a b))
				(!! ll_less_of u t c)))
		(theorem F ll_less_then ((Q wff) (N R V M P S K I J O B C Z class) (h "Q → ll_less N R V M P S O B C Z") (g "Q → ll_less K I J N R V O B C Z")) "Q → ll_less K I J M P S O B C Z" '(!! ll_less_then_1 u t h g))

		# --An entry that links has no address
		(theorem F ll_odd_1 ((O E V q class)) "((pNat V ∧ pNat O) ∧ pNat q) ∧ (E = pAdd (pAdd V V) u1 ∧ ¬ paLT (pAdd V O) q) → ¬ pAdd E (pAdd O O) = pAdd q q" (proof (by lia :cert (gt ((1 2) (0 -1))))))
		(theorem F ll_odd_2 ((O E V q class)) "((pNat V ∧ pNat O) ∧ pNat q) ∧ (E = pAdd (pAdd V V) u1 ∧ paLT (pAdd V O) q) → ¬ pAdd E (pAdd O O) = pAdd q q" (proof (by lia :cert (lt ((1 2) (0 1))))))
		(theorem F ll_odd_0 ((E V class)) "pNat V ∧ E = pAdd (pAdd V V) u1 → ¬ E = mz" (proof (by lia :cert (gt ((0 -1))))))
		(theorem F ll_set_link_1 ((O R E V class) (bound q r set)) "pNat O ∧ ll_set E V → ¬ ll_link O R E"
			(proof
				(o "ll_link O R E → (E = mz ∧ ∀ r ¬ r ∈ R) ∨ ∃ q (ll_top R q ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd q q))" Lid)
				(s "ll_set E V → pNat V ∧ E = pAdd (pAdd V V) u1" Lid)
				(t "ll_top R q → pNat q ∧ q ∈ R" ll_top_in)
				(a "((pNat V ∧ pNat O) ∧ pNat q) ∧ (E = pAdd (pAdd V V) u1 ∧ ¬ paLT (pAdd V O) q) → ¬ pAdd E (pAdd O O) = pAdd q q" ll_odd_1)
				(b "((pNat V ∧ pNat O) ∧ pNat q) ∧ (E = pAdd (pAdd V V) u1 ∧ paLT (pAdd V O) q) → ¬ pAdd E (pAdd O O) = pAdd q q" ll_odd_2)
				(z "pNat V ∧ E = pAdd (pAdd V V) u1 → ¬ E = mz" ll_odd_0)
				(c "ll_top R q ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd q q) → ¬ (pNat O ∧ ll_set E V)" (by taut s t a b))
				(d "(∃ q (ll_top R q ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd q q))) → ¬ (pNat O ∧ ll_set E V)" (!! eex q c))
				(by taut o s z d)))
		(theorem F ll_set_link ((O R E V class)) "pNat O ∧ ll_set E V → ¬ ll_link O R E" '(!! ll_set_link_1 q r))

		# --Octets of sites
		(define in-hole (cat "(" site " ∈ S ∧ a ∈ ym_window p u4)"))
		(rule F ll_holes_at ((S class) (a set) (bound p l k set)) (cat "a ∈ ll_holes S ↔ ∃ p ∃ l ∃ k " in-hole) '(:steps (by member)))
		(rule F ll_hole_1 ((S class) (a q m j set) (bound p l k set)) "pair q (pair m j) ∈ S ∧ seq_win q u4 a → a ∈ ll_holes S"
			`(:steps
				(d ,(cat "a ∈ ll_holes S ↔ ∃ p ∃ l ∃ k " in-hole) ll_holes_at)
				(w "a ∈ ym_window q u4 ↔ seq_win q u4 a" ya_in_window)
				(i "pair q (pair m j) ∈ S ∧ seq_win q u4 a → pair q (pair m j) ∈ S ∧ a ∈ ym_window q u4" (by taut w))
				(e1 "pair q (pair m j) ∈ S ∧ seq_win q u4 a → ∃ k (pair q (pair m k) ∈ S ∧ a ∈ ym_window q u4)" (by exi i j))
				(e2 "pair q (pair m j) ∈ S ∧ seq_win q u4 a → ∃ l ∃ k (pair q (pair l k) ∈ S ∧ a ∈ ym_window q u4)" (by exi e1 m))
				(e3 ,(cat "pair q (pair m j) ∈ S ∧ seq_win q u4 a → ∃ p ∃ l ∃ k " in-hole) (by exi e2 q))
				(by taut d e3)))
		(rule F ll_hole ((S class) (a p l k set)) (cat site " ∈ S ∧ seq_win p u4 a → a ∈ ll_holes S") '(!! ll_hole_1 x y z))
		# with a site that is no variable
		(rule F ll_hole_of_1 ((S I L K class) (a set) (bound p l k set)) (cat "is_set I ∧ (is_set L ∧ is_set K) → " this " ∈ S ∧ seq_win I u4 a → a ∈ ll_holes S")
			(at-site (cat site " ∈ S ∧ seq_win p u4 a → a ∈ ll_holes S") (cat this " ∈ S ∧ seq_win I u4 a → a ∈ ll_holes S") 'll_hole))
		(rule F ll_hole_of ((S I L K class) (a set)) (cat "is_set I ∧ (is_set L ∧ is_set K) → " this " ∈ S ∧ seq_win I u4 a → a ∈ ll_holes S") '(!! ll_hole_of_1 p l k))
		# what holds of an octet if it holds with a site around it
		(rule F ll_holes_use ((Q R wff) (S class) (a set) (bound p l k set) (h ,(cat site " ∈ S ∧ seq_win p u4 a → Q → R"))) "Q → a ∈ ll_holes S → R"
			`(:steps
				(m ,(cat "a ∈ ll_holes S ↔ ∃ p ∃ l ∃ k " in-hole) ll_holes_at)
				(w "a ∈ ym_window p u4 ↔ seq_win p u4 a" ya_in_window)
				(e1 ,(cat in-hole " → Q → R") (by taut w h))
				(e2 ,(cat "(∃ k " in-hole ") → Q → R") (!! eex k e1))
				(e3 ,(cat "(∃ l ∃ k " in-hole ") → Q → R") (!! eex l e2))
				(e4 ,(cat "(∃ p ∃ l ∃ k " in-hole ") → Q → R") (!! eex p e3))
				(by taut m e4)))
		(rule F ll_low_octets ((Q wff) (U N I X class) (bound a b j i set) (n "Q → pNat I") (h "Q → seq_win I u4 a → (pr a b ∈ U ↔ pr a b ∈ N)") (w "Q → yw_low N I u4 X")) "Q → yw_low U I u4 X"
			`(:steps
				(e0 "a = pAdd I j → pAdd I j = a" Teqcom)
				(e1 "word_below u4 j ∧ a = pAdd I j → word_below u4 j ∧ pAdd I j = a" (by taut e0))
				(e2 "word_below u4 j ∧ a = pAdd I j → ∃ i (word_below u4 i ∧ pAdd I i = a)" (by exi e1 j))
				(e3 "word_below u4 j ∧ a = pAdd I j → seq_win I u4 a" e2)
				(c "a = pAdd I j → ((pr a b ∈ U ↔ pr a b ∈ N) ↔ (pr (pAdd I j) b ∈ U ↔ pr (pAdd I j) b ∈ N))" (by congr))
				(v0 "a = pAdd I j → Q → word_below u4 j → (pr (pAdd I j) b ∈ U ↔ pr (pAdd I j) b ∈ N)" (by taut e3 c h))
				(v "is_set (pAdd I j) → Q → word_below u4 j → (pr (pAdd I j) b ∈ U ↔ pr (pAdd I j) b ∈ N)" (!! yi_val0 a v0))
				(s1 "pNat (pAdd I j) → is_set (pAdd I j)" yn_number) (s2 "pNat I → pNat j → pNat (pAdd I j)" pAddNat) (s3 "word_below u4 j → pNat j" (word_belowNat Lid))
				(l "yw_low N I u4 X → word_below u4 j → (pr (pAdd I j) b ∈ N ↔ pr j b ∈ mem_raw_le u8 X)" yw_low_at)
				(g "Q → word_below u4 j → (pr (pAdd I j) b ∈ U ↔ pr j b ∈ mem_raw_le u8 X)" (by taut n w v s1 s2 s3 l))
				(!! yw_low_of j b n g)))
		(theorem F ll_win_from_1 ((I class) (a j set)) "(pNat I ∧ pNat j) ∧ pAdd I j = a → ¬ paLT a I" (proof (by lia :cert ((0 1)))))
		(theorem F ll_win_from_2 ((I class) (a set) (bound j set)) "seq_win I u4 a → pNat I → ¬ paLT a I"
			(proof
				(b "word_below u4 j → pNat j" (word_belowNat Lid)) (l "(pNat I ∧ pNat j) ∧ pAdd I j = a → ¬ paLT a I" ll_win_from_1)
				(k1 "word_below u4 j ∧ pAdd I j = a → pNat I → ¬ paLT a I" (by taut b l))
				(k2 "(∃ j (word_below u4 j ∧ pAdd I j = a)) → pNat I → ¬ paLT a I" (!! eex j k1))
				k2))
		(theorem F ll_win_from ((I class) (a set)) "seq_win I u4 a → pNat I → ¬ paLT a I" '(!! ll_win_from_2 j))

		# --The steps
		(define entries "Q → (pNat l ∧ paLT l Z) ∧ ll_set (ll_entry M C l) v → ll_set (ll_entry N C l) v ∨ pair l v ∈ T")
		(define elsewhere "Q → pNat a ∧ (¬ paLT a O ∧ paLT a P) → ¬ a ∈ W")
		(define same-hyps `((n "Q → pNat P ∧ pNat R") (le "Q → ¬ paLT R P") (h "Q → ll_fits N O R B C Z S U T") (s "Q → ya_same_but M N W") (o ,elsewhere) (e ,entries)))
		(rule F ll_fits_same_at ((Q wff) (M N W O P R B C Z S U T class) (bound a b p l k v set) ,@same-hyps) "Q → ll_fits M O P B C Z S U T"
			`(:steps
				(t "ya_same_but M N W → ¬ a ∈ W → (pr a b ∈ N ↔ pr a b ∈ M)" ya_same_at)
				(i ,(cat "(Q ∧ " inside ") ∧ ¬ a ∈ ll_holes S → ¬ a ∈ ll_holes S ∧ (pr a b ∈ N ↔ pr a b ∈ M)") (by taut s o t))
				(j ,(cat "Q → " site " ∈ S → " site " ∈ S ∨ ll_filled U B Z T p l k") (by taut))
				(!! ll_fits_back a b p l k v n le h i j e)))
		(rule F pub ll_fits_same ((Q wff) (M N W O P R B C Z S U T class) (bound a l v set) ,@same-hyps) "Q → ll_fits M O P B C Z S U T" '(!! ll_fits_same_at a b p l k v n le h s o e))
		(define add-hyps
			`((n "Q → (pNat I ∧ pNat R) ∧ (is_set L ∧ is_set K)") (le "Q → ¬ paLT R (pAdd I u4)") (h ,(cat "Q → ll_fits N O R B C Z " added " U T"))
				(s "Q → ya_same_but M N W") (o "Q → pNat a ∧ (¬ paLT a O ∧ paLT a I) → ¬ a ∈ W") (e ,entries)))
		(rule F ll_fits_add_at ((Q wff) (M N W O I L K R B C Z S U T class) (bound a b p l k v set) ,@add-hyps) "Q → ll_fits M O I B C Z S U T"
			`(:steps
				(t "ya_same_but M N W → ¬ a ∈ W → (pr a b ∈ N ↔ pr a b ∈ M)" ya_same_at)
				(a1 ,(cat "pNat I ∧ (is_set L ∧ is_set K) → " site " ∈ " added " → " site " ∈ S ∨ (p = I ∧ (l = L ∧ k = K))") ll_in_added)
				(a2 "p = I → (seq_win p u4 a ↔ seq_win I u4 a)" (by congr))
				(a3 "seq_win I u4 a → pNat I → ¬ paLT a I" ll_win_from)
				(a4 ,(cat site " ∈ S ∧ seq_win p u4 a → a ∈ ll_holes S") ll_hole)
				(a5 ,(cat site " ∈ " added " ∧ seq_win p u4 a → Q ∧ (pNat a ∧ (¬ paLT a O ∧ paLT a I)) → a ∈ ll_holes S") (by taut n a1 a2 a3 a4))
				(a6 ,(cat "Q ∧ (pNat a ∧ (¬ paLT a O ∧ paLT a I)) → a ∈ ll_holes " added " → a ∈ ll_holes S") (!! ll_holes_use p l k a5))
				(i ,(cat "(Q ∧ (pNat a ∧ (¬ paLT a O ∧ paLT a I))) ∧ ¬ a ∈ ll_holes S → ¬ a ∈ ll_holes " added " ∧ (pr a b ∈ N ↔ pr a b ∈ M)") (by taut a6 s o t))
				(ps ,(cat "is_set (" site ")") ym_pair_set)
				(j0 ,(cat "is_set (" site ") → (" site " ∈ " added " ↔ " site " ∈ S ∨ " site " = " this ")") ll_in_add)
				(j ,(cat "Q → " site " ∈ S → " site " ∈ " added " ∨ ll_filled U B Z T p l k") (by taut ps j0))
				(g "(pNat I ∧ pNat R) ∧ ¬ paLT R (pAdd I u4) → ¬ paLT R I" ll_grown)
				(n1 "Q → pNat I ∧ pNat R" (by taut n)) (l1 "Q → ¬ paLT R I" (by taut n le g))
				(!! ll_fits_back a b p l k v n1 l1 h i j e)))
		(rule F pub ll_fits_add ((Q wff) (M N W O I L K R B C Z S U T class) (bound a l v set) ,@add-hyps) "Q → ll_fits M O I B C Z S U T" '(!! ll_fits_add_at a b p l k v n le h s o e))
		(rule F ll_filled_of_1 ((U B Z T I L K V class) (v set) (bound x set)) "v = V → pair L V ∈ T ∧ yw_low U I u4 (ll_value B V I K) → ll_filled U B Z T I L K"
			`(:steps
				(c "v = V → (pair L v ∈ T ∧ yw_low U I u4 (ll_value B v I K) ↔ pair L V ∈ T ∧ yw_low U I u4 (ll_value B V I K))" (by congr))
				(i "v = V ∧ (pair L V ∈ T ∧ yw_low U I u4 (ll_value B V I K)) → pair L v ∈ T ∧ yw_low U I u4 (ll_value B v I K)" (by taut c))
				(j "v = V ∧ (pair L V ∈ T ∧ yw_low U I u4 (ll_value B V I K)) → ∃ x (pair L x ∈ T ∧ yw_low U I u4 (ll_value B x I K))" (by exi i v))
				(k "v = V ∧ (pair L V ∈ T ∧ yw_low U I u4 (ll_value B V I K)) → paLT L Z → ∃ x (pair L x ∈ T ∧ yw_low U I u4 (ll_value B x I K))" (by taut j))
				(l "v = V ∧ (pair L V ∈ T ∧ yw_low U I u4 (ll_value B V I K)) → ll_filled U B Z T I L K" k)
				(by taut l)))
		(rule F ll_filled_of_2 ((U B Z T I L K V class) (bound v x set)) "is_set V → pair L V ∈ T ∧ yw_low U I u4 (ll_value B V I K) → ll_filled U B Z T I L K" '(!! yi_val0 v (!! ll_filled_of_1 x)))
		(rule F ll_filled_of ((U B Z T I L K V class)) "is_set V → pair L V ∈ T ∧ yw_low U I u4 (ll_value B V I K) → ll_filled U B Z T I L K" '(!! ll_filled_of_2 v x))
		(theorem F ll_filled_no ((U B Z T I L K class) (bound x set)) "¬ paLT L Z → ll_filled U B Z T I L K"
			(proof (a "¬ paLT L Z → paLT L Z → ∃ x (pair L x ∈ T ∧ yw_low U I u4 (ll_value B x I K))" absurd) a))
		(define take-hyps
			`((n "Q → ((pNat O ∧ pNat P) ∧ pNat I) ∧ (pNat L ∧ is_set K)") (i ,(cat "Q → " this " ∈ S")) (t "Q ∧ paLT L Z → ll_top (ll_site S L) I") (h "Q → ll_inv M O P C Z S X")))
		(define left (cat "(" site " ∈ S ∧ ¬ (p = I ∧ (l = L ∧ k = K)))"))
		(rule F ll_take_hole ((Q wff) (M O P C Z S X I L K class) (a set) (bound p l k x y z set) ,@take-hyps) (cat "Q → seq_win I u4 a → ¬ a ∈ ll_holes " without)
			`(:steps
				(f ,(cat "Q ∧ " left " → ¬ p = I ∧ (¬ paLT p (pAdd I u4) ∨ ¬ paLT I (pAdd p u4))") (!! ll_take_far x y z n i t h))
				(w ,(cat "pNat I ∧ (is_set L ∧ is_set K) → (" site " ∈ " without " ↔ " site " ∈ S ∧ ¬ (p = I ∧ (l = L ∧ k = K)))") ll_in_without)
				(d "Q → ll_spots M O P Z S ∧ (ll_spaced S ∧ ll_entries M O C Z S X)" h)
				(p0 "ll_spots M O P Z S → pair p (pair l k) ∈ S → ll_spot M O P Z S p l k" ll_spots_at)
				(p1 "ll_spot M O P Z S p l k → (((pNat p ∧ pNat l) ∧ (paLT O p ∧ ¬ paLT P (pAdd p u4))) ∧ (k = mz ∨ k = u1))" ll_spot_head)
				(p2 ,(cat "Q → " site " ∈ S → pNat p") (by taut d p0 p1))
				(sl "pNat L → is_set L" yn_number) (v "pNat u4" yn_four)
				(g1 "((pNat I ∧ pNat u4) ∧ (pNat p ∧ pNat u4)) ∧ ¬ paLT p (pAdd I u4) → seq_win I u4 a → ¬ seq_win p u4 a" (!! ya_apart_one x y))
				(g2 "((pNat p ∧ pNat u4) ∧ (pNat I ∧ pNat u4)) ∧ ¬ paLT I (pAdd p u4) → seq_win p u4 a → ¬ seq_win I u4 a" (!! ya_apart_one x y))
				(f1 ,(cat "Q ∧ " site " ∈ " without " → (pNat p ∧ pNat I) ∧ (¬ paLT p (pAdd I u4) ∨ ¬ paLT I (pAdd p u4))") (by taut n sl w p2 f))
				(g ,(cat site " ∈ " without " ∧ seq_win p u4 a → Q → ¬ seq_win I u4 a") (by taut f1 v g1 g2))
				(r ,(cat "Q → a ∈ ll_holes " without " → ¬ seq_win I u4 a") (!! ll_holes_use p l k g))
				(by taut r)))
		(rule F ll_take_holes ((S I L K class) (a set) (bound p l k set)) (cat "pNat I ∧ (is_set L ∧ is_set K) → a ∈ ll_holes " without " → a ∈ ll_holes S")
			`(:steps
				(w ,(cat "pNat I ∧ (is_set L ∧ is_set K) → (" site " ∈ " without " ↔ " site " ∈ S ∧ ¬ (p = I ∧ (l = L ∧ k = K)))") ll_in_without)
				(o ,(cat site " ∈ S ∧ seq_win p u4 a → a ∈ ll_holes S") ll_hole)
				(g ,(cat site " ∈ " without " ∧ seq_win p u4 a → pNat I ∧ (is_set L ∧ is_set K) → a ∈ ll_holes S") (by taut w o))
				(!! ll_holes_use p l k g)))
		(define fill-hyps
			`(,@take-hyps (u ,(cat "Q → ll_fits N O P B C Z " without " U T")) (fv "Q ∧ paLT L Z → pNat V ∧ (pair L V ∈ T ∧ yw_low N I u4 (ll_value B V I K))")))
		(rule F ll_take_filled ((Q wff) (M N O P B C Z S X U T I L K V class) (bound a b p l k m x y z set) ,@fill-hyps) "Q → ll_filled U B Z T I L K"
			`(:steps
				(d "Q → ll_spots M O P Z S ∧ (ll_spaced S ∧ ll_entries M O C Z S X)" h)
				(sl "pNat L → is_set L" yn_number) (si "pNat I → is_set I" yn_number) (sv "pNat V → is_set V" yn_number)
				(p0 ,(cat "is_set I ∧ (is_set L ∧ is_set K) → ll_spots M O P Z S → " this " ∈ S → ll_spot M O P Z S I L K") (!! ll_spots_use p l k))
				(p1 "ll_spot M O P Z S I L K → (((pNat I ∧ pNat L) ∧ (paLT O I ∧ ¬ paLT P (pAdd I u4))) ∧ (K = mz ∨ K = u1))" ll_spot_head)
				(p2 "Q → ((pNat I ∧ pNat O) ∧ pNat P) ∧ (paLT O I ∧ ¬ paLT P (pAdd I u4))" (by taut d n sl si i p0 p1))
				(o1 "seq_win I u4 a → ((pNat I ∧ pNat O) ∧ pNat P) ∧ (paLT O I ∧ ¬ paLT P (pAdd I u4)) → pNat a ∧ (¬ paLT a O ∧ paLT a P)" ll_win_in)
				(o2 ,(cat "Q → seq_win I u4 a → ¬ a ∈ ll_holes " without) (!! ll_take_hole p l k x y z n i t h))
				(o3 ,(cat "ll_fits N O P B C Z " without " U T → (pNat a ∧ (¬ paLT a O ∧ paLT a P)) ∧ ¬ a ∈ ll_holes " without " → (pr a b ∈ U ↔ pr a b ∈ N)") ll_fits_octet)
				(o "Q ∧ paLT L Z → seq_win I u4 a → (pr a b ∈ U ↔ pr a b ∈ N)" (by taut p2 o1 o2 o3 u))
				(n1 "Q ∧ paLT L Z → pNat I" (by taut n))
				(w "Q ∧ paLT L Z → yw_low U I u4 (ll_value B V I K)" (!! ll_low_octets a b x y n1 o (yz_right (yz_right fv))))
				(f "is_set V → pair L V ∈ T ∧ yw_low U I u4 (ll_value B V I K) → ll_filled U B Z T I L K" ll_filled_of)
				(g "¬ paLT L Z → ll_filled U B Z T I L K" (!! ll_filled_no x))
				(by taut w f g fv sv)))
		(rule F ll_filled_same ((U B Z T I L K class) (p l k set)) "(p = I ∧ (l = L ∧ k = K)) ∧ ll_filled U B Z T I L K → ll_filled U B Z T p l k"
			`(:steps (c "(p = I ∧ l = L) ∧ k = K → (ll_filled U B Z T p l k ↔ ll_filled U B Z T I L K)" (by congr)) (by taut c)))
		(define take-writes `((s "Q → ya_same_but M N W") (o "Q → pNat a ∧ (¬ paLT a O ∧ paLT a P) → a ∈ W → seq_win I u4 a") (e ,entries)))
		(rule F ll_fits_take_at ((Q wff) (M N W O P B C Z S X U T I L K V class) (bound a b p l k m x y z v set) ,@fill-hyps ,@take-writes) "Q → ll_fits M O P B C Z S U T"
			`(:steps
				(sl "pNat L → is_set L" yn_number) (si "pNat I → is_set I" yn_number)
				(c "ya_same_but M N W → ¬ a ∈ W → (pr a b ∈ N ↔ pr a b ∈ M)" ya_same_at)
				(a1 ,(cat "pNat I ∧ (is_set L ∧ is_set K) → a ∈ ll_holes " without " → a ∈ ll_holes S") (!! ll_take_holes p l k))
				(a2 ,(cat "is_set I ∧ (is_set L ∧ is_set K) → " this " ∈ S ∧ seq_win I u4 a → a ∈ ll_holes S") ll_hole_of)
				(g1 ,(cat "(Q ∧ " inside ") ∧ ¬ a ∈ ll_holes S → ¬ a ∈ ll_holes " without " ∧ (pr a b ∈ N ↔ pr a b ∈ M)") (by taut n sl si s o c a1 a2 i))
				(f0 "Q → ll_filled U B Z T I L K" (!! ll_take_filled a b p l k m x y z n i t h u fv))
				(f1 "(p = I ∧ (l = L ∧ k = K)) ∧ ll_filled U B Z T I L K → ll_filled U B Z T p l k" ll_filled_same)
				(w ,(cat "pNat I ∧ (is_set L ∧ is_set K) → (" site " ∈ " without " ↔ " site " ∈ S ∧ ¬ (p = I ∧ (l = L ∧ k = K)))") ll_in_without)
				(j ,(cat "Q → " site " ∈ S → " site " ∈ " without " ∨ ll_filled U B Z T p l k") (by taut n sl w f0 f1))
				(r "pNat P → ¬ paLT P P" ordIrrefl) (r1 "Q → ¬ paLT P P" (by taut n r)) (n1 "Q → pNat P ∧ pNat P" (by taut n))
				(!! ll_fits_back a b p l k v n1 r1 u g1 j e)))

		(rule F pub ll_fits_take ((Q wff) (M N W O P B C Z S X U T I L K V class) (bound a l v set) ,@fill-hyps ,@take-writes) "Q → ll_fits M O P B C Z S U T"
			'(!! ll_fits_take_at a b p l k m x y z v n i t h u fv s o e))

		# --The end: no open branch, and each entry has an address
		(theorem F ll_named_link ((O R E class) (p set) (bound x y set)) "ll_named O R E → p ∈ R → ll_link O R E"
			(proof
				(d "ll_named O R E → (∃ x ll_set E x ∧ ∀ y ¬ y ∈ R) ∨ ll_link O R E" Lid)
				(a "(∀ y ¬ y ∈ R) → ∀ y ¬ y ∈ R" Lid) (b "(∀ y ¬ y ∈ R) → ¬ p ∈ R" (by inst a p))
				(by taut d b)))
		(rule F ll_end_sites ((Q wff) (M O P C Z S X class) (p l k set) (bound v x y set) (n "Q → pNat O") (h "Q → ll_inv M O P C Z S X") (b ,(cat "Q → " site " ∈ S → paLT l Z ∧ ¬ l = X"))
				(e "Q → pNat l ∧ paLT l Z → ∃ v ll_set (ll_entry M C l) v")) (cat "Q → ¬ " site " ∈ S")
			`(:steps
				(d "Q → ll_spots M O P Z S ∧ (ll_spaced S ∧ ll_entries M O C Z S X)" h)
				(p0 "ll_spots M O P Z S → pair p (pair l k) ∈ S → ll_spot M O P Z S p l k" ll_spots_at)
				(p1 "ll_spot M O P Z S p l k → (((pNat p ∧ pNat l) ∧ (paLT O p ∧ ¬ paLT P (pAdd p u4))) ∧ (k = mz ∨ k = u1))" ll_spot_head)
				(p2 ,(cat "Q → " site " ∈ S → pNat p ∧ pNat l") (by taut d p0 p1))
				(q ,(cat "pNat p ∧ " site " ∈ S → p ∈ ll_site S l") ll_site_in)
				(a "ll_entries M O C Z S X → (pNat l ∧ paLT l Z) ∧ ¬ l = X → ll_named O (ll_site S l) (ll_entry M C l)" ll_entries_at)
				(f "ll_named O (ll_site S l) (ll_entry M C l) → p ∈ ll_site S l → ll_link O (ll_site S l) (ll_entry M C l)" (!! ll_named_link x y))
				(c "pNat O ∧ ll_set (ll_entry M C l) v → ¬ ll_link O (ll_site S l) (ll_entry M C l)" ll_set_link)
				(c1 "ll_set (ll_entry M C l) v → pNat O → ¬ ll_link O (ll_site S l) (ll_entry M C l)" (by taut c))
				(c2 "(∃ v ll_set (ll_entry M C l) v) → pNat O → ¬ ll_link O (ll_site S l) (ll_entry M C l)" (!! eex v c1))
				(z ,(cat "Q ∧ " site " ∈ S → ll_link O (ll_site S l) (ll_entry M C l)") (by taut d p2 q a f b))
				(by taut n p2 b e c2 z)))
		(define end-hyps
			`((n "Q → pNat O") (h "Q → ll_inv M O P C Z S X") (o ,(cat "Q → " site " ∈ S → paLT l Z ∧ ¬ l = X"))
				(e "Q → pNat l ∧ paLT l Z → ∃ v ll_set (ll_entry M C l) v") (f "Q → ll_fits M O P B C Z S U T")))
		(rule F ll_end_at ((Q wff) (M O P B C Z S X U T class) (a b set) (bound p l k v x y set) ,@end-hyps) (cat "Q → " inside " → (pr a b ∈ U ↔ pr a b ∈ M)")
			`(:steps
				(z ,(cat "Q → ¬ " site " ∈ S") (!! ll_end_sites v x y n h o e))
				(z1 ,(cat site " ∈ S ∧ seq_win p u4 a → Q → ¬ a = a") (by taut z))
				(z2 "Q → a ∈ ll_holes S → ¬ a = a" (!! ll_holes_use p l k z1)) (i "a = a" mEqId)
				(c ,(cat "ll_fits M O P B C Z S U T → " inside " ∧ ¬ a ∈ ll_holes S → (pr a b ∈ U ↔ pr a b ∈ M)") ll_fits_octet)
				(by taut z2 i c f)))
		(rule F pub ll_end ((Q wff) (M O P B C Z S X U T class) (a b set) (bound p l k v set) ,@end-hyps) (cat "Q → " inside " → (pr a b ∈ U ↔ pr a b ∈ M)")
			'(!! ll_end_at p l k v x y n h o e f))
))
