# `resolve` from the state of the sites to that behind it, how long the output is there, and the end of the compiler
(define-library (backend baseline proof labels-end)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-add)
		(only (backend baseline proof regs-calls) not-below field-area block-steps)
		(only (backend baseline proof regs-adds) rule stated-as)
		(only (backend baseline proof labels-writes) field-low field-nats field-end)
		(prefix (only (backend baseline proof labels-arms) F) backend/baseline/proof/labels-arms:)
		(prefix (only (backend baseline proof labels-blocks) F) backend/baseline/proof/labels-blocks:))
	(export F given)
	(begin
		(define F (unit "backend/baseline/proof/labels-end"))
		(import-unit F backend/baseline/proof/labels-arms:F)
		(import-unit F backend/baseline/proof/labels-blocks:F)
		(define cat string-append)
		(define c32 "u100000000")
		(define w64 "u10000000000000000")
		(define (field m f) (cat "(yp_field " m " A " f ")"))
		(define pos (field "M" "blf_pos"))
		(define npos (field "N" "blf_pos"))
		(define e1 "(pAdd C (pMul X u8))")
		(define old "(yw_get M (pAdd C (pMul X u8)))")
		(define ends "(pAdd C (pMul Z u8))")
		(define (wrap n with inner) (if (= n 0) inner (cat "(" with " " (wrap (- n 1) with inner) ")")))

		# --The start
		(theorem F ll_empty_no_1 ((K class) (c set)) "c = K → ¬ K ∈ empty_class" (proof (n "¬ c ∈ empty_class" in_empty) (e "c = K → (c ∈ empty_class ↔ K ∈ empty_class)" (by congr)) (by taut n e)))
		(theorem F ll_empty_no ((K L class) (bound c set)) "¬ pair K L ∈ empty_class" (proof (h "is_set (pair K L) → ¬ pair K L ∈ empty_class" (!! yi_val0 c ll_empty_no_1)) (ax_mp ym_pair_set h)))
		(define start-hyps`((g "Q → ll_ground M A O B C Z") (nr ,(cat "Q → ll_near O " pos)) (e "Q → pNat l ∧ paLT l Z → ll_entry M C l = mz")))
		(rule F ll_start_at ((Q wff) (M A O B C Z class) (bound l p k q m j f v r set) ,@start-hyps) "Q → ll_state M A O B C Z empty_class"
			`(:steps
				(n1 "¬ pair p (pair l k) ∈ empty_class" (!! ll_empty_no v))
				(t1 ,(cat "Q → pair p (pair l k) ∈ empty_class → ll_spot M O " pos " Z empty_class p l k") (by taut n1)) (s1 ,(cat "Q → ll_spots M O " pos " Z empty_class") (!! ll_spots_of p l k t1))
				(t2 "Q → pair p (pair l k) ∈ empty_class ∧ pair q (pair m j) ∈ empty_class → (p = q ∧ (l = m ∧ k = j)) ∨ (¬ paLT q (pAdd p u4) ∨ ¬ paLT p (pAdd q u4))" (by taut n1)) (s2 "Q → ll_spaced empty_class" (!! ll_spaced_of p l k q m j t2))
				(n2 "¬ pair r (pair l f) ∈ empty_class" (!! ll_empty_no v)) (n3 "pair r (pair l f) ∈ empty_class → ¬ r = r" (by taut n2)) (n4 "(∃ f pair r (pair l f) ∈ empty_class) → ¬ r = r" (!! eex f n3)) (rr "r = r" mEqId)
				(sr "r ∈ ll_site empty_class l ↔ pNat r ∧ ∃ f pair r (pair l f) ∈ empty_class" (!! ll_site_at f))
				(t3 "Q → ¬ r ∈ ll_site empty_class l" (by taut n4 rr sr)) (t4 "Q → ∀ r ¬ r ∈ ll_site empty_class l" (!! iald r t3))
				(t5 "Q → pNat l ∧ paLT l Z → (ll_entry M C l = mz ∧ ∀ r ¬ r ∈ ll_site empty_class l) ∨ ∃ q (ll_top (ll_site empty_class l) q ∧ (pNat (ll_entry M C l) ∧ pAdd (ll_entry M C l) (pAdd O O) = pAdd q q))" (by taut e t4))
				(t6 "Q → pNat l ∧ paLT l Z → ll_link O (ll_site empty_class l) (ll_entry M C l)" t5)
				(t7 "Q → (pNat l ∧ paLT l Z) ∧ ¬ l = Z → (∃ v ll_set (ll_entry M C l) v ∧ ∀ q ¬ q ∈ ll_site empty_class l) ∨ ll_link O (ll_site empty_class l) (ll_entry M C l)" (by taut t6))
				(t8 "Q → (pNat l ∧ paLT l Z) ∧ ¬ l = Z → ll_named O (ll_site empty_class l) (ll_entry M C l)" t7) (s3 "Q → ll_entries M O C Z empty_class Z" (!! ll_entries_of l t8))
				(c ,(cat "Q → ll_inv M O " pos " C Z empty_class Z") (iand s1 (iand s2 s3))) (es "is_set empty_class" empty_is_set)
				(r0 ,(cat "Q → (is_set empty_class ∧ ll_ground M A O B C Z) ∧ (ll_near O " pos " ∧ ll_inv M O " pos " C Z empty_class Z)") (by taut es g nr c)) r0))
		(rule F pub ll_start ((Q wff) (M A O B C Z class) (bound l set) ,@start-hyps) "Q → ll_state M A O B C Z empty_class" '(!! ll_start_at l p k q m j f v r g nr e))

		# --How long the output is
		(define far (wrap 22 "Tb0" (wrap 8 "Tb1" "u1")))
		(define slack (wrap 16 "Tb0" "u40"))
		(define dist "(yw_sub u40 P O)")
		(rule F ll_short_1 ((O P R D class)) (cat "((pNat O ∧ pNat P) ∧ (pNat R ∧ pNat D)) ∧ (((pAdd D O = P ∧ paLT D " far ") ∧ paLT O P) ∧ (¬ paLT R P ∧ ¬ paLT (pAdd P " slack ") R)) → paLT O R ∧ paLT (pAdd R R) (pAdd (pAdd O O) " c32 ")") '(:steps (by lia :cert (((2 1) (3 1)) ((4 2) (0 -2) (1 2))))))
		(rule F pub ll_short ((O P R class)) (cat "((yb_bits u40 P ∧ yb_bits u40 O) ∧ (paLT O P ∧ pNat R)) ∧ (paLT " dist " " far " ∧ (¬ paLT R P ∧ ¬ paLT (pAdd P " slack ") R)) → ll_near O R")
			`(:steps
				(p ,(cat "yb_bits u40 P → pNat P ∧ paLT P " w64) rl_word_lt) (r ,(cat "yb_bits u40 O → pNat O ∧ paLT O " w64) rl_word_lt) (b "(pNat O ∧ pNat P) ∧ paLT O P → ¬ paLT P O" ll_not_back)
				(d ,(cat "(yb_bits u40 P ∧ yb_bits u40 O) ∧ ¬ paLT P O → pNat " dist " ∧ pAdd " dist " O = P") ll_dist)
				(s ,(cat "((pNat O ∧ pNat P) ∧ (pNat R ∧ pNat " dist ")) ∧ (((pAdd " dist " O = P ∧ paLT " dist " " far ") ∧ paLT O P) ∧ (¬ paLT R P ∧ ¬ paLT (pAdd P " slack ") R)) → paLT O R ∧ paLT (pAdd R R) (pAdd (pAdd O O) " c32 ")") ll_short_1)
				(g ,(cat "((yb_bits u40 P ∧ yb_bits u40 O) ∧ (paLT O P ∧ pNat R)) ∧ (paLT " dist " " far " ∧ (¬ paLT R P ∧ ¬ paLT (pAdd P " slack ") R)) → paLT O R ∧ paLT (pAdd R R) (pAdd (pAdd O O) " c32 ")") (by taut p r b d s))
				g))

		# --What the stores of `resolve` leave
		(theorem F ll_own_1 ((a j set) (bound i set)) "j = mz → pNat a → seq_win a u1 a"
			(proof
				(z "pNat mz" pZeroNat) (c0 "j = mz → (pNat j ↔ pNat mz)" (by congr)) (f "pNat j → finiteNat j" yi_fin) (l "paLT mz u1" (by lia)) (c1 "j = mz → (paLT j u1 ↔ paLT mz u1)" (by congr))
				(b "word_below u1 j ↔ finiteNat j ∧ paLT j u1" Lbiid) (e "pNat a → pAdd a mz = a" ll_plus_none) (c2 "j = mz → (pAdd a j = a ↔ pAdd a mz = a)" (by congr))
				(k "j = mz ∧ pNat a → word_below u1 j ∧ pAdd a j = a" (by taut z c0 f l c1 b e c2)) (x "j = mz ∧ pNat a → ∃ i (word_below u1 i ∧ pAdd a i = a)" (by exi k j)) (w "j = mz ∧ pNat a → seq_win a u1 a" x) (by taut w)))
		(theorem F ll_own ((a set) (bound j i set)) "pNat a → a ∈ ym_window a u1"
			(proof (h "is_set mz → pNat a → seq_win a u1 a" (!! yi_val0 j (!! ll_own_1 i))) (z "pNat mz" pZeroNat) (n "pNat mz → is_set mz" yn_number) (w "a ∈ ym_window a u1 ↔ seq_win a u1 a" ya_in_window) (by taut h z n w)))
		(theorem F ll_behind_ends ((C Z O a class)) "((pNat C ∧ pNat Z) ∧ (pNat O ∧ pNat a)) ∧ (¬ paLT O (pAdd C (pMul Z u8)) ∧ ¬ paLT a O) → ¬ paLT a C ∧ ¬ paLT a (pAdd C (pMul mz u8))" (proof (by lia :cert (((0 1) (1 1)) ((0 1) (1 1))))))
		(rule F ll_spared_stores ((Q wff) (A C Y O R G class) (bound a j i set) (ly "Q → ll_lay A C Y O R")) "Q → ll_spared A C mz O O (ll_stores O G)"
			(let ((q "(Q ∧ a ∈ ll_stores O G)"))
				`(:steps
					(lo ,(cat "ll_lay A C Y O R → (((pNat A ∧ pNat C) ∧ (pNat Y ∧ pNat O)) ∧ pNat R) ∧ ((¬ paLT C (pAdd A blc_size_arena) ∧ ¬ paLT O (pAdd C (pMul Y u8))) ∧ paLT O R)") Lid)
					(s "a ∈ ll_stores O G ↔ pNat a ∧ (¬ paLT a O ∧ paLT a (pAdd G u4))" ll_stores_at) (b "((pNat C ∧ pNat Y) ∧ (pNat O ∧ pNat a)) ∧ (¬ paLT O (pAdd C (pMul Y u8)) ∧ ¬ paLT a O) → ¬ paLT a C ∧ ¬ paLT a (pAdd C (pMul mz u8))" ll_behind_ends)
					(l1 ,(cat q " → ll_lay A C Y O R") (yz_lift ly)) (z "pNat mz" pZeroNat) (nz ,(cat q " → pNat mz ∧ pNat O") (by taut ly lo z)) (nx ,(cat q " → pNat a") (by taut s)) (xc ,(cat q " → ¬ paLT a C") (by taut ly lo s b))
					(c ,(cat q " → ¬ paLT C (pAdd a u1) ∨ ¬ paLT a (pAdd C (pMul mz u8))") (by taut ly lo s b)) (o ,(cat q " → ¬ paLT O (pAdd a u1) ∨ ¬ paLT a O") (by taut s))
					(h ,(cat q " → ll_spared A C mz O O (ym_window a u1)") (ll_spared_high ,(bkM-nat 1) l1 nz nx xc c o)) (at "ll_spared A C mz O O (ym_window a u1) → a ∈ ym_window a u1 → ¬ a ∈ ll_keep A C mz O O" ll_spared_at)
					(w "pNat a → a ∈ ym_window a u1" (!! ll_own j i)) (k "Q → a ∈ ll_stores O G → ¬ a ∈ ll_keep A C mz O O" (by taut h at w s)) (!! ll_spared_of a k))))

		# --The state of the sites opened
		(define q0 "yi_memory M ∧ (ya_area M A blc_size_arena ∧ ll_ground M A O B C Z)")
		(define basics
			`((am "D → ya_area M A blc_size_arena" (yz_left st)) (b "D → pNat A" (Lsyl yp_base am))
				(d0 ,(cat "ll_state M A O B C Z S → (is_set S ∧ ll_ground M A O B C Z) ∧ (ll_near O " pos " ∧ ll_inv M O " pos " C Z S Z)") Lid) (g0 "D → ya_area M A blc_size_arena ∧ ll_ground M A O B C Z" (by taut st d0))
				(ft ,(cat q0 " → (yb_bits u40 " pos " ∧ yb_bits u40 O) ∧ ((pNat " pos " ∧ pNat O) ∧ ll_lay A C Z O " pos ")") ll_facts)
				(ly ,(cat "D → ll_lay A C Z O " pos) (by taut m g0 ft)) (np ,(cat "D → pNat " pos) (by taut m g0 ft)) (no "D → pNat O" (by taut m g0 ft))
				(gd ,(cat "ll_ground M A O B C Z → ((pNat C ∧ pNat Z) ∧ ((¬ paLT C (pAdd A blc_size_arena) ∧ ¬ paLT O " ends ") ∧ paLT O " pos ")) ∧ ((" (field "M" "blf_out") " = O ∧ " (field "M" "blf_bias") " = B) ∧ (" (field "M" "blf_blocks") " = C ∧ yv_piece M C " ends "))") Lid)))
		(define wide (cat "(union_class (ym_window " e1 " u8) (ll_stores O " pos "))"))
		(define entry-place
			`((hi ,(cat "(((pNat C ∧ pNat Z) ∧ (pNat O ∧ pNat " pos ")) ∧ pNat X) ∧ ((¬ paLT O " ends " ∧ paLT O " pos ") ∧ paLT X Z) → ¬ paLT " pos " (pAdd " e1 " u8) ∧ (¬ paLT O (pAdd " e1 " u8) ∧ ¬ paLT " ends " (pAdd " e1 " u8))") ll_entry_high)
				(oe ,(cat "D → ¬ paLT O (pAdd " e1 " u8)") (by taut g0 gd no np x hi)) (th ,(cat "D → (ya_area M " e1 " u8 ∧ pNat " e1 ") ∧ ¬ paLT " pos " (pAdd " e1 " u8)") (ll_entry_there m g0 x)) (ne ,(cat "D → pNat " e1) (yz_right (yz_left th)))))
		(define sunk (cat "(is_set s ∧ ll_inv N O " pos " C Z s Z) ∧ ((∀ r ¬ r ∈ ll_site s X ∧ ll_others s S X) ∧ ll_less N " pos " s M " pos " S O B C Z)"))
		(define (placed-with s) (cat "(ll_state N A O B C Z " s " ∧ ll_less N " npos " " s " M " pos " S O B C Z) ∧ (∀ r ¬ r ∈ ll_site " s " X ∧ ll_others " s " S X)"))
		(define placed (placed-with "s"))
		(define some-placed (cat "∃ c (" (placed-with "c") ")"))
		(define placed-hyps `((m "D → yi_memory M") (st "D → ya_area M A blc_size_arena ∧ ll_state M A O B C Z S") (x "D → pNat X ∧ paLT X Z") (sk ,(cat "D → ll_sunk M N O " pos " B C Z S X Y"))))
		(define sunk-open
			`((sd ,(cat "ll_sunk M N O " pos " B C Z S X Y → (yi_memory N ∧ ya_same_but M N " wide ") ∧ (ll_set (ll_entry N C X) Y ∧ ∃ s (" sunk "))") Lid) (s1 ,(cat "D → yi_memory N ∧ ya_same_but M N " wide) (by taut sk sd)) (mm "D → yi_memory M ∧ yi_memory N" (iand m (yz_left s1)))))
		(rule F ll_placed_pos ((D wff) (M N A O B C Z S X Y class) (bound a s r set) ,@placed-hyps) (cat "D → " npos " = " pos)
			`(:steps
				,@basics ,@entry-place ,@sunk-open
				(k1 "pNat blc_size_arena" ,(bkM-nat 234752)) ,@(field-low "blf_pos" 12672) ,@(field-nats "blf_pos") (e8 "pNat u8" ,(bkM-nat 8))
				(ng "D → pNat (pAdd A blf_pos)" (by taut b nablf_pos nfblf_pos)) (nf ,(cat "D → pNat " (field-end "blf_pos")) (by taut ng e8 neblf_pos))
				(lc ,(cat "D → ¬ paLT C " (field-end "blf_pos")) (by taut g0 gd b k1 nfblf_pos lfblf_pos lblf_pos))
				(l3 ,(cat "((pNat " (field-end "blf_pos") " ∧ pNat C) ∧ (pNat Z ∧ pNat O)) ∧ (¬ paLT C " (field-end "blf_pos") " ∧ ¬ paLT O " ends ") → ¬ paLT O " (field-end "blf_pos")) ll_low_3)
				(l4 ,(cat "D → ¬ paLT O " (field-end "blf_pos")) (by taut lc l3 nf g0 gd no))
				(l5 ,(cat "((pNat C ∧ pNat X) ∧ pNat " (field-end "blf_pos") ") ∧ ¬ paLT C " (field-end "blf_pos") " → ¬ paLT " e1 " " (field-end "blf_pos")) ll_entry_low) (l6 ,(cat "D → ¬ paLT " e1 " " (field-end "blf_pos")) (by taut g0 gd x nf lc l5))
				(ap ,(cat "D → ya_apart " e1 " u8 (pAdd A blf_pos) u8") (yv_apart_above e8 e8 ne ng l6)) (n3 "D → (pNat (pAdd A blf_pos) ∧ pNat u8) ∧ pNat O" (by taut ng e8 no))
				(ou ,(cat "D → ya_out " wide " (pAdd A blf_pos) u8") (ya_out_and ap (!! ll_stores_out a n3 l4)))
				(e ,(cat "D → yw_get N (pAdd A blf_pos) = yw_get M (pAdd A blf_pos)") (rl_get_same mm ,(field-area 12672 'am 'b) (yz_right s1) ou))
				e))
		(theorem F ll_none_there ((C E class)) "(pNat C ∧ pNat E) ∧ ¬ paLT E C → ¬ paLT E (pAdd C (pMul mz u8))" (proof (by lia :cert ((0 1)))))
		(def F ll_placed ((M N A O B C Z S X Y class) (dummy s r set)) wff (cat "(yi_memory N ∧ ya_same_but M N " wide ") ∧ ((" npos " = " pos " ∧ ll_set (ll_entry N C X) Y) ∧ ∃ s (" placed "))"))
		(rule F ll_placed_ground((D wff) (M N A O B C Z S X Y class) (bound a j i s r set) ,@placed-hyps) "D → ll_ground N A O B C Z"
			`(:steps
				,@basics ,@entry-place ,@sunk-open (e8 "pNat u8" ,(bkM-nat 8)) (z "pNat mz" pZeroNat) (nz "D → pNat mz ∧ pNat O" (by taut no z))
				(l0 ,(cat "((pNat C ∧ pNat X) ∧ pNat C) ∧ ¬ paLT C C → ¬ paLT " e1 " C") ll_entry_low) (ir "pNat C → ¬ paLT C C" ordIrrefl) (xc ,(cat "D → ¬ paLT " e1 " C") (by taut g0 gd x l0 ir))
				(mz0 ,(cat "(pNat C ∧ pNat " e1 ") ∧ ¬ paLT " e1 " C → ¬ paLT " e1 " (pAdd C (pMul mz u8))") ll_none_there)
				(c ,(cat "D → ¬ paLT C (pAdd " e1 " u8) ∨ ¬ paLT " e1 " (pAdd C (pMul mz u8))") (by taut g0 gd ne xc mz0)) (o ,(cat "D → ¬ paLT O (pAdd " e1 " u8) ∨ ¬ paLT " e1 " O") (by taut oe))
				(w ,(cat "D → ll_spared A C mz O O " wide) (ll_spared_and (ll_spared_high e8 ly nz ne xc c o) (!! ll_spared_stores a j i ly)))
				(p ,(cat "D → " npos " = " pos) (!! ll_placed_pos a s r m st x sk)) (c1 ,(cat npos " = " pos " → (pNat " npos " ↔ pNat " pos ")") (by congr)) (c2 ,(cat npos " = " pos " → (paLT " npos " " pos " ↔ paLT " pos " " pos ")") (by congr))
				(ip ,(cat "pNat " pos " → ¬ paLT " pos " " pos) ordIrrefl) (nn ,(cat "D → pNat " npos) (by taut p np c1)) (le ,(cat "D → ¬ paLT " npos " " pos) (by taut p np c2 ip))
				(ll_still_ground mm g0 (yz_right s1) w nn le)))
		(rule F ll_placed_at ((D wff) (M N A O B C Z S X Y class) (bound a j i s r c set) ,@placed-hyps) "D → ll_placed M N A O B C Z S X Y"
			(let ((q (cat "(D ∧ (" sunk "))")))
				`(:steps
					,@basics ,@sunk-open (p ,(cat "D → " npos " = " pos) (!! ll_placed_pos a s r m st x sk)) (gn "D → ll_ground N A O B C Z" (!! ll_placed_ground a j i s r m st x sk))
					(c1 ,(cat npos " = " pos " → (ll_near O " npos " ↔ ll_near O " pos ")") (by congr)) (c2 ,(cat npos " = " pos " → (ll_inv N O " npos " C Z s Z ↔ ll_inv N O " pos " C Z s Z)") (by congr))
					(c3 ,(cat npos " = " pos " → (ll_less N " npos " s M " pos " S O B C Z ↔ ll_less N " pos " s M " pos " S O B C Z)") (by congr))
					(t1 ,(cat q " → (is_set s ∧ ll_ground N A O B C Z) ∧ (ll_near O " npos " ∧ ll_inv N O " npos " C Z s Z)") (by taut p gn c1 c2 st d0)) (t2 ,(cat q " → ll_state N A O B C Z s") t1)
					(t3 ,(cat q " → " placed) (by taut t2 p c3)) (t4 ,(cat q " → " some-placed) (by exi t3 s))
					(t5 ,(cat "(" sunk ") → D → " some-placed) (by taut t4)) (t6 ,(cat "(∃ s (" sunk ")) → D → " some-placed) (!! eex s t5))
					(t7 ,(cat "D → (yi_memory N ∧ ya_same_but M N " wide ") ∧ ((" npos " = " pos " ∧ ll_set (ll_entry N C X) Y) ∧ " some-placed ")") (by taut sk sd p t6))
					t7)))

		# --The end of `sink-block`
		(def F ll_sink_in () class "union_class (yp_in bln_sink_block_225) ll_resolve_in")
		(define here (cat "(yw_add u40 " pos " B)"))
		(define few "(yw_get M (pAdd (yp_field M A blf_item) blf_work_e))")
		(define twelve "(Tb0 (Tb0 (Tb1 u1)))")
		(define behind (cat "ll_placed M n A O B C Z S X " here))
		(define (sunk-to k) (cat "yp_at bln_sink_block_200 (rl_2 " k " A) n H ∈ J"))
		(define given
			`((has "blb_has P") (l "D → yw_links P L") (hm "D → is_set M ∧ is_set H") (m "D → yi_memory M") (st "D → ya_area M A blc_size_arena ∧ ll_state M A O B C Z S") (x "D → pNat X ∧ paLT X Z")
				(ev "D → ¬ yw_trunc u40 u1 (ll_entry M C X) = u1") (po ,(cat "D → yv_piece M O (pAdd " pos " u4)")) (it ,(cat "D → ll_item M A O " pos " C X")) (yb ,(cat "D → pNat " here " ∧ paLT " here " " c32))
				(h1 ,(cat "(D ∧ paLT " few " " twelve ") ∧ " behind " → " (sunk-to few))) (h2 ,(cat "(D ∧ ¬ paLT " few " " twelve ") ∧ " behind " → " (sunk-to twelve)))))
		(define state-hyps '((m "D → yi_memory M") (st "D → ya_area M A blc_size_arena ∧ ll_state M A O B C Z S") (x "D → pNat X ∧ paLT X Z")))
		(define entry-word `((ew ,(cat "D → ya_word M " e1 " u8 " old) (yz_get m (yz_left (yz_left th)))) (eb ,(cat "D → yb_bits u40 " old) (yz_word_bits ew))))
		(theorem F ll_not_all ((X Z class)) "(pNat X ∧ pNat Z) ∧ paLT X Z → ¬ X = Z"
			(proof (c "X = Z → (paLT X Z ↔ paLT Z Z)" (by congr)) (i "pNat Z → ¬ paLT Z Z" ordIrrefl) (by taut c i)))
		(theorem F ll_odd_no ((E V class)) "yb_bits u40 E ∧ ¬ yw_trunc u40 u1 E = u1 → ¬ ll_set E V" (proof (c "yb_bits u40 E ∧ ll_set E V → yw_trunc u40 u1 E = u1 ∧ yw_lshr u40 u1 E = V" ll_cut_set) (by taut c)))
		# the entry isn't right where only that of `X` may be so
		(rule F ll_inv_open ((Q wff) (M O P C Z S X class) (bound a c set) (n "Q → (pNat O ∧ pNat P) ∧ pNat Z") (h "Q → ll_inv M O P C Z S Z")) "Q → ll_inv M O P C Z S X"
			`(:steps
				(n1 "Q → pNat O ∧ (pNat P ∧ pNat P)" (by taut n)) (ip "pNat P → ¬ paLT P P" ordIrrefl) (le "Q → ¬ paLT P P" (by taut n ip)) (s "Q → ya_same_but M M empty_class" ya_same_here) (e0 "¬ a ∈ empty_class" in_empty)
				(o "Q → pNat a ∧ (¬ paLT a O ∧ paLT a P) → ¬ a ∈ empty_class" (by taut e0)) (ne "(pNat c ∧ pNat Z) ∧ paLT c Z → ¬ c = Z" ll_not_all) (r "ll_entry M C c = ll_entry M C c" mEqId)
				(e "Q → (pNat c ∧ paLT c Z) ∧ ¬ c = X → ¬ c = Z ∧ ll_entry M C c = ll_entry M C c" (by taut n ne r)) (!! ll_inv_same a c n1 le s o e h)))
		(theorem F ll_entries_for_1 ((M O C Z S Y X class) (bound c d set)) "is_set X → ll_entries M O C Z S Y → (pNat X ∧ paLT X Z) ∧ ¬ X = Y → ll_named O (ll_site S X) (ll_entry M C X)"
			(proof
				(a "ll_entries M O C Z S Y → (pNat c ∧ paLT c Z) ∧ ¬ c = Y → ll_named O (ll_site S c) (ll_entry M C c)" ll_entries_at)
				(c1 "c = X → (((pNat c ∧ paLT c Z) ∧ ¬ c = Y → ll_named O (ll_site S c) (ll_entry M C c)) ↔ ((pNat X ∧ paLT X Z) ∧ ¬ X = Y → ll_named O (ll_site S X) (ll_entry M C X)))" (by congr))
				(k "c = X → ll_entries M O C Z S Y → (pNat X ∧ paLT X Z) ∧ ¬ X = Y → ll_named O (ll_site S X) (ll_entry M C X)" (by taut a c1)) (!! yi_val0 c k)))
		(theorem F ll_entries_for ((M O C Z S Y X class) (bound c d set))"ll_entries M O C Z S Y → (pNat X ∧ paLT X Z) ∧ ¬ X = Y → ll_named O (ll_site S X) (ll_entry M C X)"
			(proof (a "is_set X → ll_entries M O C Z S Y → (pNat X ∧ paLT X Z) ∧ ¬ X = Y → ll_named O (ll_site S X) (ll_entry M C X)" (!! ll_entries_for_1 c d)) (n "pNat X → is_set X" yn_number) (by taut a n)))
		(rule F ll_even_left ((D wff) (M A O B C Z S X class) (bound v a c set) ,@state-hyps (ev "D → ¬ yw_trunc u40 u1 (ll_entry M C X) = u1")) (cat "D → yb_bits u40 " old " ∧ ll_left M O " pos " C Z S X " old)
			`(:steps
				,@basics ,@entry-place ,@entry-word (nz "D → pNat Z" (by taut g0 gd))
				(eb2 "D → yb_bits u40 (ll_entry M C X)" eb) (no1 "yb_bits u40 (ll_entry M C X) ∧ ¬ yw_trunc u40 u1 (ll_entry M C X) = u1 → ¬ ll_set (ll_entry M C X) v" ll_odd_no) (u1a "D → ¬ ll_set (ll_entry M C X) v" (by taut eb2 ev no1))
				(u2a "D → ∀ v ¬ ll_set (ll_entry M C X) v" (!! iald v u1a)) (us "D → ll_unset M C X" u2a)
				(vd ,(cat "ll_inv M O " pos " C Z S Z → ll_spots M O " pos " Z S ∧ (ll_spaced S ∧ ll_entries M O C Z S Z)") Lid) (en "ll_entries M O C Z S Z → (pNat X ∧ paLT X Z) ∧ ¬ X = Z → ll_named O (ll_site S X) (ll_entry M C X)" (!! ll_entries_for a c))
				(na "(pNat X ∧ pNat Z) ∧ paLT X Z → ¬ X = Z" ll_not_all) (nm "D → ll_named O (ll_site S X) (ll_entry M C X)" (by taut st d0 vd en na x nz))
				(bi "((yb_bits u40 (ll_entry M C X) ∧ pNat O) ∧ ll_named O (ll_site S X) (ll_entry M C X)) → (yw_trunc u40 u1 (ll_entry M C X) = u1 → ll_set (ll_entry M C X) (yw_lshr u40 u1 (ll_entry M C X))) ∧ (¬ yw_trunc u40 u1 (ll_entry M C X) = u1 → ll_link O (ll_site S X) (ll_entry M C X))" ll_named_bit)
				(lk "D → ll_link O (ll_site S X) (ll_entry M C X)" (by taut bi eb2 no nm ev)) (r0 "mz = mz" mEqId)
				(ln "ll_link O (ll_site S X) (ll_entry M C X) → pNat (ll_entry M C X)" ll_link_nat) (pz "pNat (ll_entry M C X) → pAdd (ll_entry M C X) mz = ll_entry M C X" ll_plus_none)
				(ps "pAdd (ll_entry M C X) mz = ll_entry M C X → ll_entry M C X = pAdd (ll_entry M C X) mz" Teqcom)
				(wo "(ll_link O (ll_site S X) (ll_entry M C X) ∧ (mz = mz ∨ mz = u1)) ∧ ll_entry M C X = pAdd (ll_entry M C X) mz → ll_waits O S X (ll_entry M C X)" ll_waits_of) (wa "D → ll_waits O S X (ll_entry M C X)" (by taut lk r0 ln pz ps wo))
				(n3 ,(cat "D → (pNat O ∧ pNat " pos ") ∧ pNat Z") (by taut no np nz)) (i0 ,(cat "D → ll_inv M O " pos " C Z S Z") (by taut st d0)) (iv ,(cat "D → ll_inv M O " pos " C Z S X") (!! ll_inv_open a c n3 i0))
				(ss "D → is_set S" (by taut st d0)) (f ,(cat "D → ll_left M O " pos " C Z S X (ll_entry M C X)") (iand (iand ss iv) (iand us wa))) (iand eb f)))
		(rule F ll_even_before ((D wff) (M A O B C Z S X Y class) ,@state-hyps (po ,(cat "D → yv_piece M O (pAdd " pos " u4)")) (ys ,(cat "D → pNat Y ∧ paLT Y " c32))) (cat "D → ll_before M A O " pos " B C Z X Y")
			`(:steps
				,@basics (w ,(cat "D → yb_bits u40 " pos " ∧ yb_bits u40 O") (by taut m g0 ft)) (nr ,(cat "D → ll_near O " pos) (by taut st d0)) (cl "D → ¬ paLT C (pAdd A blc_size_arena)" (by taut g0 gd))
				(f1 ,(cat "D → " (field "M" "blf_out") " = O ∧ " (field "M" "blf_bias") " = B") (by taut g0 gd)) (cz ,(cat "D → (pNat C ∧ pNat Z) ∧ ¬ paLT O " ends) (by taut g0 gd)) (pc ,(cat "D → yv_piece M C " ends) (by taut g0 gd))
				(r ,(cat "D → ((yi_memory M ∧ (ya_area M A blc_size_arena ∧ ¬ paLT C (pAdd A blc_size_arena))) ∧ ((" (field "M" "blf_out") " = O ∧ " (field "M" "blf_bias") " = B) ∧ ((yb_bits u40 O ∧ yb_bits u40 " pos ") ∧ ll_near O " pos "))) ∧ (((pNat X ∧ paLT X Z) ∧ ((pNat C ∧ pNat Z) ∧ ¬ paLT O " ends ")) ∧ ((yv_piece M C " ends " ∧ yv_piece M O (pAdd " pos " u4)) ∧ (pNat Y ∧ paLT Y " c32 ")))")
					(iand (iand (iand m (iand am cl)) (iand f1 (iand (iand (yz_right w) (yz_left w)) nr))) (iand (iand x cz) (iand (iand pc po) ys)))) r))
		(define given-in
			(ilist (car given) '(ib "yp_in bln_sink_block_216 ⊆ U") '(ie "yp_in bln_sink_block_225 ⊆ U")
				`(ic ,(cat "D → ll_during u t M S O " pos " B C Z X " here " k → yp_at bln_resolve (yp_4 k A " e1 " " here ") u H ∈ U")) (cdr given)))
		(rule F ll_sink_block_at ((D wff) (P L U E J M H A O B C Z S X class) (bound n u t k v a c j i s r set) ,@given-in) (cat "D → yp_at bln_sink_block_225 (rl_2 A " e1 ") M H ∈ yk_until P L U E J")
			(let* ((q (cat "(D ∧ (yi_env (rl_2 A " e1 ") ∧ yi_memory M))")) (goal (cat "yp_at bln_resolve (yp_4 " old " A " e1 " " here ") M H")) (sunk-n (cat "ll_sunk M n O " pos " B C Z S X " here))
					(q1 (cat "((D ∧ paLT " few " " twelve ") ∧ " sunk-n ")")) (q2 (cat "((D ∧ ¬ paLT " few " " twelve ") ∧ " sunk-n ")")) (up (λ (h) `(yz_lift (yz_lift ,h)))))
				`(:steps
					,@basics ,@entry-place ,@entry-word (bf ,(cat "D → ll_before M A O " pos " B C Z X " here) (ll_even_before m st x po yb)) (lf ,(cat "D → yb_bits u40 " old " ∧ ll_left M O " pos " C Z S X " old) (!! ll_even_left v a c m st x ev))
					(b1 ,(cat q1 " → " behind) (!! ll_placed_at a j i s r c ,(up 'm) ,(up 'st) ,(up 'x) anr)) (b2 ,(cat q2 " → " behind) (!! ll_placed_at a j i s r c ,(up 'm) ,(up 'st) ,(up 'x) anr))
					(g1 ,(cat q1 " → " (sunk-to few)) (by taut b1 h1)) (g2 ,(cat q2 " → " (sunk-to twelve)) (by taut b2 h2))
					(rs ,(cat "D → " goal " ∈ yk_until P L U E J") (!! ll_resolve_by n u t k has ib l hm bf it g1 g2 lf ic))
					(wb ,(cat "D → ya_word M (pAdd A blf_bias) u8 B") (rl_field_word m ,(field-area 12688 'am 'b) (by taut g0 gd))) (wp ,(cat "D → ya_word M (pAdd A blf_pos) u8 " pos) (yz_get m ,(field-area 12672 'am 'b)))
					(xa ,(cat "D → yb_bits u40 " e1) (ya_area_address ,(not-below 8 0) (yz_left (yz_left th)) (ya_off_here ne)))
					(y ,(cat q " → yi_body P L (yk_until P L U E J) E (rl_2 A " e1 ") blb_sink_block_225 M H")
						(!! yw_sink_block_225 n has anrl anrr (yz_lift (Lsyl rl_2_1 (Lsyl yp_bits am))) (yz_lift am) (yz_lift (Lsyl rl_2_2 xa)) (yz_lift wp) (yz_lift wb) (yz_lift (yz_left (yz_left th))) (yz_lift ew) (yz_lift rs)))
					,@(block-steps "sink_block_225" 498 2 (cat "(rl_2 A " e1 ")") 'rl_2_set "U" '(yp_in_by ie) "M"))))
		(rule F pub ll_sink_block_by ((D wff) (P L U E J M H A O B C Z S X class) (bound n u t k set) ,@given-in) (cat "D → yp_at bln_sink_block_225 (rl_2 A " e1 ") M H ∈ yk_until P L U E J")
			'(!! ll_sink_block_at n u t k v a c j i s r has ib ie ic l hm m st x ev po it yb h1 h2))
		(rule F pub ll_sink_block ((D wff) (P L E J M H A O B C Z S X class) (bound n set) ,@given) (cat "D → yp_at bln_sink_block_225 (rl_2 A " e1 ") M H ∈ yk_until P L ll_sink_in E J")
			(let ((resolving (cat "yp_at bln_resolve (yp_4 k A " e1 " " here ") u H")))
				`(:steps
					(w0 "ll_resolve_in ⊆ union_class (yp_in bln_sink_block_225) ll_resolve_in" yp_right) (w1 "ll_resolve_in ⊆ ll_sink_in" w0) (ie "yp_in bln_sink_block_225 ⊆ ll_sink_in" yp_left)
					(ia "yp_in bln_sink_block_216 ⊆ ll_resolve_in" yp_right) (ib "yp_in bln_sink_block_216 ⊆ ll_sink_in" (ax_mp (iani ia w1) sub_trans))
					(w2 ,(cat resolving " ∈ ll_resolve_in") ll_in_resolve) (w3 ,(cat "ll_resolve_in ⊆ ll_sink_in → " resolving " ∈ ll_resolve_in → " resolving " ∈ ll_sink_in") (yp_sub ym_pair_set))
					(ic ,(cat "D → ll_during u t M S O " pos " B C Z X " here " k → " resolving " ∈ ll_sink_in") (by taut w1 w2 w3))
					(!! ll_sink_block_by n u t k has ib ie ic l hm m st x ev po it yb h1 h2))))

		# --The end of the compiler
		(define site "pair p (pair l k)")
		(define end-hyps
			`((m "Q → yi_memory M") (st "Q → ya_area M A blc_size_arena ∧ ll_state M A O B C Z S") (o ,(cat "Q → " site " ∈ S → paLT l Z")) (e "Q → pNat l ∧ paLT l Z → yw_trunc u40 u1 (ll_entry M C l) = u1")))
		(theorem F ll_set_has ((E V class) (bound c v set)) "ll_set E V → ∃ v ll_set E v"
			(proof (d "ll_set E V → pNat V ∧ E = pAdd (pAdd V V) u1" Lid) (n "pNat V → is_set V" yn_number) (h "is_set V → ll_set E V → ∃ v ll_set E v" (!! ll_set_some c v)) (by taut d n h)))
		(define end-steps
			`((d0 ,(cat "ll_state M A O B C Z S → (is_set S ∧ ll_ground M A O B C Z) ∧ (ll_near O " pos " ∧ ll_inv M O " pos " C Z S Z)") Lid) (g0 "Q → ya_area M A blc_size_arena ∧ ll_ground M A O B C Z" (by taut st d0))
				(ft ,(cat q0 " → (yb_bits u40 " pos " ∧ yb_bits u40 O) ∧ ((pNat " pos " ∧ pNat O) ∧ ll_lay A C Z O " pos ")") ll_facts) (no "Q → pNat O" (by taut m g0 ft))
				(lo ,(cat "ll_lay A C Z O " pos " → (((pNat A ∧ pNat C) ∧ (pNat Z ∧ pNat O)) ∧ pNat " pos ") ∧ ((¬ paLT C (pAdd A blc_size_arena) ∧ ¬ paLT O " ends ") ∧ paLT O " pos ")") Lid) (nz "Q → pNat Z" (by taut m g0 ft lo))
				(iv ,(cat "Q → ll_inv M O " pos " C Z S Z") (by taut st d0)) (vd ,(cat "ll_inv M O " pos " C Z S Z → ll_spots M O " pos " Z S ∧ (ll_spaced S ∧ ll_entries M O C Z S Z)") Lid)
				(na "(pNat l ∧ pNat Z) ∧ paLT l Z → ¬ l = Z" ll_not_all)
				(sa ,(cat "ll_spots M O " pos " Z S → " site " ∈ S → ll_spot M O " pos " Z S p l k") ll_spots_at) (sh ,(cat "ll_spot M O " pos " Z S p l k → (((pNat p ∧ pNat l) ∧ (paLT O p ∧ ¬ paLT " pos " (pAdd p u4))) ∧ (k = mz ∨ k = u1))") ll_spot_head)
				(o1 ,(cat "Q → " site " ∈ S → paLT l Z ∧ ¬ l = Z") (by taut iv vd sa sh nz na o))
				(gu "Q ∧ (pNat l ∧ paLT l Z) → ya_area M A blc_size_arena ∧ ll_ground M A O B C Z" (yz_lift g0)) (th ,(cat "Q ∧ (pNat l ∧ paLT l Z) → (ya_area M (pAdd C (pMul l u8)) u8 ∧ pNat (pAdd C (pMul l u8))) ∧ ¬ paLT " pos " (pAdd (pAdd C (pMul l u8)) u8)") (ll_entry_there (yz_lift m) gu anr))
				(eb "Q ∧ (pNat l ∧ paLT l Z) → yb_bits u40 (yw_get M (pAdd C (pMul l u8)))" (yz_word_bits (yz_get (yz_lift m) (yz_left (yz_left th))))) (eb2 "Q ∧ (pNat l ∧ paLT l Z) → yb_bits u40 (ll_entry M C l)" eb)
				(en "ll_entries M O C Z S Z → (pNat l ∧ paLT l Z) ∧ ¬ l = Z → ll_named O (ll_site S l) (ll_entry M C l)" ll_entries_at)
				(bi "((yb_bits u40 (ll_entry M C l) ∧ pNat O) ∧ ll_named O (ll_site S l) (ll_entry M C l)) → (yw_trunc u40 u1 (ll_entry M C l) = u1 → ll_set (ll_entry M C l) (yw_lshr u40 u1 (ll_entry M C l))) ∧ (¬ yw_trunc u40 u1 (ll_entry M C l) = u1 → ll_link O (ll_site S l) (ll_entry M C l))" ll_named_bit)
				(s1 "Q → pNat l ∧ paLT l Z → ll_set (ll_entry M C l) (yw_lshr u40 u1 (ll_entry M C l))" (by taut iv vd en na nz eb2 no bi e)) (s2 "ll_set (ll_entry M C l) (yw_lshr u40 u1 (ll_entry M C l)) → ∃ v ll_set (ll_entry M C l) v" (!! ll_set_has c v))
				(e1a "Q → pNat l ∧ paLT l Z → ∃ v ll_set (ll_entry M C l) v" (by taut s1 s2))))
		(rule F ll_no_site_at ((Q wff) (M A O B C Z S class) (p l k set) (bound c v x y set) ,@end-hyps) (cat "Q → ¬ " site " ∈ S") `(:steps ,@end-steps (!! ll_end_sites v x y no iv o1 e1a)))
		(rule F pub ll_no_site ((Q wff) (M A O B C Z S class) (p l k set) ,@end-hyps) (cat "Q → ¬ " site " ∈ S") '(!! ll_no_site_at c v x y m st o e))
		(define last-hyps `(,@end-hyps (f ,(cat "Q → ll_fits M O " pos " B C Z S U T"))))
		(define last-goal (cat "Q → (pNat a ∧ (¬ paLT a O ∧ paLT a " pos ")) → (pr a b ∈ U ↔ pr a b ∈ M)"))
		(rule F ll_all_known_at ((Q wff) (M A O B C Z S U T class) (a b set) (bound p l k c v set) ,@last-hyps) last-goal `(:steps ,@end-steps (!! ll_end p l k v no iv o1 e1a f)))
		(rule F pub ll_all_known ((Q wff) (M A O B C Z S U T class) (a b set) (bound p l k set) ,@last-hyps) last-goal '(!! ll_all_known_at p l k c v m st o e f))
))
