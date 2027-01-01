# The 2 ways to add 4 octets for a label, as steps of the whole state
(define-library (backend baseline proof labels-put)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (backend baseline proof regs-calls) field-area)
		(only (backend baseline proof regs-adds) rule stated-as)
		(only (backend baseline proof labels-state) at-site)
		(prefix (only (backend baseline proof labels-writes) F) backend/baseline/proof/labels-writes:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/labels-put"))
		(import-unit F backend/baseline/proof/labels-writes:F)
		(define cat string-append)
		(define pos "(yp_field M A blf_pos)")
		(define npos "(yp_field N A blf_pos)")
		(define p4 (cat "(pAdd " pos " u4)"))
		(define w1 (cat "(union_class (ym_window (pAdd A blf_pos) u8) (union_class (ym_window " pos " u8) empty_class))"))
		(define w2 (cat "(union_class (ym_window (pAdd C (pMul L u8)) u8) " w1 ")"))
		(define old "(ll_entry M C L)")
		(define new "(ll_entry N C L)")
		(define this (cat "pair " pos " (pair L K)"))
		(define added (cat "(adjoin_class S (" this "))"))
		(define piece "yv_piece M C (pAdd C (pMul Z u8))")
		(define (ground m p) (cat "((pNat C ∧ pNat Z) ∧ ((¬ paLT C (pAdd A blc_size_arena) ∧ ¬ paLT O (pAdd C (pMul Z u8))) ∧ paLT O " p ")) ∧ ((yp_field " m " A blf_out = O ∧ yp_field " m " A blf_bias = B) ∧ (yp_field " m " A blf_blocks = C ∧ yv_piece " m " C (pAdd C (pMul Z u8))))"))
		(define (state m s p) (cat "(is_set " s " ∧ ll_ground " m " A O B C Z) ∧ (ll_near O " p " ∧ ll_inv " m " O " p " C Z " s " Z)"))
		(define opened `((d0 ,(cat "ll_state M A O B C Z S → " (state "M" "S" pos)) Lid) (d ,(cat "ll_ground M A O B C Z → " (ground "M" pos)) Lid)))
		(define lay (cat "ll_lay A C Z O " pos))

		# --What the state says of numbers
		(define q0 "yi_memory M ∧ (ya_area M A blc_size_arena ∧ ll_ground M A O B C Z)")
		(rule F pub ll_facts ((M A O B C Z class)) (cat q0 " → (yb_bits u40 " pos " ∧ yb_bits u40 O) ∧ ((pNat " pos " ∧ pNat O) ∧ " lay ")")
			`(:steps
				,(cadr opened)
				(m ,(cat q0 " → yi_memory M") anl) (a ,(cat q0 " → ya_area M A blc_size_arena") anrl) (b ,(cat q0 " → pNat A") (Lsyl yp_base a))
				(b1 ,(cat q0 " → yb_bits u40 " pos) (yz_word_bits (yz_get m ,(field-area 12672 'a 'b))))
				(b2 ,(cat q0 " → yb_bits u40 (yp_field M A blf_out)") (yz_word_bits (yz_get m ,(field-area 12664 'a 'b))))
				(c "yp_field M A blf_out = O → (yb_bits u40 (yp_field M A blf_out) ↔ yb_bits u40 O)" (by congr))
				(b3 ,(cat q0 " → yb_bits u40 O") (by taut d b2 c))
				(n1 ,(cat "yb_bits u40 " pos " → pNat " pos " ∧ paLT " pos " u10000000000000000") rl_word_lt) (n2 "yb_bits u40 O → pNat O ∧ paLT O u10000000000000000" rl_word_lt)
				(g ,(cat q0 " → (((pNat A ∧ pNat C) ∧ (pNat Z ∧ pNat O)) ∧ pNat " pos ") ∧ ((¬ paLT C (pAdd A blc_size_arena) ∧ ¬ paLT O (pAdd C (pMul Z u8))) ∧ paLT O " pos ")") (by taut d b b1 b3 n1 n2))
				(g1 ,(cat q0 " → " lay) g)
				(by taut b1 b3 n1 n2 g1)))

		# --What both ways have in common
		(define given
			`((mm "Q → yi_memory M ∧ yi_memory N") (st "Q → ya_area M A blc_size_arena ∧ ll_state M A O B C Z S") (x "Q → pNat L ∧ paLT L Z")
				(p ,(cat "Q → " npos " = " p4)) (g ,(cat "Q → ll_near O " p4))))
		(define (base w) (cat "((yi_memory M ∧ yi_memory N) ∧ ((" lay " ∧ ya_area M A blc_size_arena) ∧ " piece ")) ∧ ((pNat L ∧ paLT L Z) ∧ ya_same_but M N " w ")"))
		(define on-ground '((mm "Q → yi_memory M ∧ yi_memory N") (gr "Q → ya_area M A blc_size_arena ∧ ll_ground M A O B C Z") (x "Q → pNat L ∧ paLT L Z")))
		(rule F ll_base ((Q wff) (M N A O B C Z L class) ,@on-ground (s ,(cat "Q → ya_same_but M N " w2))) (cat "Q → " (base w2))
			`(:steps
				,(cadr opened)
				(f ,(cat q0 " → (yb_bits u40 " pos " ∧ yb_bits u40 O) ∧ ((pNat " pos " ∧ pNat O) ∧ " lay ")") ll_facts)
				(by taut d f mm gr x s)))
		(define (moved name g) (cat (base w2) " → yp_field N A " g " = yp_field M A " g))
		(theorem F ll_later_on ((O P class)) "(pNat O ∧ pNat P) ∧ paLT O P → paLT O (pAdd P u4)" (proof (by lia :cert ((0 1)))))
		(rule F pub ll_ground_next ((Q wff) (M N A O B C Z L class) ,@on-ground (p ,(cat "Q → " npos " = " p4)) (s ,(cat "Q → ya_same_but M N " w2))) "Q → ll_ground N A O B C Z"
			`(:steps
				,(cadr opened)
				(bs ,(cat "Q → " (base w2)) (ll_base mm gr x s))
				(f1 ,(moved "out" "blf_out") ll_moved_out) (f2 ,(moved "bias" "blf_bias") ll_moved_bias) (f3 ,(moved "blocks" "blf_blocks") ll_moved_blocks)
				(e1 "yp_field N A blf_out = yp_field M A blf_out ∧ yp_field M A blf_out = O → yp_field N A blf_out = O" (mEqTrd anl anr))
				(e2 "yp_field N A blf_bias = yp_field M A blf_bias ∧ yp_field M A blf_bias = B → yp_field N A blf_bias = B" (mEqTrd anl anr))
				(e3 "yp_field N A blf_blocks = yp_field M A blf_blocks ∧ yp_field M A blf_blocks = C → yp_field N A blf_blocks = C" (mEqTrd anl anr))
				(k ,(cat "Q → (yp_field N A blf_out = O ∧ yp_field N A blf_bias = B) ∧ yp_field N A blf_blocks = C") (by taut gr d bs f1 f2 f3 e1 e2 e3))
				(pm ,(cat "Q → " piece) (by taut gr d))
				(pn "Q → yv_piece N C (pAdd C (pMul Z u8))" (yv_piece_same s pm))
				(ff ,(cat q0 " → (yb_bits u40 " pos " ∧ yb_bits u40 O) ∧ ((pNat " pos " ∧ pNat O) ∧ " lay ")") ll_facts)
				(on ,(cat "(pNat O ∧ pNat " pos ") ∧ paLT O " pos " → paLT O " p4) ll_later_on)
				(c ,(cat npos " = " p4 " → (paLT O " npos " ↔ paLT O " p4 ")") (by congr))
				(t ,(cat "Q → paLT O " npos) (by taut mm gr d ff on p c))
				(r ,(cat "Q → " (ground "N" npos)) (by taut gr d k pn t))
				r))
		(define state-ground `((gr "Q → ya_area M A blc_size_arena ∧ ll_ground M A O B C Z" (by taut st d0))))
		(rule F ll_state_next ((Q wff) (M N A O B C Z S L V class) ,@given (s ,(cat "Q → ya_same_but M N " w2)) (v "Q → is_set V") (i ,(cat "Q → ll_inv N O " p4 " C Z V Z")))
			"Q → ll_state N A O B C Z V"
			`(:steps
				,(car opened) ,@state-ground
				(gn "Q → ll_ground N A O B C Z" (ll_ground_next mm gr x p s))
				(c ,(cat npos " = " p4 " → (ll_near O " npos " ∧ ll_inv N O " npos " C Z V Z ↔ ll_near O " p4 " ∧ ll_inv N O " p4 " C Z V Z)") (by congr))
				(t ,(cat "Q → ll_near O " npos " ∧ ll_inv N O " npos " C Z V Z") (by taut p g i c))
				(r ,(cat "Q → " (state "N" "V" npos)) (by taut gn t v))
				r))
		(theorem F ll_four_on ((P class)) "pNat P → pNat (pAdd P u4) ∧ (¬ paLT (pAdd P u4) P ∧ ¬ paLT (pAdd P u4) (pAdd P u4))"
			(proof (n "pNat P → pNat (pAdd P u4)" ll_four) (l "pNat P → ¬ paLT (pAdd P u4) P" (by lia)) (o "pNat (pAdd P u4) → ¬ paLT (pAdd P u4) (pAdd P u4)" ordIrrefl) (by taut n l o)))
		(rule F ll_out_kept ((Q wff) (M N A O B C Z L class) (a set) ,@on-ground (s ,(cat "Q → ya_same_but M N " w2))) (cat "Q → pNat a ∧ (¬ paLT a O ∧ paLT a " pos ") → ¬ a ∈ " w1 " ∧ ¬ a ∈ " w2)
			`(:steps
				(bs ,(cat "Q → " (base w2)) (ll_base mm gr x s))
				(k ,(cat lay " ∧ ((pNat L ∧ paLT L Z) ∧ (pNat a ∧ (¬ paLT a O ∧ paLT a " pos "))) → ¬ a ∈ " w1 " ∧ ¬ a ∈ " w2) ll_kept_out)
				(by taut bs k)))
		# what fits at the new `pos`
		(rule F ll_fits_moved ((N A O P B C Z V U T class)) "yp_field N A blf_pos = P → (ll_fits N O (yp_field N A blf_pos) B C Z V U T ↔ ll_fits N O P B C Z V U T)" '(:steps (by congr)))

		# --An entry with an address, and what it is in a file that fits
		(theorem F ll_label_at ((M O P B C Z S U T L class) (l v set)) "l = L → ll_fits M O P B C Z S U T → (pNat L ∧ paLT L Z) ∧ ll_set (ll_entry M C L) v → pair L v ∈ T"
			(proof
				(a "ll_fits M O P B C Z S U T → (pNat l ∧ paLT l Z) ∧ ll_set (ll_entry M C l) v → pair l v ∈ T" ll_fits_label)
				(c "l = L → ((pNat l ∧ paLT l Z) ∧ ll_set (ll_entry M C l) v ↔ (pNat L ∧ paLT L Z) ∧ ll_set (ll_entry M C L) v)" (by congr))
				(e "l = L → (pair l v ∈ T ↔ pair L v ∈ T)" (by congr))
				(by taut a c e)))
		(theorem F ll_label_2 ((M O P B C Z S U T L class) (v set) (bound l set)) "is_set L → ll_fits M O P B C Z S U T → (pNat L ∧ paLT L Z) ∧ ll_set (ll_entry M C L) v → pair L v ∈ T" '(!! yi_val0 l ll_label_at))
		(theorem F ll_label_3 ((M O P B C Z S U T L V class) (v set) (bound l set)) "v = V → is_set L → ll_fits M O P B C Z S U T → (pNat L ∧ paLT L Z) ∧ ll_set (ll_entry M C L) V → pair L V ∈ T"
			(proof
				(a "is_set L → ll_fits M O P B C Z S U T → (pNat L ∧ paLT L Z) ∧ ll_set (ll_entry M C L) v → pair L v ∈ T" (!! ll_label_2 l))
				(c "v = V → ((pNat L ∧ paLT L Z) ∧ ll_set (ll_entry M C L) v ↔ (pNat L ∧ paLT L Z) ∧ ll_set (ll_entry M C L) V)" (by congr))
				(e "v = V → (pair L v ∈ T ↔ pair L V ∈ T)" (by congr))
				(by taut a c e)))
		(theorem F ll_label_4 ((M O P B C Z S U T L V class) (bound l v set)) "is_set V → is_set L → ll_fits M O P B C Z S U T → (pNat L ∧ paLT L Z) ∧ ll_set (ll_entry M C L) V → pair L V ∈ T" '(!! yi_val0 v (!! ll_label_3 l)))
		(theorem F ll_label ((M O P B C Z S U T L V class)) "is_set V → is_set L → ll_fits M O P B C Z S U T → (pNat L ∧ paLT L Z) ∧ ll_set (ll_entry M C L) V → pair L V ∈ T" '(!! ll_label_4 l v))
		(theorem F ll_hole_low_1 ((P a p class)) "((pNat P ∧ pNat a) ∧ pNat p) ∧ (¬ paLT P (pAdd p u4) ∧ paLT a (pAdd p u4)) → paLT a P" (proof (by lia :cert ((1 1) (0 1)))))
		(rule F ll_hole_low_2 ((M O P Z S class) (a set) (bound p l k set)) "ll_spots M O P Z S ∧ (pNat P ∧ pNat a) → a ∈ ll_holes S → paLT a P"
			`(:steps
				(p0 "ll_spots M O P Z S → pair p (pair l k) ∈ S → ll_spot M O P Z S p l k" ll_spots_at)
				(p1 "ll_spot M O P Z S p l k → (((pNat p ∧ pNat l) ∧ (paLT O p ∧ ¬ paLT P (pAdd p u4))) ∧ (k = mz ∨ k = u1))" ll_spot_head)
				(m "a ∈ ym_window p u4 ↔ seq_win p u4 a" ya_in_window) (w "a ∈ ym_window p u4 → pNat p ∧ pNat u4 → ¬ paLT a p ∧ paLT a (pAdd p u4)" ll_window) (n "pNat u4" yn_four)
				(l0 "((pNat P ∧ pNat a) ∧ pNat p) ∧ (¬ paLT P (pAdd p u4) ∧ paLT a (pAdd p u4)) → paLT a P" ll_hole_low_1)
				(h "pair p (pair l k) ∈ S ∧ seq_win p u4 a → ll_spots M O P Z S ∧ (pNat P ∧ pNat a) → paLT a P" (by taut p0 p1 m w n l0))
				(!! ll_holes_use p l k h)))
		(rule F ll_hole_low ((M O P Z S class) (a set)) "ll_spots M O P Z S ∧ (pNat P ∧ pNat a) → a ∈ ll_holes S → paLT a P" '(!! ll_hole_low_2 p l k))

		# --The address is known: its value is written, and no site is new
		(define known `(,@given (s ,(cat "Q → ya_same_but M N " w1)) (v ,(cat "Q → ll_set " old " V")) (w ,(cat "Q → yw_low N " pos " u4 (ll_value B V " pos " K)"))))
		(define given-names '(mm st x p g))
		(define wide `(s2 ,(cat "Q → ya_same_but M N " w2) (ya_same_wider (yz_always yp_right) s)))
		(define facts
			`(,@opened ,@state-ground
				(ft ,(cat q0 " → (yb_bits u40 " pos " ∧ yb_bits u40 O) ∧ ((pNat " pos " ∧ pNat O) ∧ " lay ")") ll_facts)
				(np ,(cat "Q → pNat " pos " ∧ pNat O") (by taut mm gr ft))
				(lo ,(cat "Q → paLT O " pos " ∧ pNat Z") (by taut gr d))
				(on ,(cat "pNat " pos " → pNat " p4 " ∧ (¬ paLT " p4 " " pos " ∧ ¬ paLT " p4 " " p4 ")") ll_four_on)
				(n2 ,(cat "Q → pNat " pos " ∧ pNat " p4) (by taut np on)) (le ,(cat "Q → ¬ paLT " p4 " " pos) (by taut np on)) (n3 ,(cat "Q → pNat O ∧ (pNat " pos " ∧ pNat " p4 ")") (by taut np on))
				(iv ,(cat "Q → ll_inv M O " pos " C Z S Z") (by taut st d0)) (is "Q → is_set S" (by taut st d0))))
		(rule F ll_known_entry ((Q wff) (M N A O B C Z S L K V l class) ,@known) "Q → pNat l ∧ paLT l Z → ll_entry N C l = ll_entry M C l"
			`(:steps
				,wide ,(car opened) ,@state-ground (bs ,(cat "Q → " (base w2)) (ll_base mm gr x s2))
				(e ,(cat "((yi_memory M ∧ yi_memory N) ∧ ((" lay " ∧ ya_area M A blc_size_arena) ∧ " piece ")) ∧ ((pNat l ∧ paLT l Z) ∧ ya_same_but M N " w1 ") → ll_entry N C l = ll_entry M C l") ll_moved_entry)
				(by taut bs s e)))
		(rule F ll_known_state ((Q wff) (M N A O B C Z S L K V class) (bound a l set) ,@known) "Q → ll_state N A O B C Z S"
			`(:steps
				,wide ,@facts
				(o1 ,(cat "Q → pNat a ∧ (¬ paLT a O ∧ paLT a " pos ") → ¬ a ∈ " w1 " ∧ ¬ a ∈ " w2) (ll_out_kept mm gr x s2))
				(o ,(cat "Q → pNat a ∧ (¬ paLT a O ∧ paLT a " pos ") → ¬ a ∈ " w1) (by taut o1))
				(e1 "Q → pNat l ∧ paLT l Z → ll_entry N C l = ll_entry M C l" (ll_known_entry ,@given-names s v w))
				(e "Q → (pNat l ∧ paLT l Z) ∧ ¬ l = Z → ¬ l = Z ∧ ll_entry N C l = ll_entry M C l" (by taut e1))
				(i ,(cat "Q → ll_inv N O " p4 " C Z S Z") (!! ll_inv_same a l n3 le s o e iv))
				(ll_state_next ,@given-names s2 is i)))
		(rule F ll_known_less ((Q wff) (M N A O B C Z S L K V class) (bound a l y u t set) ,@known) (cat "Q → ll_less N " npos " S M " pos " S O B C Z")
			(let ((r (cat "(Q ∧ ll_fits N O " p4 " B C Z S u t)")))
				`(:steps
					,wide ,@facts
					(o1 ,(cat "Q → pNat a ∧ (¬ paLT a O ∧ paLT a " pos ") → ¬ a ∈ " w1 " ∧ ¬ a ∈ " w2) (ll_out_kept mm gr x s2))
					(o ,(cat r " → pNat a ∧ (¬ paLT a O ∧ paLT a " pos ") → ¬ a ∈ " w1) (by taut o1))
					(e1 "Q → pNat l ∧ paLT l Z → ll_entry N C l = ll_entry M C l" (ll_known_entry ,@given-names s v w))
					(c "ll_entry N C l = ll_entry M C l → (ll_set (ll_entry N C l) y ↔ ll_set (ll_entry M C l) y)" (by congr))
					(e ,(cat r " → (pNat l ∧ paLT l Z) ∧ ll_set (ll_entry M C l) y → ll_set (ll_entry N C l) y ∨ pair l y ∈ t") (by taut e1 c))
					(h ,(cat r " → ll_fits N O " p4 " B C Z S u t") anr)
					(f ,(cat r " → ll_fits M O " pos " B C Z S u t") (!! ll_fits_same a l y (yz_lift n2) (yz_lift le) h (yz_lift s) o e))
					(m ,(cat npos " = " p4 " → (ll_fits N O " npos " B C Z S u t ↔ ll_fits N O " p4 " B C Z S u t)") ll_fits_moved)
					(k ,(cat "Q → ll_fits N O " npos " B C Z S u t → ll_fits M O " pos " B C Z S u t") (by taut f m p))
					(!! ll_less_of u t k))))
		(rule F ll_known_has ((Q wff) (M N A O B C Z S L K V class) (bound a b i j u t set) ,@known) (cat "Q → ll_has N " npos " S O B C Z " pos " L K")
			(let ((r (cat "(Q ∧ ll_fits N O " p4 " B C Z S u t)")))
				`(:steps
					,wide ,@facts
					(sp ,(cat "Q → ll_spots M O " pos " Z S") (by taut iv (ll_inv M O (yp_field M A blf_pos) C Z S Z)))
					(q1 ,(cat "seq_win " pos " u4 a → ((pNat " pos " ∧ pNat O) ∧ pNat " p4 ") ∧ (paLT O " pos " ∧ ¬ paLT " p4 " " p4 ") → pNat a ∧ (¬ paLT a O ∧ paLT a " p4 ")") ll_win_in)
					(q2 ,(cat "seq_win " pos " u4 a → pNat " pos " → ¬ paLT a " pos) ll_win_from)
					(q3 ,(cat "ll_spots M O " pos " Z S ∧ (pNat " pos " ∧ pNat a) → a ∈ ll_holes S → paLT a " pos) ll_hole_low)
					(q4 ,(cat "ll_fits N O " p4 " B C Z S u t → (pNat a ∧ (¬ paLT a O ∧ paLT a " p4 ")) ∧ ¬ a ∈ ll_holes S → (pr a b ∈ u ↔ pr a b ∈ N)") ll_fits_octet)
					(q5 ,(cat "Q → seq_win " pos " u4 a → (pNat a ∧ (¬ paLT a O ∧ paLT a " p4 ")) ∧ ¬ a ∈ ll_holes S") (by taut np on lo sp q1 q2 q3))
					(q6 ,(cat r " → seq_win " pos " u4 a → (pr a b ∈ u ↔ pr a b ∈ N)") (by taut q5 q4))
					(y1 ,(cat r " → pNat " pos) (by taut np))
					(z ,(cat r " → yw_low u " pos " u4 (ll_value B V " pos " K)") (!! ll_low_octets a b i j y1 q6 (yz_lift w)))
					(e1 "Q → pNat L ∧ paLT L Z → ll_entry N C L = ll_entry M C L" (ll_known_entry ,@given-names s v w))
					(c "ll_entry N C L = ll_entry M C L → (ll_set (ll_entry N C L) V ↔ ll_set (ll_entry M C L) V)" (by congr))
					(sv "ll_set (ll_entry M C L) V → pNat V ∧ ll_entry M C L = pAdd (pAdd V V) u1" Lid) (y2 "pNat V → is_set V" yn_number) (y3 "pNat L → is_set L" yn_number)
					(lb ,(cat "is_set V → is_set L → ll_fits N O " p4 " B C Z S u t → (pNat L ∧ paLT L Z) ∧ ll_set (ll_entry N C L) V → pair L V ∈ t") ll_label)
					(se "Q → ll_set (ll_entry N C L) V ∧ (is_set V ∧ is_set L)" (by taut x e1 c v sv y2 y3))
					(f ,(cat "is_set V → pair L V ∈ t ∧ yw_low u " pos " u4 (ll_value B V " pos " K) → ll_filled u B Z t " pos " L K") ll_filled_of)
					(m ,(cat npos " = " p4 " → (ll_fits N O " npos " B C Z S u t ↔ ll_fits N O " p4 " B C Z S u t)") ll_fits_moved)
					(k ,(cat "Q → ll_fits N O " npos " B C Z S u t → ll_filled u B Z t " pos " L K") (by taut z lb se f m p x))
					(!! ll_has_of u t k))))
		(rule F ll_known_at ((Q wff) (M N A O B C Z S L K V class) (bound a b i j l y u t set) ,@known) "Q → ll_after M N A O B C Z S L K"
			`(:steps
				(d ,(cat "ll_state M A O B C Z S → " (state "M" "S" pos)) Lid)
				(r1 "Q → ll_state N A O B C Z S" (!! ll_known_state a l ,@given-names s v w))
				(r2 ,(cat "Q → ll_less N " npos " S M " pos " S O B C Z") (!! ll_known_less a l y u t ,@given-names s v w))
				(r3 ,(cat "Q → ll_has N " npos " S O B C Z " pos " L K") (!! ll_known_has a b i j u t ,@given-names s v w))
				(f ,(cat "is_set S → (ll_state N A O B C Z S ∧ ll_less N " npos " S M " pos " S O B C Z) ∧ (S ⊆ S ∧ ll_has N " npos " S O B C Z " pos " L K) → ll_after M N A O B C Z S L K") ll_after_of)
				(r4 "Q → S ⊆ S" rl_refl)
				(by taut d r1 r2 r3 r4 f st)))
		(rule F pub ll_known ((Q wff) (M N A O B C Z S L K V class) ,@known) "Q → ll_after M N A O B C Z S L K" '(!! ll_known_at a b i j l y u t mm st x p g s v w))

		# --It isn't known: the 4 octets link to the last site, and are the new last one
		(define unknown
			`(,@given (s ,(cat "Q → ya_same_but M N " w2)) (k "Q → K = mz ∨ K = u1") (kl ,(cat "Q → ll_link O (ll_site S L) " old)) (w ,(cat "Q → yw_low N " pos " u4 (pAdd " old " K)"))
				(v ,(cat "Q → pNat " new " ∧ pAdd " new " (pAdd O O) = pAdd " pos " " pos))))
		(define all '(mm st x p g s k kl w v))
		(rule F ll_flag_set ((K class)) "K = mz ∨ K = u1 → is_set K"
			`(:steps (n1 "pNat u1" ,(bkM-nat 1)) (n0 "pNat mz" pZeroNat) (c0 "K = mz → (pNat K ↔ pNat mz)" (by congr)) (c1 "K = u1 → (pNat K ↔ pNat u1)" (by congr)) (s "pNat K → is_set K" yn_number) (by taut n1 n0 c0 c1 s)))
		(theorem F ll_below_z ((l Z class)) "pNat Z ∧ paLT l Z → ¬ l = Z"
			(proof (c "l = Z → (paLT l Z ↔ paLT Z Z)" (by congr)) (o "pNat Z → ¬ paLT Z Z" ordIrrefl) (by taut c o)))
		(rule F ll_unknown_entry ((Q wff) (M N A O B C Z S L K l class) ,@unknown) "Q → (pNat l ∧ paLT l Z) ∧ ¬ l = L → ll_entry N C l = ll_entry M C l"
			`(:steps
				,(car opened) ,@state-ground (bs ,(cat "Q → " (base w2)) (ll_base mm gr x s))
				(e ,(cat "((yi_memory M ∧ yi_memory N) ∧ ((" lay " ∧ ya_area M A blc_size_arena) ∧ " piece ")) ∧ (((pNat L ∧ paLT L Z) ∧ ya_same_but M N " w2 ") ∧ ((pNat l ∧ paLT l Z) ∧ ¬ l = L)) → ll_entry N C l = ll_entry M C l") ll_moved_others)
				(by taut bs e)))
		# the sites are below `pos`, so the new one is the last one of its label
		(theorem F ll_site_before ((P p class)) "(pNat P ∧ pNat p) ∧ ¬ paLT P (pAdd p u4) → paLT p P" (proof (by lia :cert ((0 1)))))
		(rule F ll_site_low ((Q wff) (M O P Z S L class) (z set) (bound l k set) (sl "Q → is_set L") (np "Q → pNat P") (sp "Q → ll_spots M O P Z S")) "Q ∧ z ∈ ll_site S L → paLT z P"
			`(:steps
				(p0 "ll_spots M O P Z S → pair z (pair l k) ∈ S → ll_spot M O P Z S z l k" ll_spots_at)
				(p1 "ll_spot M O P Z S z l k → (((pNat z ∧ pNat l) ∧ (paLT O z ∧ ¬ paLT P (pAdd z u4))) ∧ (k = mz ∨ k = u1))" ll_spot_head)
				(b "(pNat P ∧ pNat z) ∧ ¬ paLT P (pAdd z u4) → paLT z P" ll_site_before)
				(h "pair z (pair l k) ∈ S → Q → paLT z P" (by taut np sp p0 p1 b))
				(!! ll_site_use l k sl h)))
		(rule F ll_unknown_link ((Q wff) (M N A O B C Z S L K class) (bound l q z set) ,@unknown) (cat "Q → ll_link O (ll_site " added " L) " new)
			`(:steps
				,@facts
				(ks "K = mz ∨ K = u1 → is_set K" ll_flag_set) (y3 "pNat L → is_set L" yn_number)
				(sp ,(cat "Q → ll_spots M O " pos " Z S") (by taut iv (ll_inv M O (yp_field M A blf_pos) C Z S Z)))
				(n ,(cat "Q → pNat " pos " ∧ (is_set L ∧ is_set K)") (by taut np x y3 k ks))
				(b ,(cat "Q ∧ z ∈ ll_site S L → paLT z " pos) (!! ll_site_low l q (yz_left (yz_right n)) (yz_left n) sp))
				(t ,(cat "Q → ll_top (ll_site " added " L) " pos) (!! ll_add_top z n b))
				(j ,(cat "ll_top (ll_site " added " L) " pos " ∧ (pNat " new " ∧ pAdd " new " (pAdd O O) = pAdd " pos " " pos ") → ll_link O (ll_site " added " L) " new) ll_link_of)
				(j1 ,(cat "Q → ll_link O (ll_site " added " L) " new) (by taut t v j))
				j1))
		(rule F ll_unknown_top ((Q wff) (M N A O B C Z S L K class) (bound l q z set) ,@unknown) (cat "Q → ll_named O (ll_site " added " L) " new)
			`(:steps
				(j1 ,(cat "Q → ll_link O (ll_site " added " L) " new) (!! ll_unknown_link l q z ,@all))
				(a ,(cat "Q → (∃ l ll_set " new " l ∧ ∀ z ¬ z ∈ ll_site " added " L) ∨ ll_link O (ll_site " added " L) " new) (by taut j1))
				a))
		(rule F ll_unknown_state ((Q wff) (M N A O B C Z S L K class) (bound a l q z set) ,@unknown) (cat "Q → ll_state N A O B C Z " added)
			`(:steps
				,@facts
				(ks "K = mz ∨ K = u1 → is_set K" ll_flag_set) (y3 "pNat L → is_set L" yn_number) (dz "pNat Z ∧ paLT l Z → ¬ l = Z" ll_below_z)
				(o1 ,(cat "Q → pNat a ∧ (¬ paLT a O ∧ paLT a " pos ") → ¬ a ∈ " w1 " ∧ ¬ a ∈ " w2) (ll_out_kept mm gr x s))
				(o ,(cat "Q → pNat a ∧ (¬ paLT a O ∧ paLT a " pos ") → ¬ a ∈ " w2) (by taut o1))
				(e1 "Q → (pNat l ∧ paLT l Z) ∧ ¬ l = L → ll_entry N C l = ll_entry M C l" (ll_unknown_entry ,@all))
				(e "Q → (pNat l ∧ paLT l Z) ∧ ¬ l = L → ¬ l = Z ∧ ll_entry N C l = ll_entry M C l" (by taut e1 dz lo))
				(ro ,(cat "pNat " pos " → ¬ paLT " pos " " pos) ordIrrefl) (rr ,(cat "Q → ¬ paLT " pos " " pos) (by taut np ro))
				(n4 ,(cat "Q → pNat O ∧ (pNat " pos " ∧ pNat " pos ")") (by taut np))
				(i1 ,(cat "Q → ll_inv N O " pos " C Z S L") (!! ll_inv_same a l n4 rr s o e iv))
				(n5 ,(cat "Q → (pNat O ∧ (pNat " pos " ∧ pNat " p4 ")) ∧ (pNat L ∧ is_set K)") (by taut n3 x k ks))
				(r ,(cat "Q → paLT O " pos " ∧ ¬ paLT " p4 " " p4) (by taut lo np on))
				(ea ,(cat "Q ∧ paLT L Z → ll_link O (ll_site S L) " old " ∧ yw_low N " pos " u4 (pAdd " old " K)") (by taut kl w))
				(eb ,(cat "Q ∧ ¬ paLT L Z → yw_low N " pos " u4 mz") (by taut x))
				(ew "Q → (pNat l ∧ paLT l Z) ∧ ¬ l = L → ¬ l = L ∧ ¬ l = L" (by taut))
				(i2 ,(cat "Q → ll_inv N O " p4 " C Z " added " L") (!! ll_inv_add l n5 r k i1 ea eb ew))
				(nm ,(cat "Q → ll_named O (ll_site " added " L) " new) (!! ll_unknown_top l q z ,@all))
				(i3 ,(cat "Q → ll_inv N O " p4 " C Z " added " Z") (ll_inv_close i2 nm))
				(as ,(cat "is_set (" this ") → is_set S → is_set " added) ll_add_set) (ps ,(cat "is_set (" this ")") ym_pair_set)
				(ss ,(cat "Q → is_set " added) (by taut is as ps))
				(ll_state_next ,@given-names s ss i3)))
		(rule F ll_unknown_less ((Q wff) (M N A O B C Z S L K class) (bound a l y u t set) ,@unknown) (cat "Q → ll_less N " npos " " added " M " pos " S O B C Z")
			(let ((r (cat "(Q ∧ ll_fits N O " p4 " B C Z " added " u t)")))
				`(:steps
					,@facts
					(ks "K = mz ∨ K = u1 → is_set K" ll_flag_set) (y3 "pNat L → is_set L" yn_number)
					(o1 ,(cat "Q → pNat a ∧ (¬ paLT a O ∧ paLT a " pos ") → ¬ a ∈ " w1 " ∧ ¬ a ∈ " w2) (ll_out_kept mm gr x s))
					(o ,(cat r " → pNat a ∧ (¬ paLT a O ∧ paLT a " pos ") → ¬ a ∈ " w2) (by taut o1))
					(e1 "Q → (pNat l ∧ paLT l Z) ∧ ¬ l = L → ll_entry N C l = ll_entry M C l" (ll_unknown_entry ,@all))
					(c "ll_entry N C l = ll_entry M C l → (ll_set (ll_entry N C l) y ↔ ll_set (ll_entry M C l) y)" (by congr))
					(c1 "l = L → (ll_set (ll_entry M C l) y ↔ ll_set (ll_entry M C L) y)" (by congr))
					(c2 "pNat O ∧ ll_set (ll_entry M C L) y → ¬ ll_link O (ll_site S L) (ll_entry M C L)" ll_set_link)
					(e ,(cat r " → (pNat l ∧ paLT l Z) ∧ ll_set (ll_entry M C l) y → ll_set (ll_entry N C l) y ∨ pair l y ∈ t") (by taut e1 c c1 c2 np kl))
					(h ,(cat r " → ll_fits N O " p4 " B C Z " added " u t") anr)
					(n5 ,(cat r " → (pNat " pos " ∧ pNat " p4 ") ∧ (is_set L ∧ is_set K)") (by taut n2 x y3 k ks))
					(le1 ,(cat r " → ¬ paLT " p4 " " p4) (by taut np on))
					(f ,(cat r " → ll_fits M O " pos " B C Z S u t") (!! ll_fits_add a l y n5 le1 h (yz_lift s) o e))
					(m ,(cat npos " = " p4 " → (ll_fits N O " npos " B C Z " added " u t ↔ ll_fits N O " p4 " B C Z " added " u t)") ll_fits_moved)
					(j ,(cat "Q → ll_fits N O " npos " B C Z " added " u t → ll_fits M O " pos " B C Z S u t") (by taut f m p))
					(!! ll_less_of u t j))))
		(rule F ll_fits_site_of ((M O P B C Z S U T I L K class) (bound p l k set)) "is_set I ∧ (is_set L ∧ is_set K) → ll_fits M O P B C Z S U T → pair I (pair L K) ∈ S → ll_filled U B Z T I L K"
			(at-site "ll_fits M O P B C Z S U T → pair p (pair l k) ∈ S → ll_filled U B Z T p l k" "ll_fits M O P B C Z S U T → pair I (pair L K) ∈ S → ll_filled U B Z T I L K" 'll_fits_site))
		(rule F ll_unknown_has ((Q wff) (M N A O B C Z S L K class) (bound q l z u t set) ,@unknown) (cat "Q → ll_has N " npos " " added " O B C Z " pos " L K")
			`(:steps
				,@facts
				(ks "K = mz ∨ K = u1 → is_set K" ll_flag_set) (y3 "pNat L → is_set L" yn_number) (y1 ,(cat "pNat " pos " → is_set " pos) yn_number)
				(ps ,(cat "is_set (" this ")") ym_pair_set) (j0 ,(cat "is_set (" this ") → (" this " ∈ " added " ↔ " this " ∈ S ∨ " this " = " this ")") ll_in_add) (rf ,(cat this " = " this) mEqId)
				(a ,(cat "is_set " pos " ∧ (is_set L ∧ is_set K) → ll_fits N O " npos " B C Z " added " u t → " this " ∈ " added " → ll_filled u B Z t " pos " L K") (!! ll_fits_site_of q l z))
				(j ,(cat "Q → ll_fits N O " npos " B C Z " added " u t → ll_filled u B Z t " pos " L K") (by taut np x k ks y3 y1 ps j0 rf a))
				(!! ll_has_of u t j)))
		(rule F ll_unknown_at ((Q wff) (M N A O B C Z S L K class) (bound a l q z y u t set) ,@unknown) "Q → ll_after M N A O B C Z S L K"
			`(:steps
				(d ,(cat "ll_state M A O B C Z S → " (state "M" "S" pos)) Lid)
				(as ,(cat "is_set (" this ") → is_set S → is_set " added) ll_add_set) (ps ,(cat "is_set (" this ")") ym_pair_set)
				(r1 ,(cat "Q → ll_state N A O B C Z " added) (!! ll_unknown_state a l q z ,@all))
				(r2 ,(cat "Q → ll_less N " npos " " added " M " pos " S O B C Z") (!! ll_unknown_less a l y u t ,@all))
				(r3 ,(cat "Q → ll_has N " npos " " added " O B C Z " pos " L K") (!! ll_unknown_has q l z u t ,@all))
				(f ,(cat "is_set " added " → (ll_state N A O B C Z " added " ∧ ll_less N " npos " " added " M " pos " S O B C Z) ∧ (S ⊆ " added " ∧ ll_has N " npos " " added " O B C Z " pos " L K) → ll_after M N A O B C Z S L K") ll_after_of)
				(j0 ,(cat "is_set a → (a ∈ " added " ↔ a ∈ S ∨ a = " this ")") ll_in_add) (j1 "is_set a" set_is_set) (j2 ,(cat "Q → a ∈ S → a ∈ " added) (by taut j0 j1)) (r4 ,(cat "Q → S ⊆ " added) (!! yk_sub a j2))
				(by taut d as ps r1 r2 r3 r4 f st)))
		(rule F pub ll_unknown ((Q wff) (M N A O B C Z S L K class) ,@unknown) "Q → ll_after M N A O B C Z S L K" '(!! ll_unknown_at a l q z y u t mm st x p g s k kl w v))

		# --The same with the sites and the entries as they are: no site is new but that at `pos`, and no entry gets an address
		(define (more-with s) (cat "((ll_state N A O B C Z " s " ∧ ll_less N " npos " " s " M " pos " S O B C Z) ∧ ((S ⊆ " s " ∧ " s " ⊆ " added ") ∧ ll_has N " npos " " s " O B C Z " pos " L K))"))
		(define same-set "(ll_set (ll_entry N C l) y ↔ ll_set (ll_entry M C l) y)")
		(define same-sets (cat "∀ l ∀ y (pNat l ∧ paLT l Z → " same-set ")"))
		(def F ll_more ((M N A O B C Z S L K class) (dummy h l y set)) wff (cat "(∃ h " (more-with "h") ") ∧ " same-sets))
		(rule F ll_more_at ((M N A O B C Z S L K V class) (v set) (bound h set)) (cat "v = V → " (more-with "V") " → ∃ h " (more-with "h"))
			`(:steps
				(c ,(cat "v = V → (" (more-with "v") " ↔ " (more-with "V") ")") (by congr))
				(i ,(cat "v = V ∧ " (more-with "V") " → " (more-with "v")) (by taut c))
				(j ,(cat "v = V ∧ " (more-with "V") " → ∃ h " (more-with "h")) (by exi i v))
				(by taut j)))
		(rule F ll_more_of ((M N A O B C Z S L K V class) (bound v h set)) (cat "is_set V → " (more-with "V") " → ∃ h " (more-with "h")) '(!! yi_val0 v (!! ll_more_at h)))
		(define in-added
			`((as ,(cat "is_set (" this ") → is_set S → is_set " added) ll_add_set) (ps ,(cat "is_set (" this ")") ym_pair_set)
				(j0 ,(cat "is_set a → (a ∈ " added " ↔ a ∈ S ∨ a = " this ")") ll_in_add) (j1 "is_set a" set_is_set) (j2 ,(cat "Q → a ∈ S → a ∈ " added) (by taut j0 j1)) (r4 ,(cat "Q → S ⊆ " added) (!! yk_sub a j2))))
		(define (more-end v)
			`((f ,(cat "is_set " v " → " (more-with v) " → ∃ h " (more-with "h")) (!! ll_more_of q h))
				(g1 ,(cat "Q → ∃ h " (more-with "h")) (by taut d as ps r1 r2 r3 r4 r5 f st))
				(g2 ,(cat "Q → " same-sets) (!! iald l (!! iald y sy)))
				(g3 ,(cat "Q → (∃ h " (more-with "h") ") ∧ " same-sets) (iand g1 g2))
				g3))
		(define same-entry (λ (l) (cat "ll_entry N C " l " = ll_entry M C " l " → (ll_set (ll_entry N C " l ") y ↔ ll_set (ll_entry M C " l ") y)")))
		(rule F ll_known_more_at ((Q wff) (M N A O B C Z S L K V class) (bound a b i j l y u t q h set) ,@known) "Q → ll_more M N A O B C Z S L K"
			`(:steps
				(d ,(cat "ll_state M A O B C Z S → " (state "M" "S" pos)) Lid) ,@in-added (r5 "Q → S ⊆ S" rl_refl)
				(r1 "Q → ll_state N A O B C Z S" (!! ll_known_state a l ,@given-names s v w))
				(r2 ,(cat "Q → ll_less N " npos " S M " pos " S O B C Z") (!! ll_known_less a l y u t ,@given-names s v w))
				(r3 ,(cat "Q → ll_has N " npos " S O B C Z " pos " L K") (!! ll_known_has a b i j u t ,@given-names s v w))
				(e1 "Q → pNat l ∧ paLT l Z → ll_entry N C l = ll_entry M C l" (ll_known_entry ,@given-names s v w))
				(c ,(same-entry "l") (by congr)) (sy ,(cat "Q → pNat l ∧ paLT l Z → " same-set) (by taut e1 c))
				,@(more-end "S")))
		(rule F ll_unknown_more_at ((Q wff) (M N A O B C Z S L K class) (bound a l q z y u t h set) ,@unknown) "Q → ll_more M N A O B C Z S L K"
			`(:steps
				(d ,(cat "ll_state M A O B C Z S → " (state "M" "S" pos)) Lid) ,@in-added (r5 ,(cat "Q → " added " ⊆ " added) rl_refl)
				(r1 ,(cat "Q → ll_state N A O B C Z " added) (!! ll_unknown_state a l q z ,@all))
				(r2 ,(cat "Q → ll_less N " npos " " added " M " pos " S O B C Z") (!! ll_unknown_less a l y u t ,@all))
				(r3 ,(cat "Q → ll_has N " npos " " added " O B C Z " pos " L K") (!! ll_unknown_has q l z u t ,@all))
				(e1 "Q → (pNat l ∧ paLT l Z) ∧ ¬ l = L → ll_entry N C l = ll_entry M C l" (ll_unknown_entry ,@all))
				(c ,(same-entry "l") (by congr))
				(c1 "l = L → (ll_set (ll_entry M C l) y ↔ ll_set (ll_entry M C L) y)" (by congr)) (c3 "l = L → (ll_set (ll_entry N C l) y ↔ ll_set (ll_entry N C L) y)" (by congr))
				(c2 "pNat O ∧ ll_set (ll_entry M C L) y → ¬ ll_link O (ll_site S L) (ll_entry M C L)" ll_set_link)
				(ln ,(cat "Q → ll_link O (ll_site " added " L) " new) (!! ll_unknown_link l q z ,@all)) (c4 ,(cat "pNat O ∧ ll_set " new " y → ¬ ll_link O (ll_site " added " L) " new) ll_set_link)
				(ft ,(cat q0 " → (yb_bits u40 " pos " ∧ yb_bits u40 O) ∧ ((pNat " pos " ∧ pNat O) ∧ " lay ")") ll_facts) (no "Q → pNat O" (by taut mm st d ft))
				(sy ,(cat "Q → pNat l ∧ paLT l Z → " same-set) (by taut e1 c c1 c2 c3 c4 ln kl no))
				,@(more-end added)))
		(rule F ll_known_more ((Q wff) (M N A O B C Z S L K V class) ,@known) "Q → ll_more M N A O B C Z S L K" '(!! ll_known_more_at a b i j l y u t q h mm st x p g s v w))
		(rule F ll_unknown_more ((Q wff) (M N A O B C Z S L K class) ,@unknown) "Q → ll_more M N A O B C Z S L K" '(!! ll_unknown_more_at a l q z y u t h mm st x p g s k kl w v))
))
