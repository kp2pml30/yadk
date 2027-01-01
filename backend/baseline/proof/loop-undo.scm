# The loop `undo`: the changes from `change` down to the mark G go back to their places. M is the memory at its start, where the changes go up to S, and T the record
#
#   lc_undo_there, _else       the words of a place behind a round, if it is the one of the change or another one
#   lc_undo_change             what layer 1 says of the change that goes back
#   lc_undo_then               what a round leaves of `inv`
#   lc_undo_once, lc_undo      a round, and all of them: the run is at `undo` with the mark
(define-library (backend baseline proof loop-undo)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-add bkM-mul)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof regs-calls) not-below word-bits in-arena field-area apart)
		(only (backend baseline proof loop-inside) keeps-All)
		(only (backend baseline proof loop-gone) run-text)
		(only (backend baseline proof loop-sum) goal at)
		(prefix (only (backend baseline proof loop-save) F) backend/baseline/proof/loop-save:)
		(prefix (only (backend baseline proof loop-arm-steps) F) backend/baseline/proof/loop-arm-steps:)
		(prefix (only (backend baseline proof loop-undone) F) backend/baseline/proof/loop-undone:))
	(export F undo-at undo-facts inv-text)
	(begin
		(define F (unit "backend/baseline/proof/loop-undo"))
		(import-unit F backend/baseline/proof/loop-undone:F)
		(import-unit F backend/baseline/proof/loop-save:F)
		(import-unit F backend/baseline/proof/loop-arm-steps:F)
		(define cat string-append)
		(define (word m x) (cat "(yw_get " m " " x ")"))
		(define B "(pAdd A #82504)")
		(define PW (cat "(ym_window " B " #65536)"))
		(define (next x) (cat "(pAdd " x " #8)"))
		(define (third x) (cat "(pAdd " x " #16)"))
		(define (up x) (cat "(pAdd " x " #24)"))
		(define PL (cat "(pAdd " B " (pMul X #16))"))
		(define (both m v w) (cat (word m PL) " = " v " ∧ " (word m (next PL)) " = " w))
		(define (place-off h) (list 82504 148024 8 h))
		(define (place-next h) (list 82512 148032 8 (list 'ya_off_add (bkM-add 82504 8) (bkM-add 148024 8) h (list 'ya_range_num (bkM-nat 8)))))
		(define (far y) (cat "pNat " y " ∧ (¬ " y " = (pAdd B (pMul X #16)) → ¬ paLT (pAdd B (pMul X #16)) (pAdd " y " #16) ∨ ¬ paLT " y " (pAdd (pAdd B (pMul X #16)) #16))"))
		(define (pl x) (cat "(pAdd B (pMul " x " #16))"))
		# a round that wrote V and W to the place P
		(define put-hyps
			'((na "Q → pNat A") (ar "Q → ya_area N A #234752") (mm "Q → yi_memory N ∧ yi_memory O") (s "Q → ya_same_but N O (union_class (ym_window P #16) empty_class)") (w1 "Q → ya_word O P #8 V") (w2 "Q → ya_word O (pAdd P #8) #8 W")
				(pf "Q → ya_off P A #82504 #148024") (dv "Q → yl_div #16 (pAdd A #82504) P") (xn "Q → pNat X ∧ paLT X #4096")))
		(define (got r v) (list 'by 'taut (cat "pg_" r) v))
		(define F
			(add-decls F
				(list
					(lemma 'lc_place_range 'local '((I class)) "pNat I ∧ paLT I #4096 → ya_range I mz #4095" '(z0 "pNat mz" pZeroNat) (list 'n11 "pNat #4095" (bkM-nat 4095)) '(a "pNat I → ¬ paLT I mz" (by lia)) '(b "pNat I ∧ paLT I #4096 → ¬ paLT #4095 I" (by lia :cert ((0 1))))
						'(z "pNat I ∧ paLT I #4096 → (pNat I ∧ (pNat mz ∧ pNat #4095)) ∧ (¬ paLT I mz ∧ ¬ paLT #4095 I)" (by taut z0 n11 a b)) '(y "pNat I ∧ paLT I #4096 → ya_range I mz #4095" z) 'y)
					(lemma 'lc_place_off 'local '((Q wff) (A X class) (na "Q → pNat A") (xn "Q → pNat X ∧ paLT X #4096")) (cat "Q → ya_off " PL " A #82504 #148024")
						(list 'ya_off_add (bkM-add 82504 0) (bkM-add 82504 65520) (list 'ya_off_add (bkM-add 0 82504) (bkM-add 0 82504) '(ya_off_here na) (list 'ya_range_num (bkM-nat 82504)))
							(list 'ya_range_mul (bkM-nat 16) (bkM-mul 0 16) (bkM-mul 4095 16) '(Lsyl lc_place_range xn))))
					# 2 places are the same one or apart
					(lemma 'lc_place_far_1 'local '((B P X class) (bound k set)) (cat "(pNat B ∧ pNat X) → yl_div #16 B P → " (far "P"))
						'(f "finiteNat k → pNat k" indNatCv) (list 'np (cat "pNat B ∧ pNat k → pNat " (pl "k")) '(by lia)) (list 'e (cat "k = X → " (pl "k") " = " (pl "X")) '(by congr))
						(list 'a1 (cat "((pNat B ∧ pNat X) ∧ pNat k) ∧ paLT k X → ¬ paLT " (pl "X") " (pAdd " (pl "k") " #16)") '(by lia :cert ((0 16)))) (list 'a2 (cat "((pNat B ∧ pNat X) ∧ pNat k) ∧ paLT X k → ¬ paLT " (pl "k") " (pAdd " (pl "X") " #16)") '(by lia :cert ((0 16))))
						'(t "(pNat k ∧ pNat X) ∧ (¬ paLT k X ∧ ¬ paLT X k) → k = X" ll_same_number)
						(list 'c (cat (pl "k") " = P → ((" (far (pl "k")) ") ↔ (" (far "P") "))") '(by congr))
						(list 'g (cat "(pNat B ∧ pNat X) ∧ (finiteNat k ∧ " (pl "k") " = P) → " (far "P")) '(by taut f np e a1 a2 t c))
						(list 'h (cat "(pNat B ∧ pNat X) → (∃ k (finiteNat k ∧ " (pl "k") " = P)) → " (far "P")) '(!! opsElim k (exp g)))
						'h)
					(lemma 'lc_place_far 'local '((B P X class)) (cat "(pNat B ∧ pNat X) → yl_div #16 B P → " (far "P")) '(!! lc_place_far_1 k))
					(lemma 'lc_apart_16 'local '((P R class)) "(pNat P ∧ pNat R) ∧ (¬ paLT R (pAdd P #16) ∨ ¬ paLT P (pAdd R #16)) → ya_apart P #16 R #8 ∧ ya_apart P #16 (pAdd R #8) #8"
						(list 'n8 "pNat #8" (bkM-nat 8)) (list 'n16 "pNat #16" (bkM-nat 16)) '(r8 "pNat R → pNat (pAdd R #8)" (by lia))
						'(l1 "(pNat P ∧ pNat R) ∧ ¬ paLT P (pAdd R #16) → ¬ paLT P (pAdd R #8)" (by lia :cert ((0 1)))) '(l2 "(pNat P ∧ pNat R) ∧ ¬ paLT P (pAdd R #16) → ¬ paLT P (pAdd (pAdd R #8) #8)" (by lia :cert ((0 1))))
						'(l3 "(pNat P ∧ pNat R) ∧ ¬ paLT R (pAdd P #16) → ¬ paLT (pAdd R #8) (pAdd P #16)" (by lia :cert ((0 1))))
						'(z "(pNat P ∧ pNat R) ∧ (¬ paLT R (pAdd P #16) ∨ ¬ paLT P (pAdd R #16)) → (((pNat P ∧ pNat #16) ∧ (pNat R ∧ pNat #8)) ∧ (¬ paLT R (pAdd P #16) ∨ ¬ paLT P (pAdd R #8))) ∧ (((pNat P ∧ pNat #16) ∧ (pNat (pAdd R #8) ∧ pNat #8)) ∧ (¬ paLT (pAdd R #8) (pAdd P #16) ∨ ¬ paLT P (pAdd (pAdd R #8) #8)))"
							(by taut n8 n16 r8 l1 l2 l3))
						'(y "(pNat P ∧ pNat R) ∧ (¬ paLT R (pAdd P #16) ∨ ¬ paLT P (pAdd R #16)) → ya_apart P #16 R #8 ∧ ya_apart P #16 (pAdd R #8) #8" z) 'y)
					(lemma 'lc_undo_there 'local (append '((Q wff) (N O A P X V W class)) put-hyps) (cat "Q ∧ P = " PL " → " (both "O" "V" "W"))
						(list 'a1 "Q → ya_area O P #8" (list 'ya_area_same 's (in-arena (place-off 'pf) 'ar))) (list 'a2 "Q → ya_area O (pAdd P #8) #8" (list 'ya_area_same 's (in-arena (place-next 'pf) 'ar)))
						'(p1 "yi_memory O ∧ ya_area O P #8 → ya_word O P #8 V → yw_get O P = V" yp_get) '(p2 "yi_memory O ∧ ya_area O (pAdd P #8) #8 → ya_word O (pAdd P #8) #8 W → yw_get O (pAdd P #8) = W" yp_get)
						(list 'c (cat "P = " PL " → ((yw_get O P = V ∧ yw_get O (pAdd P #8) = W) ↔ (" (both "O" "V" "W") "))") '(by congr))
						'(by taut a1 a2 p1 p2 c mm w1 w2))
					(lemma 'lc_undo_else 'local (append '((Q wff) (N O A P X V W class)) put-hyps) (cat "Q ∧ ¬ P = " PL " → " (both "O" (word "N" PL) (word "N" (next PL))))
						(list 'po (cat "Q → ya_off " PL " A #82504 #148024") '(lc_place_off na xn)) (list 'nB (cat "pNat A → pNat " B) '(by lia)) (list 'nL (cat "pNat A ∧ pNat X → pNat " PL) '(by lia))
						(list 'fa (cat "(pNat " B " ∧ pNat X) → yl_div #16 " B " P → pNat P ∧ (¬ P = " PL " → ¬ paLT " PL " (pAdd P #16) ∨ ¬ paLT P (pAdd " PL " #16))") 'lc_place_far)
						(list 'f2 (cat "(pNat P ∧ pNat " PL ") ∧ (¬ paLT " PL " (pAdd P #16) ∨ ¬ paLT P (pAdd " PL " #16)) → ya_apart P #16 " PL " #8 ∧ ya_apart P #16 " (next PL) " #8") 'lc_apart_16)
						(list 'a (cat "Q ∧ ¬ P = " PL " → ya_apart P #16 " PL " #8 ∧ ya_apart P #16 " (next PL) " #8") '(by taut na xn nB nL fa f2 dv))
						(list 'iand (list 'rl_get_same '(yz_lift mm) (list 'yz_lift (in-arena (place-off 'po) 'ar)) '(yz_lift s) '(ya_out_and (Lsyl anl a) ya_out_none))
							(list 'rl_get_same '(yz_lift mm) (list 'yz_lift (in-arena (place-next 'po) 'ar)) '(yz_lift s) '(ya_out_and (Lsyl anr a) ya_out_none))))
					(lemma 'lc_back_24 'local '((Y class)) "yb_bits #64 (pAdd Y #24) ∧ pNat Y → yb_bits #64 Y ∧ yw_sub #64 (pAdd Y #24) #24 = Y"
						'(l "pNat Y → ¬ paLT (pAdd Y #24) Y" (by lia)) '(b "(yb_bits #64 (pAdd Y #24) ∧ pNat Y) ∧ ¬ paLT (pAdd Y #24) Y → yb_bits #64 Y" yz_less_bits) (list 'c "yb_bits #64 #24" (word-bits 24)) '(e "pAdd Y #24 = pAdd Y #24" mEqId)
						'(k "(yb_bits #64 (pAdd Y #24) ∧ yb_bits #64 #24) ∧ (yb_bits #64 Y ∧ pAdd Y #24 = pAdd Y #24) → yw_sub #64 (pAdd Y #24) #24 = Y" yw_sub_known) '(by taut l b c e k)))))

		# --The change at Y
		(define (change m y) (cat "(¬ paLT " (word m y) " " B " ∧ ¬ paLT (pAdd A #148040) (pAdd " (word m y) " #16)) ∧ (yl_div #16 " B " " (word m y) " ∧ yv_kind " (word m (next y)) " " (word m (third y)) " (natv Z))"))
		(define same3 (cat "yw_get N Y = yw_get M Y ∧ (yw_get N (pAdd Y #8) = yw_get M (pAdd Y #8) ∧ yw_get N (pAdd Y #16) = yw_get M (pAdd Y #16))"))
		(define where '(ws "Q → (((pNat A ∧ pNat C) ∧ (pNat J ∧ pNat S)) ∧ (pNat End ∧ yl_div #24 J S)) ∧ ((¬ paLT J C ∧ ¬ paLT S J) ∧ (¬ paLT J (pAdd A #234752) ∧ ¬ paLT End S))"))
		(define log '(cg "Q → yj_changes M A (natv Z) J S"))
		(define here '((yd "Q → yl_div #24 J Y") (yl "Q → ¬ paLT S (pAdd Y #24)")))
		(define F
			(add-decls F
				(list
					(lemma 'lc_undo_change 'local (append '((Q wff) (M N A C Z J S End Y class) (bound r j set)) (append (list where log '(al "Q → yv_alike M N J S")) here)) (cat "Q → " (change "N" "Y"))
						'(o "yj_changes M A (natv Z) J S → (yv_inside r #24 J S ∧ yl_div #24 J r → yj_change M A (natv Z) r)" (by inst (yj_changes M A (natv Z) J S) r))
						'(ny "pNat J → yl_div #24 J Y → pNat Y ∧ ¬ paLT Y J" (!! lc_div_low j)) '(nY "Q → pNat Y ∧ ¬ paLT Y J" (by taut ws yd ny)) '(i "Q → yv_inside Y #24 J S" (yv_inside_is (Lsyl anl nY) (Lsyl anr nY) yl))
						'(c1 "r = Y → (yv_inside r #24 J S ↔ yv_inside Y #24 J S)" (by congr)) '(c2 "r = Y → (yl_div #24 J r ↔ yl_div #24 J Y)" (by congr)) '(c3 "r = Y → (yj_change M A (natv Z) r ↔ yj_change M A (natv Z) Y)" (by congr))
						'(k "Q ∧ (finiteNat r ∧ r = Y) → yj_change M A (natv Z) Y" (by taut cg o i yd c1 c2 c3)) '(h "Q → yj_change M A (natv Z) Y" (!! opsUseNat r (Lsyl anl nY) k)) (list 'u (cat "yj_change M A (natv Z) Y → " (change "M" "Y")) 'Lid)
						'(js "Q → yl_div #24 J J" (lc_div_self (by taut ws))) '(q "Q → (pNat J ∧ yl_div #24 J J) ∧ (yl_div #24 J S ∧ ¬ paLT S J)" (by taut ws js))
						'(ci "lc_change J S Y ↔ yl_div #24 J Y ∧ paLT Y S" lc_change_is) '(lt "(pNat Y ∧ pNat S) ∧ ¬ paLT S (pAdd Y #24) → paLT Y S" (by lia :cert ((0 1))))
						(list 'od (cat "Q → lc_change J S Y → " same3) '(lc_old_same q al)) (list 'sm (cat "Q → " same3) '(by taut od ci lt yd yl nY ws))
						(list 'c (cat same3 " → ((" (change "N" "Y") ") ↔ (" (change "M" "Y") "))") '(by congr anl (Lsyl anl anr) (Lsyl anr anr)))
						'(by taut h u sm c))
					(lemma 'lc_undo_alike 'local (list '(Q wff) '(M N A C J S End class) where '(mm "Q → yi_memory M ∧ yi_memory N") '(pc "Q → yv_piece M C End") (list 's (cat "Q → ya_same_but M N " PW))) "Q → yv_alike M N J S"
						(list 'sw (cat "Q → ya_same_but M N (union_class " PW " empty_class)") '(ya_same_wider (yz_always yp_left) s)) (list 'nB (cat "pNat A → pNat " B) '(by lia))
						(list 'l (cat "(pNat J ∧ pNat A) ∧ ¬ paLT J (pAdd A #234752) → ¬ paLT J (pAdd " B " #65536)") '(by lia :cert ((0 1))))
						(list 'yv_alike_of '(Lsyl anl mm) '(Lsyl anr mm) 'sw 'pc '(by taut ws) '(by taut ws) '(by taut ws) (list 'yv_clear_below (bkM-nat 65536) '(by taut ws nB) '(by taut ws l) 'yv_clear_none))))))

		# --A round
		(define (inv-text y m) (cat "(yi_memory " m " ∧ (ya_same_but M " m " " PW " ∧ lc_undone M " m " A J S " y "))"))
		(define old (list '(m0 "Q → yi_memory M") '(am "Q → ya_area M A #234752") '(pc "Q → yv_piece M C End") where log))
		(define P (word "N" "Y"))
		(define (wrote y) (cat "(yi_memory O ∧ (ya_same_but N O (union_class (ym_window " (word "N" y) " #16) empty_class) ∧ (ya_word O " (word "N" y) " #8 " (word "N" (next y)) " ∧ ya_word O " (next (word "N" y)) " #8 " (word "N" (third y)) ")))"))
		(define in-place "(Q ∧ word_below u1000 x)")
		(define PX "(pAdd (pAdd A #82504) (pMul x #16))")
		(define place "(yp_place_of A x)")
		(define (words m x v w) (cat (word m x) " = " v " ∧ " (word m (cat "(pAdd " x " u8)")) " = " w))
		(define F
			(add-decls F
				(list
					(let ((up1 (λ (h) (list 'yz_lift h))))
						(define facts (append (map up1 '(na aN mm so w1 w2 pf)) '((yz_lift (Lsyl anl (Lsyl anr ch))) xb)))
						(lemma 'lc_undo_then 'local
							(append '((Q wff) (M N O A C Z J S End Y class) (bound t x k v g e j r set)) (append old (append here (list (list 'iv (cat "Q → " (inv-text "(pAdd Y #24)" "N"))) (list 'wr (cat "Q → " (wrote "Y")))))))
							(cat "Q → " (inv-text "Y" "O"))
							'(na "Q → pNat A" (by taut ws)) '(mm "Q → yi_memory N ∧ yi_memory O" (iand (Lsyl anl iv) (Lsyl anl wr))) (list 'sN (cat "Q → ya_same_but M N " PW) '(Lsyl (Lsyl anl anr) iv)) (list 'so (cat "Q → ya_same_but N O (union_class (ym_window " P " #16) empty_class)") '(Lsyl (Lsyl anl anr) wr))
							(list 'w1 (cat "Q → ya_word O " P " #8 " (word "N" (next "Y"))) '(Lsyl (Lsyl anl (Lsyl anr anr)) wr)) (list 'w2 (cat "Q → ya_word O " (next P) " #8 " (word "N" (third "Y"))) '(Lsyl (Lsyl anr (Lsyl anr anr)) wr))
							'(aN "Q → ya_area N A #234752" (ya_area_same sN am)) '(al "Q → yv_alike M N J S" (lc_undo_alike ws (iand m0 (Lsyl anl iv)) pc sN)) (list 'ch (cat "Q → " (change "N" "Y")) '(!! lc_undo_change r j ws cg al yd yl))
							# the place P
							(list 'nB (cat "pNat A → pNat " B) '(by lia)) '(z0 "pNat mz" pZeroNat) (list 'fa (cat "(pNat " B " ∧ pNat mz) → yl_div #16 " B " " P " → pNat " P " ∧ (¬ " P " = (pAdd " B " (pMul mz #16)) → ¬ paLT (pAdd " B " (pMul mz #16)) (pAdd " P " #16) ∨ ¬ paLT " P " (pAdd (pAdd " B " (pMul mz #16)) #16))") 'lc_place_far)
							(list 'nP (cat "Q → pNat " P) '(by taut na nB z0 fa ch)) (list 'l5 (cat "(pNat A ∧ pNat " P ") ∧ ¬ paLT (pAdd A #148040) (pAdd " P " #16) → ¬ paLT (pAdd A #148024) " P) '(by lia :cert ((0 1))))
							(list 'l6 (cat "(pNat A ∧ pNat " P ") ∧ ¬ paLT " P " " B " → ¬ paLT " P " (pAdd " B " mz)") '(by lia :cert ((0 1)))) (list 'l7 (cat "(pNat A ∧ pNat " P ") ∧ ¬ paLT (pAdd A #148040) (pAdd " P " #16) → ¬ paLT (pAdd " B " #65520) " P) '(by lia :cert ((0 1))))
							(list 'pf (cat "Q → ya_off " P " A #82504 #148024") (list 'yv_off 'nP 'na (bkM-nat 82504) (bkM-nat 148024) '(by taut ch) '(by taut ch nP na l5)))
							(list 'pg (cat "Q → ya_off " P " " B " mz #65520") (list 'yv_off 'nP '(by taut na nB) (bkM-nat 0) (bkM-nat 65520) '(by taut ch nP na l6) '(by taut ch nP na l7)))
							(list 'in (cat "Q → (union_class (ym_window " P " #16) empty_class) ⊆ " PW) (list 'yz_into_and (list 'rl_window_in (list 'iani (bkM-nat 65536) (bkM-nat 16)) (bkM-add 65520 16) (not-below 65536 65536) 'pg) 'yz_into_none))
							(list 'sO (cat "Q → ya_same_but M O " PW) '(ya_same_wider (yz_into_and in rl_refl) (ya_same_then sN so))) (list 'sW (cat "Q → ya_same_but N O " PW) '(ya_same_wider in so))
							# the changes below Y
							'(ny "pNat J → yl_div #24 J Y → pNat Y ∧ ¬ paLT Y J" (!! lc_div_low j)) '(nY "Q → pNat Y ∧ pNat J" (by taut ws yd ny)) '(ir "pNat J → ¬ paLT J J" ordIrrefl) '(l8 "(pNat Y ∧ pNat S) ∧ ¬ paLT S (pAdd Y #24) → ¬ paLT S Y" (by lia :cert ((0 1))))
							'(a1 "Q → yv_alike N O J S" (lc_undo_alike ws mm (yv_piece_same sN pc) sW)) '(n4 "Q → (pNat J ∧ pNat S) ∧ (pNat J ∧ pNat Y)" (by taut ws nY)) '(a2 "Q → yv_alike N O J Y" (yv_alike_in n4 a1 (by taut ws ir) (by taut ws nY yl l8)))
							# the words of a place
							(list 'xb (cat in-place " → pNat x ∧ paLT x #4096") '(Lsyl lc_below_nat anr))
							(list 't1 (cat in-place " ∧ " P " = " PX " → " (words "O" PX (word "N" (next "Y")) (word "N" (third "Y")))) (cons 'lc_undo_there facts))
							(list 't2 (cat in-place " ∧ ¬ " P " = " PX " → " (words "O" PX (word "N" PX) (word "N" (next PX)))) (cons 'lc_undo_else facts))
							(list 'n1 (cat in-place " ∧ " P " = " place " → " (words "O" place (word "N" "(pAdd Y blf_change_what)") (word "N" "(pAdd Y blf_change_value)"))) 't1)
							(list 'o1 (cat in-place " ∧ ¬ " P " = " place " → " (words "O" place (word "N" place) (word "N" (cat "(pAdd " place " u8)")))) 't2)
							'(un "Q → lc_undone M O A J S Y" (!! lc_undone_step t x k v g e j r (Lsyl (Lsyl anr anr) iv) (Lsyl anr nY) yd a2 n1 o1))
							'(iand (Lsyl anl wr) (iand sO un)))))))

		# --The blocks
		(define (state m) (cat "yv_state " m " A" run-text))
		(define (undo-at y m) (at "undo" (cat "(yp_4 " y " A T G)") m))
		(define (undo-facts y m) (cat "(" (state m) " ∧ (yv_at_undo " m " A" run-text " " y " A T G ∧ (yb_bits u40 " y " ∧ (yb_bits u40 A ∧ (yb_bits u40 T ∧ yb_bits u40 G)))))"))
		(define program (list '(has "blb_has P") keeps-All '(links "Q → yw_links P L") '(alone "Q → yw_alone L") '(sh "is_set Tr")))
		(define classes '(P L Exit All Ends Tr A In Stop C Z U J H End Source M S T G))
		(define row '(rw "Q → yw_get M (pAdd A #14016) = yw_word L bln_sink_arm"))
		(define down "(yw_sub u40 (pAdd Y #24) #24)")
		(define (given y) (cat "¬ paLT " y " G ∧ (¬ paLT " (word "N" y) " " B " ∧ (¬ paLT (pAdd A #148040) (pAdd " (word "N" y) " #16) ∧ (yl_div #16 " B " " (word "N" y) " ∧ yv_kind " (word "N" (next y)) " " (word "N" (third y)) " (natv Z))))"))
		(define (wrote-o y) (cat "(yi_memory o ∧ (ya_same_but N o (union_class (ym_window " (word "N" y) " #16) empty_class) ∧ (ya_word o " (word "N" y) " #8 " (word "N" (next y)) " ∧ ya_word o " (next (word "N" y)) " #8 " (word "N" (third y)) ")))"))
		(define (E y) (cat "(((Q ∧ ¬ (pAdd Y #24) = G) ∧ " (wrote-o y) ") ∧ " (undo-facts y "o") ")"))
		(define F
			(add-decls F
				(list
					(lemma 'lc_undo_once 'local
						(append (list '(Q wff) (append classes '(N Y class)) '(bound o t x k v g e j r set)) (append program (append old (append here
							(list row '(su "is_set N") '(gn "Q → pNat G ∧ ¬ paLT Y G") (list 'f (cat "Q → " (undo-facts "(pAdd Y #24)" "N"))) (list 'iv (cat "Q → " (inv-text "(pAdd Y #24)" "N")))
								(list 'to (cat "(Q ∧ " (inv-text "Y" "o") ") ∧ " (undo-facts "Y" "o") " → " (undo-at "Y" "o") " ∈ " goal)))))))
						(cat "Q → " (undo-at "(pAdd Y #24)" "N") " ∈ " goal)
						'(na "Q → pNat A" (by taut ws)) '(ny "pNat J → yl_div #24 J Y → pNat Y ∧ ¬ paLT Y J" (!! lc_div_low j)) '(nY "Q → pNat Y" (by taut ws yd ny)) (list 'sN (cat "Q → ya_same_but M N " PW) '(Lsyl (Lsyl anl anr) iv))
						(list 'bk (cat "yb_bits #64 (pAdd Y #24) ∧ pNat Y → yb_bits #64 Y ∧ " down " = Y") 'lc_back_24) (list 'eY (cat "Q → " down " = Y") '(by taut f nY bk))
						'(l1 "(pNat Y ∧ pNat G) ∧ ¬ paLT Y G → paLT G (pAdd Y #24)" (by lia :cert ((0 1)))) '(c0 "(pAdd Y #24) = G → (paLT G (pAdd Y #24) ↔ paLT G G)" (by congr)) '(ir "pNat G → ¬ paLT G G" ordIrrefl) '(nq "Q → ¬ (pAdd Y #24) = G" (by taut nY gn l1 c0 ir))
						'(al "Q → yv_alike M N J S" (lc_undo_alike ws (iand m0 (Lsyl anl iv)) pc sN)) (list 'ch (cat "Q → " (change "N" "Y")) '(!! lc_undo_change r j ws cg al yd yl))
						(list 'cg2 (cat down " = Y → ((" (given down) ") ↔ (" (given "Y") "))") '(by congr)) (list 'gi (cat "Q → ¬ (pAdd Y #24) = G → " (given down)) '(by taut ch gn cg2 eY))
						(list 'sE (cat "Q → ya_same_but M N (union_class " PW " empty_class)") '(ya_same_wider (yz_always yp_left) sN))
						(list 'rN "Q → yw_get N (pAdd A #14016) = yw_word L bln_sink_arm"
							(list 'mEqTrd (list 'rl_get_same '(iand m0 (Lsyl anl iv)) (field-area 14016 'am 'na) 'sE
								(list 'ya_out_and (apart (list 82504 82504 65536 (list 'ya_off_add (bkM-add 0 82504) (bkM-add 0 82504) '(ya_off_here na) (list 'ya_range_num (bkM-nat 82504)))) (list 14016 14016 8 (list 'ya_off_add (bkM-add 0 14016) (bkM-add 0 14016) '(ya_off_here na) (list 'ya_range_num (bkM-nat 14016))))) 'ya_out_none)) 'rw))
						# the next round
						(list 'cE (cat down " = Y → (" (wrote-o down) " ∧ " (undo-facts down "o") " ↔ " (wrote-o "Y") " ∧ " (undo-facts "Y" "o") ")") '(by congr)) (list 'E2 (cat (E down) " → Q ∧ (" (wrote-o "Y") " ∧ " (undo-facts "Y" "o") ")") '(by taut eY cE))
						(list 'i2 (cat (E down) " → " (inv-text "Y" "o"))
							(append '(!! lc_undo_then t x k v g e j r) (append (map (λ (h) (list 'Lsyl h '(Lsyl anl E2))) '(m0 am pc ws cg yd yl iv)) '((Lsyl (Lsyl anl anr) E2)))))
						(list 't1 (cat (E down) " → " (undo-at "Y" "o") " ∈ " goal) '(Lsyl to (iand (iand (Lsyl anl E2) i2) (Lsyl (Lsyl anr anr) E2))))
						(list 'ce (cat down " = Y → " (undo-at down "o") " = " (undo-at "Y" "o")) '(by congr))
						(list 'eq (cat (E down) " → " (undo-at "Y" "o") " ∈ " goal " → " (undo-at down "o") " ∈ " goal) '(Lsyl xElL (opsSym (Lsyl ce (Lsyl eY (Lsyl anl E2))))))
						(list 't2 (cat (E down) " → " (undo-at down "o") " ∈ " goal) '(by taut t1 eq))
						'(!! yu_undo o has keeps links (La1i (iani su sh)) (iand (Lsyl anl iv) f) alone gi rN (Lsyl (lc_no_case nq) anl) t2)))))

		# --All rounds
		(define (at-k k) (cat "(pAdd G (pMul " k " #24))"))
		(define (holds k m) (cat "(¬ paLT S " (at-k k) " ∧ (" (inv-text (at-k k) m) " ∧ " (undo-facts (at-k k) m) ")) → " (undo-at (at-k k) m) " ∈ " goal))
		(define (all-by v k) (cat "∀ " v " (" (holds k v) ")"))
		(define (all k) (all-by "n" k))
		(define old-and (append old (list row '(gn "Q → pNat G ∧ (yl_div #24 J G ∧ ¬ paLT G J)"))))
		(define end (list 'to (cat "(Q ∧ " (inv-text "G" "n") ") ∧ " (undo-facts "G" "n") " → " (undo-at "G" "n") " ∈ " goal)))
		(define (ctx k m) (cat "(¬ paLT S " (at-k k) " ∧ (" (inv-text (at-k k) m) " ∧ " (undo-facts (at-k k) m) "))"))
		(define (of-old by) (map (λ (h) (list 'Lsyl h by)) '(m0 am pc ws cg)))
		(define (of-program by) (list 'has 'keeps (list 'Lsyl 'links by) (list 'Lsyl 'alone by) 'sh))
		(define up-y "(pAdd (pAdd G (pMul y #24)) #24)")
		(define (ctx-at x m) (cat "(¬ paLT S " x " ∧ (" (inv-text x m) " ∧ " (undo-facts x m) "))"))
		(define V (cat "(((Q ∧ pNat y) ∧ (" (all-by "m" "y") ")) ∧ " (ctx "(ms y)" "n") ")"))
		(define by-V '(Lsyl anl (Lsyl anl anl)))
		(define F
			(add-decls F
				(list
					(lemma 'lc_all_at 'local '((bound n set) (p (wff n)) (q wff) (N class) (su "is_set N") (k "p → n = N → q")) "(∀ n p) → q"
						'(e "is_set N → ∃ n n = N" Lid) '(d "(∃ n n = N) ↔ ¬ (∀ n ¬ n = N)" df_ex) '(f "p → ¬ q → ¬ n = N" (by taut k))
						'(a "(∀ n p) → ∀ n (¬ q → ¬ n = N)" (!! alimi n f)) '(b "(∀ n (¬ q → ¬ n = N)) → (∀ n ¬ q) → ∀ n ¬ n = N" (!! ax_4 n)) '(c "¬ q → ∀ n ¬ q" (!! ax_5 n))
						'(by taut su e d a b c))
					(lemma 'lc_undo_up 'local '((G I class)) (cat "pNat G ∧ pNat I → " (at-k "(ms I)") " = (pAdd " (at-k "I") " #24)") '(by lia))
					(lemma 'lc_undo_zero 'local '((G class)) (cat "pNat G → " (at-k "mz") " = G") '(by lia))
					(lemma 'lc_undo_cg 'local (list '(A In Stop C Z U J H End Source M S T G N X Y class)) (cat "X = Y → ((¬ paLT S X ∧ (" (inv-text "X" "N") " ∧ " (undo-facts "X" "N") ")) ↔ (¬ paLT S Y ∧ (" (inv-text "Y" "N") " ∧ " (undo-facts "Y" "N") ")))") '(by congr))
					(lemma 'lc_undo_at_cg 'local (list '(P L Exit All Ends Tr A H End T G N X Y class)) (cat "X = Y → (" (undo-at "X" "N") " ∈ " goal " ↔ " (undo-at "Y" "N") " ∈ " goal ")") '(by congr))
					(lemma 'lc_undo_all_cg 'local (list (append classes '(X Y class)) '(bound n set)) (cat "X = Y → ((" (all "X") ") ↔ (" (all "Y") "))") '(by congr))
					(lemma 'lc_undo_inst 'local (list (append classes '(X N class)) '(bound n set) '(su "is_set N")) (cat "(" (all "X") ") → (" (holds "X" "N") ")")
						(list 'c (cat "n = N → ((" (holds "X" "n") ") ↔ (" (holds "X" "N") "))") '(by congr))
						(list 'k (cat "(" (holds "X" "n") ") → n = N → (" (holds "X" "N") ")") '(by taut c)) '(!! lc_all_at n su k))
					(lemma 'lc_undo_named 'local (list (append classes '(X class)) '(bound n m set)) (cat "(" (all "X") ") → (" (all-by "m" "X") ")") '(!! iald m (!! lc_undo_inst n set_is_set))))))
		(define F
			(add-decls F
				(list
					(lemma 'lc_undo_base 'local (append (list '(Q wff) (append classes '(class)) '(bound n set)) (append old-and (list end))) (cat "Q → " (all "mz"))
						(list 'z (cat "pNat G → " (at-k "mz") " = G") 'lc_undo_zero) (list 'c1 (cat (at-k "mz") " = G → (" (ctx "mz" "n") " ↔ " (ctx-at "G" "n") ")") 'lc_undo_cg)
						(list 'c2 (cat (at-k "mz") " = G → (" (undo-at (at-k "mz") "n") " ∈ " goal " ↔ " (undo-at "G" "n") " ∈ " goal ")") 'lc_undo_at_cg)
						(list 'b (cat "Q → (" (holds "mz" "n") ")") '(by taut gn z c1 c2 to)) '(!! iald n b))
					(lemma 'lc_undo_step 'local (append (list '(Q wff) (append classes '(class)) '(y set) '(bound n m o t x k v g e j r set)) (append program old-and)) (cat "Q ∧ pNat y → (" (all-by "m" "y") ") → (" (all "(ms y)") ")")
						(list 'e0 (cat "pNat G ∧ pNat y → " (at-k "(ms y)") " = " up-y) 'lc_undo_up) (list 'ey (cat V " → " (at-k "(ms y)") " = " up-y) '(by taut gn e0))
						(list 'c1 (cat (at-k "(ms y)") " = " up-y " → (" (ctx "(ms y)" "n") " ↔ " (ctx-at up-y "n") ")") 'lc_undo_cg) (list 'cu (cat V " → " (ctx-at up-y "n")) '(by taut ey c1))
						# the change that goes back now
						(list 'd0 (cat V " → yl_div #24 G " (at-k "y")) '(yv_div_by (Lsyl anr (Lsyl anl anl)) (La1i mEqId))) (list 'd1 (cat "pNat J → yl_div #24 J G → yl_div #24 G " (at-k "y") " → yl_div #24 J " (at-k "y")) '(!! lc_div_then_1 j k))
						(list 'yd (cat V " → yl_div #24 J " (at-k "y")) '(by taut ws gn d0 d1)) (list 'gu (cat "pNat G ∧ pNat y → ¬ paLT " (at-k "y") " G") 'lc_row_up) (list 'gg (cat V " → pNat G ∧ ¬ paLT " (at-k "y") " G") '(by taut gn gu))
						# and those below
						(list 'io (cat "(" (all-by "m" "y") ") → (" (holds "y" "o") ")") '(!! lc_undo_inst m set_is_set))
						(list 'l1 (cat "((pNat G ∧ pNat y) ∧ pNat S) ∧ ¬ paLT S " up-y " → ¬ paLT S " (at-k "y")) '(by lia :cert ((0 1)))) (list 'ly (cat V " → ¬ paLT S " (at-k "y")) '(by taut ws gn cu l1))
						(list 'nx (cat "(" V " ∧ " (inv-text (at-k "y") "o") ") ∧ " (undo-facts (at-k "y") "o") " → " (undo-at (at-k "y") "o") " ∈ " goal) '(by taut io ly))
						(list 'w (cat V " → " (undo-at up-y "n") " ∈ " goal)
							(append '(!! lc_undo_once o t x k v g e j r) (append (of-program by-V) (append (of-old by-V) (list 'yd '(Lsyl anl cu) (list 'Lsyl 'rw by-V) 'set_is_set 'gg '(Lsyl (Lsyl anr anr) cu) '(Lsyl (Lsyl anl anr) cu) 'nx)))))
						(list 'c2 (cat (at-k "(ms y)") " = " up-y " → (" (undo-at (at-k "(ms y)") "n") " ∈ " goal " ↔ " (undo-at up-y "n") " ∈ " goal ")") 'lc_undo_at_cg)
						(list 's (cat "((Q ∧ pNat y) ∧ (" (all-by "m" "y") ")) → (" (holds "(ms y)" "n") ")") '(by taut w ey c2))
						'(exp (!! iald n s)))
					(lemma 'lc_undo_all 'local (append (list '(Q wff) (append classes '(K class)) '(bound n m o i y t x k v g e j r set)) (append program (append old-and (list end)))) (cat "Q → pNat K → " (all "K"))
						(list 'b (cat "Q → " (all "mz")) (append '(!! lc_undo_base n) '(m0 am pc ws cg rw gn to)))
						(list 's1 (cat "Q ∧ pNat y → (" (all-by "m" "y") ") → (" (all "(ms y)") ")") '(!! lc_undo_step n m o t x k v g e j r has keeps links alone sh m0 am pc ws cg rw gn))
						(list 's2 (cat "(" (all "y") ") → (" (all-by "m" "y") ")") '(!! lc_undo_named n m)) (list 's (cat "Q ∧ pNat y → (" (all "y") ") → (" (all "(ms y)") ")") '(by taut s1 s2))
						(list 'h0 (cat "i = mz → ((" (all "i") ") ↔ (" (all "mz") "))") '(!! lc_undo_all_cg n)) (list 'hk (cat "i = K → ((" (all "i") ") ↔ (" (all "K") "))") '(!! lc_undo_all_cg n))
						(list 'hy (cat "i = y → ((" (all "i") ") ↔ (" (all "y") "))") '(!! lc_undo_all_cg n)) (list 'hs (cat "i = ms y → ((" (all "i") ") ↔ (" (all "(ms y)") "))") '(!! lc_undo_all_cg n))
						'(!! interpIndD i y h0 hk hy hs b s))
					(let ((W (cat "(Q ∧ (finiteNat i ∧ " (at-k "i") " = S))")))
						(lemma 'lc_undo 'local
							(append (list '(Q wff) (append classes '(class)) '(bound n m o i y t x k v g e j r q set)) (append program (append old-and (list '(su "is_set M") '(gs "Q → ¬ paLT S G") (list 'f (cat "Q → " (undo-facts "S" "M"))) end))))
							(cat "Q → " (undo-at "S" "M") " ∈ " goal)
							'(d1 "pNat J → yl_div #24 J G → yl_div #24 J S → ¬ paLT S G → yl_div #24 G S" (!! lc_div_rest_1 j k i)) '(d2 "Q → yl_div #24 G S" (by taut ws gn gs d1))
							(list 'u (cat "yl_div #24 G S → ∃ i (finiteNat i ∧ " (at-k "i") " = S)") 'Lid)
							(list 'a (cat W " → pNat i → " (all "i")) (append '(!! lc_undo_all n m o q y t x k v g e j r) (append (of-program 'anl) (append (of-old 'anl) '((Lsyl rw anl) (Lsyl gn anl) (Lsyl to (iand (iand (Lsyl anl (Lsyl anl anl)) (Lsyl anr anl)) anr)))))))
							(list 'io (cat "(" (all "i") ") → (" (holds "i" "M") ")") '(!! lc_undo_inst n su)) '(ni "finiteNat i → pNat i" indNatCv) '(ir "pNat S → ¬ paLT S S" ordIrrefl)
							(list 'st (cat "Q → " (inv-text "S" "M")) '(iand m0 (iand rl_same_self (La1i (!! lc_undone_none t x k v g)))))
							(list 'c1 (cat (at-k "i") " = S → (" (ctx "i" "M") " ↔ " (ctx-at "S" "M") ")") 'lc_undo_cg) (list 'c2 (cat (at-k "i") " = S → (" (undo-at (at-k "i") "M") " ∈ " goal " ↔ " (undo-at "S" "M") " ∈ " goal ")") 'lc_undo_at_cg)
							(list 'kk (cat W " → " (undo-at "S" "M") " ∈ " goal) '(by taut a io ni ir ws st f c1 c2))
							'(!! opsUse i (Lsyl u d2) kk))))))
		))
