# The way of a row through the memory, as 1 relation that is closed under steps
#
#   lc_gone_then               2 ways one after the other
#   lc_gone_grown              windows that no part of the state is in, and output behind `pos`; lc_gone_quiet if `pos` stays
#   lc_gone_assign             `assign`
#   lc_can                     what the contracts want of the areas
#   lc_marks                   what the log has of the branches, at each state of `K`
(define-library (backend baseline proof loop-gone)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-ne)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof states) number-of-block)
		(only (backend baseline proof closed) set-of-block)
		(only (backend baseline proof loop-loose) le)
		(prefix (only (backend baseline proof loop-writes) F) backend/baseline/proof/loop-writes:))
	(export F laid-text state-hyps run-text)
	(begin
		(define F (unit "backend/baseline/proof/loop-gone"))
		(import-unit F backend/baseline/proof/loop-writes:F)
		(define cat string-append)
		(define run-text " In Stop C (natv Z) U J H End Source")
		(define (f m x) (cat "(yp_field " m " A blf_" x ")"))
		(define (laid-text m)
			(cat "(pNat A ∧ (pNat In ∧ (pNat Stop ∧ (pNat C ∧ pNat (natv Z))))) ∧ ((pNat U ∧ (pNat J ∧ (pNat H ∧ (pNat End ∧ (pNat " (f m "change") " ∧ pNat " (f m "pos") "))))) ∧ ((¬ paLT C (pAdd A blc_size_arena) ∧ ¬ paLT U (pAdd C (pMul (natv Z) #8))) ∧ ((¬ paLT " (f m "change") " J ∧ ¬ paLT H "
				(f m "change") ") ∧ ((¬ paLT J " (f m "open") " ∧ ¬ paLT End (pAdd H #64)) ∧ ((¬ paLT " (f m "pos") " (pAdd H #64) ∧ ¬ paLT End " (f m "pos") ") ∧ ((" (f m "opens") " = U ∧ (" (f m "out") " = H ∧ " (f m "blocks") " = C)) ∧ (yl_div blc_size_change J " (f m "change") " ∧ (pNat " (f m "last_block")
				" ∧ ¬ paLT J U))))))))"))
		(define (state-hyps m) (list (list 'm (cat "Q → yi_memory " m)) '(b "Q → yb_bits u40 A") (list 's (cat "Q → yv_state " m " A" run-text))))
		(def F lc_gone ((M N A C U J Z K H B S R class)) wff
			"(lc_calm M N A C U Z K ∧ lc_past M N A J) ∧ (ll_state N A H B C (natv Z) R ∧ ll_less N (yp_field N A blf_pos) R M (yp_field M A blf_pos) S H B C (natv Z))")
		(define room "(pAdd (yp_field M A blf_change) #24)")
		(define apart-text "((pNat P ∧ pNat K) ∧ (pNat R ∧ pNat L)) ∧ ¬ paLT P (pAdd R L)")
		(define F
			(add-decls F
				(list
					(lemma 'lc_gone_then 'local
						(list '(Q wff) '(M N O A C U J Z K H B S R X class) '(bound l v t x k g j set) '(n "Q → pNat A ∧ pNat J") (list 'c (cat "Q → (pNat " (f "M" "change") " ∧ pNat " (f "N" "change") ") ∧ pNat " (f "O" "change")))
							'(h "Q → lc_gone M N A C U J Z K H B S R") '(w "Q → lc_gone N O A C U J Z K H B R X"))
						"Q → lc_gone M O A C U J Z K H B S X"
						'(h1 "Q → (lc_calm M N A C U Z K ∧ lc_past M N A J) ∧ (ll_state N A H B C (natv Z) R ∧ ll_less N (yp_field N A blf_pos) R M (yp_field M A blf_pos) S H B C (natv Z))" h)
						'(w1 "Q → (lc_calm N O A C U Z K ∧ lc_past N O A J) ∧ (ll_state O A H B C (natv Z) X ∧ ll_less O (yp_field O A blf_pos) X N (yp_field N A blf_pos) R H B C (natv Z))" w)
						'(c1 "Q → lc_calm M N A C U Z K" (Lsyl (Lsyl anl anl) h1)) '(e1 "Q → yp_field N A blf_open = yp_field M A blf_open" (lc_kept_open (Lsyl anl n) c1)) '(e2 "Q → yp_field N A blf_opens = yp_field M A blf_opens" (lc_kept_opens (Lsyl anl n) c1))
						'(e3 "Q → (yp_open N A ↔ yp_open M A)" (Lsyl rl_open_is (iand e1 e2))) '(op "Q → yp_open M A → yp_open N A" (by taut e3))
						(list 'nn (cat "Q → (pNat J ∧ pNat " (f "M" "change") ") ∧ (pNat " (f "N" "change") " ∧ pNat " (f "O" "change") ")") '(by taut n c))
						'(p "Q → lc_past M O A J" (!! lc_past_then t x k v g j (Lsyl (Lsyl anr anl) h1) (Lsyl (Lsyl anr anl) w1) nn (lc_kept_gen (Lsyl anl n) c1) op))
						'(q "Q → lc_calm M O A C U Z K" (!! lc_calm_then l v c1 (Lsyl (Lsyl anl anl) w1)))
						'(y "Q → (lc_calm M O A C U Z K ∧ lc_past M O A J) ∧ (ll_state O A H B C (natv Z) X ∧ ll_less O (yp_field O A blf_pos) X M (yp_field M A blf_pos) S H B C (natv Z))"
							(iand (iand q p) (iand (Lsyl (Lsyl anl anr) w1) (ll_less_then (Lsyl (Lsyl anr anr) h1) (Lsyl (Lsyl anr anr) w1)))))
						'(z "Q → lc_gone M O A C U J Z K H B S X" y) 'z)
					(lemma 'lc_gone_grown 'local
						(list '(Q wff) '(M N A C U J Z K H B S W class) '(bound p a t x k v g e f r j set) '(lay "Q → lc_lay M A C U J Z K") '(mm "Q → yi_memory M ∧ yi_memory N") '(s "Q → ya_same_but M N W")
							(list 'i (cat "Q → W ⊆ lc_idle A " (f "M" "change"))) '(ar "Q → ya_area M A blc_size_arena") (list 'sp (cat "Q → ll_spared A C (natv Z) H " (f "M" "pos") " W")) (list 'nn (cat "Q → pNat " (f "N" "pos"))) (list 'up (cat "Q → ¬ paLT " (f "N" "pos") " " (f "M" "pos")))
							(list 'nr (cat "Q → ll_near H " (f "N" "pos"))) '(st "Q → ll_state M A H B C (natv Z) S"))
						"Q → lc_gone M N A C U J Z K H B S S"
						'(b "Q → pNat A" (Lsyl yp_base ar)) (list 's1 (cat "Q → ya_same_but M N (lc_idle A " (f "M" "change") ")") '(ya_same_wider i s)) (list 's2 (cat "Q → ya_same_but M N (lc_loose A " (f "M" "change") ")") '(ya_same_wider (!! lc_idle_loose a b) s1))
						'(c "Q → lc_calm M N A C U Z K" (!! lc_calm_loose p a j v lay mm s2)) '(q "Q → lc_past M N A J" (!! lc_past_idle p a t x k v g e f r lay mm s1))
						'(su "ll_state M A H B C (natv Z) S → (is_set S ∧ ll_ground M A H B C (natv Z)) ∧ (ll_near H (yp_field M A blf_pos) ∧ ll_inv M H (yp_field M A blf_pos) C (natv Z) S (natv Z))" Lid)
						'(g0 "Q → ya_area M A blc_size_arena ∧ ll_ground M A H B C (natv Z)" (by taut ar st su))
						'(l "Q → ll_state N A H B C (natv Z) S ∧ ll_less N (yp_field N A blf_pos) S M (yp_field M A blf_pos) S H B C (natv Z)" (ll_still mm g0 s sp nn up st nr))
						'(y "Q → (lc_calm M N A C U Z K ∧ lc_past M N A J) ∧ (ll_state N A H B C (natv Z) S ∧ ll_less N (yp_field N A blf_pos) S M (yp_field M A blf_pos) S H B C (natv Z))" (iand (iand c q) l))
						'(z "Q → lc_gone M N A C U J Z K H B S S" y) 'z)
					(lemma 'lc_gone_quiet 'local
						(list '(Q wff) '(M N A C U J Z K H B S W class) '(bound p a t x k v g e f r j set) '(lay "Q → lc_lay M A C U J Z K") '(mm "Q → yi_memory M ∧ yi_memory N") '(s "Q → ya_same_but M N W")
							(list 'i (cat "Q → W ⊆ lc_idle A " (f "M" "change"))) '(ar "Q → ya_area M A blc_size_arena") (list 'sp (cat "Q → ll_spared A C (natv Z) H " (f "M" "pos") " W")) (list 'ps (cat "Q → " (f "N" "pos") " = " (f "M" "pos")))
							'(st "Q → ll_state M A H B C (natv Z) S"))
						"Q → lc_gone M N A C U J Z K H B S S"
						'(b "Q → pNat A" (Lsyl yp_base ar)) (list 's1 (cat "Q → ya_same_but M N (lc_idle A " (f "M" "change") ")") '(ya_same_wider i s)) (list 's2 (cat "Q → ya_same_but M N (lc_loose A " (f "M" "change") ")") '(ya_same_wider (!! lc_idle_loose a b) s1))
						'(c "Q → lc_calm M N A C U Z K" (!! lc_calm_loose p a j v lay mm s2)) '(q "Q → lc_past M N A J" (!! lc_past_idle p a t x k v g e f r lay mm s1))
						'(su "ll_state M A H B C (natv Z) S → (is_set S ∧ ll_ground M A H B C (natv Z)) ∧ (ll_near H (yp_field M A blf_pos) ∧ ll_inv M H (yp_field M A blf_pos) C (natv Z) S (natv Z))" Lid)
						'(g0 "Q → ya_area M A blc_size_arena ∧ ll_ground M A H B C (natv Z)" (by taut ar st su))
						'(ft "yi_memory M ∧ (ya_area M A blc_size_arena ∧ ll_ground M A H B C (natv Z)) → (yb_bits u40 (yp_field M A blf_pos) ∧ yb_bits u40 H) ∧ ((pNat (yp_field M A blf_pos) ∧ pNat H) ∧ ll_lay A C (natv Z) H (yp_field M A blf_pos))" ll_facts)
						'(np "Q → pNat (yp_field M A blf_pos)" (by taut mm g0 ft))
						'(c1 "yp_field N A blf_pos = yp_field M A blf_pos → (pNat (yp_field N A blf_pos) ↔ pNat (yp_field M A blf_pos))" (by congr)) '(c2 "yp_field N A blf_pos = yp_field M A blf_pos → (paLT (yp_field N A blf_pos) (yp_field M A blf_pos) ↔ paLT (yp_field M A blf_pos) (yp_field M A blf_pos))" (by congr))
						'(c3 "yp_field N A blf_pos = yp_field M A blf_pos → (ll_near H (yp_field N A blf_pos) ↔ ll_near H (yp_field M A blf_pos))" (by congr)) '(ir "pNat (yp_field M A blf_pos) → ¬ paLT (yp_field M A blf_pos) (yp_field M A blf_pos)" ordIrrefl)
						(list 'nn (cat "Q → pNat " (f "N" "pos")) '(by taut np ps c1)) (list 'up (cat "Q → ¬ paLT " (f "N" "pos") " " (f "M" "pos")) '(by taut np ps c2 ir)) (list 'nr (cat "Q → ll_near H " (f "N" "pos")) '(by taut st su ps c3))
						'(!! lc_gone_grown p a t x k v g e f r j lay mm s i ar sp nn up nr st))
					(lemma 'lc_apart_low 'local '((P K R L class)) (cat apart-text " → ya_apart P K R L") '(by taut (ya_apart P K R L)))
					(lemma 'lc_add_none 'local '((P E class)) "(pNat E ∧ pNat P) ∧ ¬ paLT E P → ¬ paLT E (pAdd P mz)" '(by lia :cert ((0 1))))
					(lemma 'lc_can 'local (append '((Q wff) (M A In Stop C Z U J H End Source class)) (append (state-hyps "M") (list (list 'r (cat "Q → ¬ paLT H " room))))) "Q → rl_can M A mz #24"
						(list 'w (cat "Q → " (laid-text "M")) '(lc_laid_where m b s))
						(list 'sp (cat "yv_state M A" run-text " → yv_piece M A (pAdd A #234752) ∧ yv_piece M C End") (list 'by 'taut '(yv_state M A In Stop C (natv Z) U J H End Source) '(yv_parts M A In Stop C (natv Z) U J H End)))
						'(ar "Q → ya_area M A blc_size_arena" (lw_arena s b)) '(pc "Q → yv_piece M C End" (Lsyl (Lsyl anr sp) s))
						(list 'nz "pNat mz" (bkM-nat 0)) (list 'n24 "pNat #24" (bkM-nat 24)) (list 'n64 "pNat #64" (bkM-nat 64)) (list 'na "pNat blc_size_arena" (bkM-nat 234752)) (list 'n8 "pNat #8" (bkM-nat 8))
						'(a1 "pNat A → pNat blc_size_arena → pNat (pAdd A blc_size_arena)" pAddNat) '(a2 "pNat H → pNat #64 → pNat (pAdd H #64)" pAddNat) (list 'a3 (cat "pNat (yp_field M A blf_change) → pNat #24 → pNat " room) 'pAddNat)
						'(a4 "pNat (natv Z) → pNat #8 → pNat (pMul (natv Z) #8)" pMulNat) '(a5 "pNat C → pNat (pMul (natv Z) #8) → pNat (pAdd C (pMul (natv Z) #8))" pAddNat)
						(list 'g "Q → ((pNat (pAdd A blc_size_arena) ∧ pNat (pAdd H #64)) ∧ (pNat (pAdd (yp_field M A blf_change) #24) ∧ pNat (pAdd C (pMul (natv Z) #8))))" '(by taut w na n64 n24 n8 a1 a2 a3 a4 a5))
						'(u1 "pNat C ∧ pNat (pMul (natv Z) #8) → ¬ paLT (pAdd C (pMul (natv Z) #8)) C" lc_add_up) '(u2 "pNat H ∧ pNat #64 → ¬ paLT (pAdd H #64) H" lc_add_up)
						(list 'l1 (le "C" "(pAdd C (pMul (natv Z) #8))" "U") 'lc_le) (list 'l2 (le "C" "U" "J") 'lc_le) (list 'l3 (le "C" "J" (f "M" "change")) 'lc_le) '(o1 "Q → ¬ paLT (yp_field M A blf_change) C" (by taut w g n8 a4 u1 l1 l2 l3))
						(list 'l4 (le room "H" "(pAdd H #64)") 'lc_le) (list 'l5 (le room "(pAdd H #64)" (f "M" "pos")) 'lc_le) (list 'o2 (cat "Q → ¬ paLT (pAdd H #64) " room) '(by taut w g n64 u2 r l4)) (list 'o3 (cat "Q → ¬ paLT (yp_field M A blf_pos) " room) '(by taut w g o2 l5))
						(list 'l6 (le room "(pAdd H #64)" "End") 'lc_le) (list 'o4 (cat "Q → ¬ paLT End " room) '(by taut w g o2 l6))
						(list 'l7 (le "(pAdd A blc_size_arena)" "C" (f "M" "change")) 'lc_le) '(o5 "Q → ¬ paLT (yp_field M A blf_change) (pAdd A blc_size_arena)" (by taut w g o1 l7))
						(list 'u3 (cat "pNat (yp_field M A blf_change) ∧ pNat #24 → ¬ paLT " room " (yp_field M A blf_change)") 'lc_add_up)
						(list 'l8 (le (f "M" "change") room (f "M" "pos")) 'lc_le) '(o6 "Q → ¬ paLT (yp_field M A blf_pos) (yp_field M A blf_change)" (by taut w g n24 u3 o3 l8))
						(list 'l9 (le "C" (f "M" "change") (f "M" "pos")) 'lc_le) '(o7 "Q → ¬ paLT (yp_field M A blf_pos) C" (by taut w o1 o6 l9)) (list 'l10 (le "(pAdd A blc_size_arena)" (f "M" "change") (f "M" "pos")) 'lc_le) '(o8 "Q → ¬ paLT (yp_field M A blf_pos) (pAdd A blc_size_arena)" (by taut w g o5 o6 l10))
						'(z0 "(pNat End ∧ pNat (yp_field M A blf_pos)) ∧ ¬ paLT End (yp_field M A blf_pos) → ¬ paLT End (pAdd (yp_field M A blf_pos) mz)" lc_add_none)
						'(r1 "Q → ya_area M (yp_field M A blf_pos) mz" (yv_piece_in nz pc (by taut w) o7 (by taut w z0))) '(r2 "Q → ya_area M (yp_field M A blf_change) #24" (yv_piece_in n24 pc (by taut w) o1 o4))
						'(t1 "Q → ya_apart (yp_field M A blf_pos) mz A blc_size_arena" (Lsyl lc_apart_low (by taut w nz na o8))) '(t2 "Q → ya_apart (yp_field M A blf_change) #24 A blc_size_arena" (Lsyl lc_apart_low (by taut w n24 na o5)))
						'(t3 "Q → ya_apart (yp_field M A blf_pos) mz (yp_field M A blf_change) #24" (Lsyl lc_apart_low (by taut w nz n24 o3)))
						'(y "Q → (ya_area M A blc_size_arena ∧ (ya_area M (yp_field M A blf_pos) mz ∧ ya_apart (yp_field M A blf_pos) mz A blc_size_arena)) ∧ (yp_open M A → (ya_area M (yp_field M A blf_change) #24 ∧ ya_apart (yp_field M A blf_change) #24 A blc_size_arena) ∧ ya_apart (yp_field M A blf_pos) mz (yp_field M A blf_change) #24)"
							(iand (iand ar (iand r1 t1)) (exp (yz_lift (iand (iand r2 t2) t3)))))
						'(z "Q → rl_can M A mz #24" y) 'z)
					(lemma 'lc_gone_assign 'local
						(append '((Q wff) (M N A In Stop C Z U J H End Source K B S X W V class) (bound p a t x k v g e f r j n set)) (append (state-hyps "M")
							(list (list 'rm (cat "Q → ¬ paLT H " room)) '(o "Q → yp_field M A blf_open = lc_record_at U K") '(k0 "Q → pNat K") '(xn "Q → sx_isNat X ∧ paLT (natv X) u1000") '(asg "Q → yp_assigned M N A (yp_place_of A (natv X)) W V") (list 'gw (cat "Q → yw_lshr u40 u10 W = " (f "M" "gen")))
								'(st "Q → ll_state M A H B C (natv Z) S"))))
						(cat "Q → lc_gone M N A C U J Z K H B S S ∧ (" (f "N" "next") " = " (f "M" "next") " ∧ " (f "N" "pos") " = " (f "M" "pos") ")")
						'(lay "Q → lc_lay M A C U J Z K" (!! lc_laid k n m b s o k0)) (list 'w (cat "Q → " (laid-text "M")) '(lc_laid_where m b s)) '(ar "Q → ya_area M A blc_size_arena" (lw_arena s b)) '(cn "Q → rl_can M A mz #24" (lc_can m b s rm))
						'(cu "rl_can M A mz #24 → (ya_area M A blc_size_arena ∧ (ya_area M (yp_field M A blf_pos) mz ∧ ya_apart (yp_field M A blf_pos) mz A blc_size_arena)) ∧ (yp_open M A → (ya_area M (yp_field M A blf_change) #24 ∧ ya_apart (yp_field M A blf_change) #24 A blc_size_arena) ∧ ya_apart (yp_field M A blf_pos) mz (yp_field M A blf_change) #24)" Lid)
						'(c1 "Q → yp_open M A → ya_area M (yp_field M A blf_change) #24" (by taut cn cu)) '(c2 "Q → yp_open M A → ya_apart (yp_field M A blf_change) #24 A blc_size_arena" (by taut cn cu))
						'(nx "sx_isNat X → pNat (natv X)" natvNat) '(xp "Q → pNat (natv X) ∧ paLT (natv X) u1000" (by taut xn nx))
						(list 'fs (cat "Q → " (f "N" "next") " = " (f "M" "next") " ∧ " (f "N" "pos") " = " (f "M" "pos")) '(!! lc_assigned_fields p a m ar xn asg c2))
						'(q1 "Q → lc_calm M N A C U Z K" (!! lc_assigned_calm p a j v lay m xp asg)) '(q2 "Q → lc_past M N A J" (!! lc_past_assigned p a t x k v g e f r lay m xp asg c1 gw))
						(list 'n8 "pNat #8" (bkM-nat 8)) '(a4 "pNat (natv Z) → pNat #8 → pNat (pMul (natv Z) #8)" pMulNat) '(a5 "pNat C → pNat (pMul (natv Z) #8) → pNat (pAdd C (pMul (natv Z) #8))" pAddNat)
						(list 'l1 (le "(pAdd C (pMul (natv Z) #8))" "U" "J") 'lc_le) (list 'l2 (le "(pAdd C (pMul (natv Z) #8))" "J" (f "M" "change")) 'lc_le) '(ge "Q → ¬ paLT (yp_field M A blf_change) (pAdd C (pMul (natv Z) u8))" (by taut w n8 a4 a5 l1 l2))
						'(l "Q → ll_state N A H B C (natv Z) S ∧ ll_less N (yp_field N A blf_pos) S M (yp_field M A blf_pos) S H B C (natv Z)" (!! lc_assigned_labels a x k m ar xp asg st (Lsyl anr fs) (by taut w) ge rm))
						'(y "Q → (lc_calm M N A C U Z K ∧ lc_past M N A J) ∧ (ll_state N A H B C (natv Z) S ∧ ll_less N (yp_field N A blf_pos) S M (yp_field M A blf_pos) S H B C (natv Z))" (iand (iand q1 q2) l))
						'(z "Q → lc_gone M N A C U J Z K H B S S" y) '(iand z fs))

					(lemma 'lc_marks 'local (list '(Q wff) '(G L A In Stop C Z U J H End Source X M V K class) '(x "is_set X") '(m "is_set M") '(h "is_set V") (list 'l (cat "Q → lc_layer G L A" run-text)) '(in "Q → pair bln_next (pair X (pair M V)) ∈ G") '(o "Q → yp_field M A blf_open = lc_record_at U K"))
						"Q → yj_branches M U (lc_record_at U K) J (yp_field M A blf_change) H End"
						(list 'd (cat "lc_layer G L A" run-text " → (G ⊆ yj_J1 A Source ∧ G ⊆ yj_J2 A (natv Z) U J H End) ∧ ∀ q ∀ z (pair q z ∈ G → yr_any L A" run-text " q z ∨ lc_left q)") 'Lid) '(j "Q → G ⊆ yj_J2 A (natv Z) U J H End" (Lsyl (Lsyl (Lsyl anr anl) d) l))
						'(s "G ⊆ yj_J2 A (natv Z) U J H End → pair bln_next (pair X (pair M V)) ∈ G → pair bln_next (pair X (pair M V)) ∈ yj_J2 A (natv Z) U J H End" sub_mem)
						(list 'a "pair bln_next (pair X (pair M V)) ∈ yj_J2 A (natv Z) U J H End ↔ yj_fine bln_next X M A (natv Z) U J H End" (list 'yj_J2_at (set-of-block 'next) 'x 'm 'h)) '(f "Q → yj_fine bln_next X M A (natv Z) U J H End" (by taut j s a in))
						(list 'al "Q → yj_all M A (natv Z) U J H End" (list 'yj_fine_all (bkM-ne (number-of-block 'next) (number-of-block 'save)) (bkM-ne (number-of-block 'next) (number-of-block 'first_arm_82)) 'f))
						'(lg "Q → yj_log M A (natv Z) U (yp_field M A blf_open) J (yp_field M A blf_change) H End" al) '(b "Q → yj_branches M U (yp_field M A blf_open) J (yp_field M A blf_change) H End" (Lsyl anl lg))
						'(c "yp_field M A blf_open = lc_record_at U K → (yj_branches M U (yp_field M A blf_open) J (yp_field M A blf_change) H End ↔ yj_branches M U (lc_record_at U K) J (yp_field M A blf_change) H End)" (by congr))
						'(by taut o c b))

					# --Words of places
					(lemma 'lc_gen_low 'local '((M A E class) (bound x set)) "rl_places M A E → paLT (yp_field M A blf_gen) u1000000000000"
						'(u "rl_places M A E → (sx_isPlaces E ∧ paLT (yp_field M A blf_gen) u1000000000000) ∧ ∀ x (sx_isNat x ∧ paLT (natv x) u1000 → rl_place (rl_about M A (natv x)) (rl_value M A (natv x)) (bl_place E x))" Lid)
						'(Lsyl (Lsyl anr anl) u))
					(lemma 'lc_gen_word 'local '((Q wff) (M A R T class) (bound x set) (m "Q → yi_memory M") (ar "Q → ya_area M A blc_size_arena") (r "Q → rl_regs M A R") (t "Q → pNat T ∧ paLT T u10000") (g0 "Q → yb_bits u40 (yp_field M A blf_gen)")) "Q → yw_lshr u40 u10 (rl_place_word M A T) = yp_field M A blf_gen"
						'(u1 "rl_regs M A R → sx_isRegs R ∧ (rl_places M A (sx_arg1 R) ∧ rl_ring M A (sx_arg2 R))" Lid) '(u2 "rl_places M A (sx_arg1 R) → paLT (yp_field M A blf_gen) u1000000000000" (!! lc_gen_low x)) '(l "Q → paLT (yp_field M A blf_gen) u1000000000000" (by taut r u1 u2))
						'(e "(yb_bits u40 (yp_field M A blf_gen) ∧ paLT (yp_field M A blf_gen) u1000000000000) ∧ (pNat T ∧ paLT T u10000) → yw_lshr u40 u10 (yw_add u40 T (yw_shl u40 u10 (yp_field M A blf_gen))) = yp_field M A blf_gen ∧ yw_trunc u40 u10 (yw_add u40 T (yw_shl u40 u10 (yp_field M A blf_gen))) = T" rl_about_word)
						'(y "Q → yw_lshr u40 u10 (yw_add u40 T (yw_shl u40 u10 (yp_field M A blf_gen))) = yp_field M A blf_gen" (by taut g0 l t e)) 'y)
					(lemma 'lc_number_word 'local '((B class)) "pNat B ∧ paLT B u100 → (pNat (yw_add u40 (yw_shl u40 u8 B) u2) ∧ paLT (yw_add u40 (yw_shl u40 u8 B) u2) u10000) ∧ yw_trunc u40 u8 (yw_add u40 (yw_shl u40 u8 B) u2) = u2"
						'(l1 "pNat B → paLT B u100 → (paLT B u10000000000000000 ∧ paLT (pMul B u100) u10000000000000000) ∧ (paLT (pAdd (pMul B u100) u2) u10000000000000000 ∧ paLT (pAdd (pMul B u100) u2) u10000)" (by lia :cert ((((0 1)) ((0 256))) (((0 256)) ((0 256))))))
						(list 'o "(pNat u2 ∧ paLT u2 u100) ∧ paLT u2 u10000000000000000" (list 'iani (list 'iani (bkM-nat 2) (bkM-lt 2 256)) (bkM-lt 2 (expt 2 64))))
						'(n1 "pNat B → pNat u100 → pNat (pMul B u100)" pMulNat) (list 'n2 "pNat u100" (bkM-nat 256)) '(n3 "pNat (pMul B u100) → pNat u2 → pNat (pAdd (pMul B u100) u2)" pAddNat)
						'(w0 "pNat B ∧ paLT B u10000000000000000 → yb_bits u40 B" rl_word) '(w1 "pNat (pMul B u100) ∧ paLT (pMul B u100) u10000000000000000 → yb_bits u40 (pMul B u100)" rl_word) '(w2 "pNat u2 ∧ paLT u2 u10000000000000000 → yb_bits u40 u2" rl_word)
						'(w3 "pNat (pAdd (pMul B u100) u2) ∧ paLT (pAdd (pMul B u100) u2) u10000000000000000 → yb_bits u40 (pAdd (pMul B u100) u2)" rl_word)
						'(s "yb_bits u40 B ∧ paLT (pMul B u100) u10000000000000000 → yw_shl u40 u8 B = pMul B u100" rl_shl_8)
						'(a "(yb_bits u40 (pMul B u100) ∧ yb_bits u40 u2) ∧ paLT (pAdd (pMul B u100) u2) u10000000000000000 → yw_add u40 (pMul B u100) u2 = pAdd (pMul B u100) u2" rl_add_exact)
						'(cs "yw_shl u40 u8 B = pMul B u100 → yw_add u40 (yw_shl u40 u8 B) u2 = yw_add u40 (pMul B u100) u2" (by congr))
						'(t "yw_add u40 (yw_shl u40 u8 B) u2 = yw_add u40 (pMul B u100) u2 ∧ yw_add u40 (pMul B u100) u2 = pAdd (pMul B u100) u2 → yw_add u40 (yw_shl u40 u8 B) u2 = pAdd (pMul B u100) u2" (mEqTrd anl anr))
						'(e "pAdd (pMul B u100) u2 = pAdd (pMul B u100) u2" mEqId)
						'(k "(yb_bits u40 (pAdd (pMul B u100) u2) ∧ (pNat B ∧ pNat u2)) ∧ (paLT u2 u100 ∧ pAdd (pMul B u100) u2 = pAdd (pMul B u100) u2) → yw_lshr u40 u8 (pAdd (pMul B u100) u2) = B ∧ yw_trunc u40 u8 (pAdd (pMul B u100) u2) = u2" rl_cut_8)
						'(ck "yw_add u40 (yw_shl u40 u8 B) u2 = pAdd (pMul B u100) u2 → (((pNat (yw_add u40 (yw_shl u40 u8 B) u2) ∧ paLT (yw_add u40 (yw_shl u40 u8 B) u2) u10000) ∧ yw_trunc u40 u8 (yw_add u40 (yw_shl u40 u8 B) u2) = u2) ↔ ((pNat (pAdd (pMul B u100) u2) ∧ paLT (pAdd (pMul B u100) u2) u10000) ∧ yw_trunc u40 u8 (pAdd (pMul B u100) u2) = u2))" (by congr))
						'(by taut l1 o n1 n2 n3 w0 w1 w2 w3 s a cs t e k ck))
					(lemma 'lc_number_place 'local '((B V N class)) "(pNat B ∧ paLT B u100) ∧ natv N = V → rl_place (yw_add u40 (yw_shl u40 u8 B) u2) V (sx_pConst N)"
						'(w "pNat B ∧ paLT B u100 → (pNat (yw_add u40 (yw_shl u40 u8 B) u2) ∧ paLT (yw_add u40 (yw_shl u40 u8 B) u2) u10000) ∧ yw_trunc u40 u8 (yw_add u40 (yw_shl u40 u8 B) u2) = u2" lc_number_word)
						'(h "sx_head (sx_pConst N) = sym_pConst" sx_headNode) '(a "natv (sx_arg1 (sx_pConst N)) = natv N" (ax_mp sx_arg1Node natvEq)) '(t "natv N = V → natv (sx_arg1 (sx_pConst N)) = V" (mEqTrd (La1i a) Lid))
						'(by taut w h t (rl_place (yw_add u40 (yw_shl u40 u8 B) u2) V (sx_pConst N))))
					)))
		))
