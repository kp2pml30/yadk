# The invariant behind the row of any `let`: what an op has to give is its octets, its form and the registers
#
#   lc_let_sites               `lc_next` in N, for a `let` that stood at `next` in M; lc_let_after if it waits for no label
(define-library (backend baseline proof loop-after)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof loop-gone) laid-text state-hyps)
		(prefix (only (backend baseline proof loop-gone) F) backend/baseline/proof/loop-gone:)
		(prefix (only (backend baseline proof loop-let) F) backend/baseline/proof/loop-let:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-after"))
		(import-unit F backend/baseline/proof/loop-gone:F)
		(import-unit F backend/baseline/proof/loop-let:F)
		(define cat string-append)
		(define (pos m) (cat "(yp_field " m " A blf_pos)"))
		(define quad "blf_branch_quad)")
		# what an op gives: the classes, and then the premises, with the sites E in N; MORE of them on E
		(define new-sites '((mo "Q → e ⊆ o") (nw "Q → pair z5 (pair z1 z6) ∈ o → pair z5 (pair z1 z6) ∈ e ∨ paLT z1 (natv Z)")))
		(define (after-hyps e more)
			(cons '(O W Y F A In Stop C Z U J H End Source B M N F0 G0 O0 T2 P class)
				(append (state-hyps "M")
					(append
						'((mk "Q → yj_branches M U (lc_record_at U c) J (yp_field M A blf_change) H End") (bl "Q → pr z1 z3 ∈ W → word_below (natv Z) z1") (st "Q → lc_state O W Y F Z In A H B C U J M v c e d P i u1") (hm "Q → yp_field M A blf_held = mz"))
						(cons (list 'go (cat "Q → lc_gone M N A C U J Z c H B e " e))
							(append more
								(list '(nx "Q → yp_field N A blf_next = pAdd In q") '(px "Q → yp_field N A blf_pos = pAdd H j") '(pl "Q → (pNat P ∧ pNat q) ∧ ¬ paLT q P") '(iy "Q → (pNat i ∧ pNat j) ∧ ¬ paLT j i")
									'(op "Q → lc_open W M A H B C U Z e v d (single_class (rbe_node (yb_let (natv y) G0 h) r x i))") (list 'cd (cat "Q → lc_code N " e " A H B C Z i O0 j")) '(rx "Q → (rbe_Regs r ∧ sx_isList sxt_Bind x) ∧ rbe_name y")
									'(oe "Q → bl_op r F0 = O0") '(ae "Q → bl_after r y F0 = R2") '(te "Q → ab_ty F0 x = T2") (list 'fo (cat "Q ∧ lc_file N A H B C Z " e " z4 z5 → rbe_letOp W (lc_layout z5 Z) z5 Z x F0 G0")) '(f0 "Q → is_set F0") '(g0 "Q → is_set G0")
									'(bd "Q → lc_body O W Y F v c h G2 q d") '(ty "Q → lc_types G2 (sx_Cons (sx_bind y T2) x)") '(rg "Q → rl_regs N A R2 ∧ rbe_Regs R2") '(g2 "Q → is_set G2") '(r2 "Q → is_set R2") '(x2 "Q → is_set (sx_Cons (sx_bind y T2) x)"))))))))
		(define F
			(add-decls F
				(list
					(lemma 'lc_quads_same 'local '((Q wff) (M N U K class) (bound i set) (n "Q → pNat U ∧ pNat K") (al "Q → yv_alike M N U (lc_record_at U K)")) "Q → lc_quads N M U K"
						(list 'q (cat "Q ∧ word_below K i → yw_get N (pAdd (lc_record_at U i) " quad " = yw_get M (pAdd (lc_record_at U i) " quad) '(lc_record_quad (yz_lift n) anr (yz_lift al)))
						(list 'a (cat "Q → ∀ i (word_below K i → yw_get N (pAdd (lc_record_at U i) " quad " = yw_get M (pAdd (lc_record_at U i) " quad ")") '(!! iald i (exp q))) '(out "Q → lc_quads N M U K" a) 'out)
					(lemma 'lc_up_same 'local '((H I J class)) "((pNat H ∧ pNat I) ∧ pNat J) ∧ ¬ paLT J I → ¬ paLT (pAdd H J) (pAdd H I)" '(by lia :cert ((0 1))))
					(lemma 'lc_let_sites 'local
						(cons (car (after-hyps "o" new-sites)) (append '((r x i set) (bound y h v c e d q j o set) (R2 (class y)) (G2 (class y)) (Q (wff y h v c e d q j o)) (bound z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 set)) (cdr (after-hyps "o" new-sites))))
						"Q → lc_next O W Y F Z In A H B C U J N"
						(list 'w (cat "Q → " (laid-text "M")) '(lc_laid_where m b s))
						'(g "Q → (lc_calm M N A C U Z c ∧ lc_past M N A J) ∧ (ll_state N A H B C (natv Z) o ∧ ll_less N (yp_field N A blf_pos) o M (yp_field M A blf_pos) e H B C (natv Z))" go) '(ca "Q → lc_calm M N A C U Z c" (Lsyl (Lsyl anl anl) g))
						'(so "lc_state O W Y F Z In A H B C U J M v c e d P i u1 → ((pNat P ∧ yp_field M A blf_next = pAdd In P) ∧ (pNat i ∧ yp_field M A blf_pos = pAdd H i)) ∧ (ll_state M A H B C (natv Z) e ∧ lc_rest O W Y F Z A C U J M v c e d P i u1)" Lid)
						'(rr "Q → lc_rest O W Y F Z A C U J M v c e d P i u1" (by taut st so)) '(pm "Q → yp_field M A blf_pos = pAdd H i" (by taut st so))
						'(ru "lc_rest O W Y F Z A C U J M v c e d P i u1 → ((yp_field M A blf_open = lc_record_at U c ∧ yp_field M A blf_body = u1) ∧ (yp_field M A blf_entry_count = mz ∧ yp_field M A blf_longest = blc_most)) ∧ (((lc_waiting v c ∧ lc_arms_read O W Y F v) ∧ (lc_records M A U v ∧ lc_gens M A U J c P)) ∧ (lc_sites M U Z e c ∧ (lc_known W M C Z d i u1 ∧ lc_first M A C d P i u1)))" Lid)
						'(wa "Q → lc_waiting v c" (by taut rr ru)) '(nc "Q → pNat c" (Lsyl lc_waiting_nat wa)) '(nu "Q → pNat U ∧ pNat c" (by taut w nc))
						# what was less stays less
						(list 'c1 (cat (pos "N") " = pAdd H j ∧ " (pos "M") " = pAdd H i → (paLT " (pos "N") " " (pos "M") " ↔ paLT (pAdd H j) (pAdd H i))") '(by congr)) (list 'c2 (cat (pos "N") " = pAdd H j → (pNat " (pos "N") " ↔ pNat (pAdd H j))") '(by congr))
						'(l1 "((pNat H ∧ pNat i) ∧ pNat j) ∧ ¬ paLT j i → ¬ paLT (pAdd H j) (pAdd H i)" lc_up_same) '(a1 "pNat H → pNat j → pNat (pAdd H j)" pAddNat)
						(list 'n1 (cat "Q → (pNat H ∧ pNat " (pos "M") ") ∧ pNat " (pos "N")) '(by taut w iy px c2 a1)) (list 'n2 (cat "Q → ¬ paLT " (pos "N") " " (pos "M")) '(by taut w iy px pm c1 l1))
						'(le "Q → lc_less N o M e A H B C Z" (lc_less_of n1 n2 (Lsyl (Lsyl anr anr) g)))
						'(cu "lc_calm M N A C U Z c → ((yv_alike M N (pAdd A blf_blocks) (pAdd A blf_change) ∧ yv_alike M N (pAdd A blf_out) (pAdd A blf_pos)) ∧ (yv_alike M N (pAdd A blf_out_end) (pAdd A blf_order) ∧ yv_alike M N (pAdd A blf_entry_count) (pAdd A blf_next_entry))) ∧ (lc_seen M N C Z ∧ yv_alike M N U (lc_record_at U c))" Lid)
						'(qu "Q → lc_quads N M U c" (!! lc_quads_same z1 nu (Lsyl (Lsyl (Lsyl anr anr) cu) ca)))
						'(on "Q → lc_open W N A H B C U Z o v d (single_class (rbe_node h R2 (sx_Cons (sx_bind y T2) x) j))"
							(!! lc_op_open y h z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 f0 g0 (La1i set_is_set) op le (iand wa qu) cd rx oe ae te fo))
						'(ns "Q → lc_state O W Y F Z In A H B C U J N v c o d q j u1"
							(!! lc_state_step z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 m b s mk ca (Lsyl (Lsyl anr anl) g) bl pl iy mo nw st nx px (Lsyl (Lsyl anl anr) g)))
						'(hn "Q → yp_field N A blf_held = mz" (mEqTrd (lc_kept_held (Lsyl (Lsyl anl anl) w) ca) hm))
						'(!! lc_next_let h v c o d q j z1 z2 z3 z4 g2 r2 x2 ns bd hn ty rg on))
					# without new sites
					(lemma 'lc_let_after 'local
						(cons (car (after-hyps "e" '())) (append '((r x i set) (bound y h v c e d q j set) (R2 (class y)) (G2 (class y)) (Q (wff y h v c e d q j)) (bound z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 o set)) (cdr (after-hyps "e" '()))))
						"Q → lc_next O W Y F Z In A H B C U J N"
						'(c1 "o = e → (lc_gone M N A C U J Z c H B e o ↔ lc_gone M N A C U J Z c H B e e)" (by congr)) '(c2 "o = e → (e ⊆ o ↔ e ⊆ e)" (by congr)) '(c3 "o = e → (pair z5 (pair z1 z6) ∈ o ↔ pair z5 (pair z1 z6) ∈ e)" (by congr))
						'(c4 "o = e → (lc_code N o A H B C Z i O0 j ↔ lc_code N e A H B C Z i O0 j)" (by congr)) '(c5 "o = e → (lc_file N A H B C Z o z4 z5 ↔ lc_file N A H B C Z e z4 z5)" (by congr)) '(ss "Q → e ⊆ e" rl_refl)
						'(k1 "Q ∧ o = e → lc_gone M N A C U J Z c H B e o" (by taut go c1)) '(k2 "Q ∧ o = e → e ⊆ o" (by taut ss c2)) '(k3 "Q ∧ o = e → pair z5 (pair z1 z6) ∈ o → pair z5 (pair z1 z6) ∈ e ∨ paLT z1 (natv Z)" (by taut c3))
						'(k4 "Q ∧ o = e → lc_code N o A H B C Z i O0 j" (by taut cd c4)) '(k5 "(Q ∧ o = e) ∧ lc_file N A H B C Z o z4 z5 → rbe_letOp W (lc_layout z5 Z) z5 Z x F0 G0" (by taut fo c5))
						(list 'z "Q ∧ o = e → lc_next O W Y F Z In A H B C U J N"
							(append '(!! lc_let_sites y h v c e d q j o z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16)
								(map (λ (h)
										(case (car h)
											((go) 'k1) ((mo) 'k2) ((nw) 'k3) ((cd) 'k4) ((fo) 'k5)
											(else (list 'yz_lift (car h)))))
									(cdr (after-hyps "o" new-sites)))))
						'(!! lc_use o (La1i set_is_set) z))
					)))
		))
