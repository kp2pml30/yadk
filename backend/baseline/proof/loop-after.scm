# The invariant behind the row of any `let`: what an op has to give is its octets, its form and the registers
#
#   lc_let_after               `lc_next` in N, for a `let` that stood at `next` in M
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
		(define F
			(add-decls F
				(list
					(lemma 'lc_quads_same 'local '((Q wff) (M N U K class) (bound i set) (n "Q → pNat U ∧ pNat K") (al "Q → yv_alike M N U (lc_record_at U K)")) "Q → lc_quads N M U K"
						(list 'q (cat "Q ∧ word_below K i → yw_get N (pAdd (lc_record_at U i) " quad " = yw_get M (pAdd (lc_record_at U i) " quad) '(lc_record_quad (yz_lift n) anr (yz_lift al)))
						(list 'a (cat "Q → ∀ i (word_below K i → yw_get N (pAdd (lc_record_at U i) " quad " = yw_get M (pAdd (lc_record_at U i) " quad ")") '(!! iald i (exp q))) '(out "Q → lc_quads N M U K" a) 'out)
					(lemma 'lc_up_same 'local '((H I J class)) "((pNat H ∧ pNat I) ∧ pNat J) ∧ ¬ paLT J I → ¬ paLT (pAdd H J) (pAdd H I)" '(by lia :cert ((0 1))))
					(lemma 'lc_let_after 'local
						(append '((O W Y F A In Stop C Z U J H End Source B M N F0 G0 O0 T2 P class) (r x i set) (bound y h v c e d q j set) (R2 (class y)) (G2 (class y)) (Q (wff y h v c e d q j)) (bound z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 set))
							(append (state-hyps "M")
								'((mk "Q → yj_branches M U (lc_record_at U c) J (yp_field M A blf_change) H End") (bl "Q → pr z1 z3 ∈ W → word_below (natv Z) z1") (st "Q → lc_state O W Y F Z In A H B C U J M v c e d P i u1") (hm "Q → yp_field M A blf_held = mz")
									(go "Q → lc_gone M N A C U J Z c H B e e") (nx "Q → yp_field N A blf_next = pAdd In q") (px "Q → yp_field N A blf_pos = pAdd H j") (pl "Q → (pNat P ∧ pNat q) ∧ ¬ paLT q P") (iy "Q → (pNat i ∧ pNat j) ∧ ¬ paLT j i")
									(op "Q → lc_open W M A H B C U Z e v d (single_class (rbe_node (yb_let (natv y) G0 h) r x i))") (cd "Q → lc_code N e A H B C Z i O0 j") (rx "Q → (rbe_Regs r ∧ sx_isList sxt_Bind x) ∧ rbe_name y")
									(oe "Q → bl_op r F0 = O0") (ae "Q → bl_after r y F0 = R2") (te "Q → ab_ty F0 x = T2") (fo "Q ∧ lc_file N A H B C Z e z4 z5 → rbe_letOp W (lc_layout z5 Z) z5 Z x F0 G0") (f0 "Q → is_set F0") (g0 "Q → is_set G0")
									(bd "Q → lc_body O W Y F v c h G2 q d") (ty "Q → lc_types G2 (sx_Cons (sx_bind y T2) x)") (rg "Q → rl_regs N A R2 ∧ rbe_Regs R2") (g2 "Q → is_set G2") (r2 "Q → is_set R2") (x2 "Q → is_set (sx_Cons (sx_bind y T2) x)"))))
						"Q → lc_next O W Y F Z In A H B C U J N"
						(list 'w (cat "Q → " (laid-text "M")) '(lc_laid_where m b s))
						'(g "Q → (lc_calm M N A C U Z c ∧ lc_past M N A J) ∧ (ll_state N A H B C (natv Z) e ∧ ll_less N (yp_field N A blf_pos) e M (yp_field M A blf_pos) e H B C (natv Z))" go) '(ca "Q → lc_calm M N A C U Z c" (Lsyl (Lsyl anl anl) g))
						'(so "lc_state O W Y F Z In A H B C U J M v c e d P i u1 → ((pNat P ∧ yp_field M A blf_next = pAdd In P) ∧ (pNat i ∧ yp_field M A blf_pos = pAdd H i)) ∧ (ll_state M A H B C (natv Z) e ∧ lc_rest O W Y F Z A C U J M v c e d P i u1)" Lid)
						'(rr "Q → lc_rest O W Y F Z A C U J M v c e d P i u1" (by taut st so)) '(pm "Q → yp_field M A blf_pos = pAdd H i" (by taut st so))
						'(ru "lc_rest O W Y F Z A C U J M v c e d P i u1 → ((yp_field M A blf_open = lc_record_at U c ∧ yp_field M A blf_body = u1) ∧ (yp_field M A blf_entry_count = mz ∧ yp_field M A blf_longest = blc_most)) ∧ (((lc_waiting v c ∧ lc_arms_read O W Y F v) ∧ (lc_records M A U v ∧ lc_gens M A U J c P)) ∧ (lc_sites M U Z e c ∧ (lc_known W M C Z d i u1 ∧ lc_first M A C d P i u1)))" Lid)
						'(wa "Q → lc_waiting v c" (by taut rr ru)) '(nc "Q → pNat c" (Lsyl lc_waiting_nat wa)) '(nu "Q → pNat U ∧ pNat c" (by taut w nc))
						# what was less stays less
						(list 'c1 (cat (pos "N") " = pAdd H j ∧ " (pos "M") " = pAdd H i → (paLT " (pos "N") " " (pos "M") " ↔ paLT (pAdd H j) (pAdd H i))") '(by congr)) (list 'c2 (cat (pos "N") " = pAdd H j → (pNat " (pos "N") " ↔ pNat (pAdd H j))") '(by congr))
						'(l1 "((pNat H ∧ pNat i) ∧ pNat j) ∧ ¬ paLT j i → ¬ paLT (pAdd H j) (pAdd H i)" lc_up_same) '(a1 "pNat H → pNat j → pNat (pAdd H j)" pAddNat)
						(list 'n1 (cat "Q → (pNat H ∧ pNat " (pos "M") ") ∧ pNat " (pos "N")) '(by taut w iy px c2 a1)) (list 'n2 (cat "Q → ¬ paLT " (pos "N") " " (pos "M")) '(by taut w iy px pm c1 l1))
						'(le "Q → lc_less N e M e A H B C Z" (lc_less_of n1 n2 (Lsyl (Lsyl anr anr) g)))
						'(cu "lc_calm M N A C U Z c → ((yv_alike M N (pAdd A blf_blocks) (pAdd A blf_change) ∧ yv_alike M N (pAdd A blf_out) (pAdd A blf_pos)) ∧ (yv_alike M N (pAdd A blf_out_end) (pAdd A blf_order) ∧ yv_alike M N (pAdd A blf_entry_count) (pAdd A blf_next_entry))) ∧ (lc_seen M N C Z ∧ yv_alike M N U (lc_record_at U c))" Lid)
						'(qu "Q → lc_quads N M U c" (!! lc_quads_same z1 nu (Lsyl (Lsyl (Lsyl anr anr) cu) ca)))
						'(on "Q → lc_open W N A H B C U Z e v d (single_class (rbe_node h R2 (sx_Cons (sx_bind y T2) x) j))"
							(!! lc_op_open y h z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 f0 g0 (La1i set_is_set) op le (iand wa qu) cd rx oe ae te fo))
						'(ns "Q → lc_state O W Y F Z In A H B C U J N v c e d q j u1"
							(!! lc_state_step z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 m b s mk ca (Lsyl (Lsyl anr anl) g) bl pl iy rl_refl (La1i orl) st nx px (Lsyl (Lsyl anl anr) g)))
						'(hn "Q → yp_field N A blf_held = mz" (mEqTrd (lc_kept_held (Lsyl (Lsyl anl anl) w) ca) hm))
						'(!! lc_next_let h v c e d q j z1 z2 z3 z4 g2 r2 x2 ns bd hn ty rg on))
					)))
		))
