# `const` from `next` to `next`
#
#   lc_regs_const              the registers behind it
#   lc_const_done              the invariant behind `assign`, which is all that it writes
(define-library (backend baseline proof loop-const)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof loop-gone) laid-text state-hyps run-text)
		(prefix (only (backend baseline proof loop-after) F) backend/baseline/proof/loop-after:)
		(prefix (only (backend baseline proof loop-quiet) F) backend/baseline/proof/loop-quiet:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-const"))
		(import-unit F backend/baseline/proof/loop-after:F)
		(import-unit F backend/baseline/proof/loop-quiet:F)
		(define cat string-append)
		(define (f m x) (cat "(yp_field " m " A blf_" x ")"))
		(define (same x n m) (cat (f n x) " = " (f m x)))
		(define let-node "(rbe_node (yb_let (natv y) (yb_const (natv w) (natv a)) h) r x i)")
		(define K "(Q ∧ j = i)") # the output is where it was
		(define zs '(z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16))
		(define F
			(add-decls F
				(list
					(lemma 'lc_const_no_reg 'local '((N class)) "¬ sx_head (sx_pConst N) = sym_pReg"
						'(b "sx_head (sx_pConst N) = sym_pConst" sx_headNode) (list 'n "¬ sym_pConst = sym_pReg" (sx-sym-ne 'pConst 'pReg))
						'(c "sx_head (sx_pConst N) = sym_pConst → (sx_head (sx_pConst N) = sym_pReg ↔ sym_pConst = sym_pReg)" Teqeq1) '(by taut b n c))
					(lemma 'lc_queue_cg 'local '((R S class)) "R = S → (rbe_queue R ↔ rbe_queue S)" '(by congr))
					(lemma 'lc_regs_const 'local '((R X N class)) "rbe_Regs R ∧ (sx_isNat X ∧ sx_isNat N) → rbe_Regs (bl_set R X (sx_pConst N))"
						'(u "rbe_Regs R → abl_regsOk R ∧ rbe_queue (sx_arg2 R)" Lid) '(p "sx_isNat N → sx_isPlace (sx_pConst N)" sx_isPlace_pConst) '(n "¬ sx_head (sx_pConst N) = sym_pReg" lc_const_no_reg)
						'(o "(abl_regsOk R ∧ sx_isNat X) ∧ (sx_isPlace (sx_pConst N) ∧ ¬ sx_head (sx_pConst N) = sym_pReg) → abl_regsOk (bl_set R X (sx_pConst N))" abl_setOk)
						'(q "sx_arg2 (sx_regs (bl_put (sx_arg1 R) X (sx_pConst N)) (sx_arg2 R)) = sx_arg2 R" sx_arg2Node) '(q2 "sx_arg2 (bl_set R X (sx_pConst N)) = sx_arg2 R" q)
						'(c "sx_arg2 (bl_set R X (sx_pConst N)) = sx_arg2 R → (rbe_queue (sx_arg2 (bl_set R X (sx_pConst N))) ↔ rbe_queue (sx_arg2 R))" lc_queue_cg)
						'(v "abl_regsOk (bl_set R X (sx_pConst N)) ∧ rbe_queue (sx_arg2 (bl_set R X (sx_pConst N))) → rbe_Regs (bl_set R X (sx_pConst N))" Lid) '(by taut u p n o q2 c v))
					(lemma 'lc_behind 'local '((P class)) "pNat P → pNat (pAdd P #64) ∧ ¬ paLT (pAdd P #64) P" (list 'iand (list 'lc_add_nat (bkM-nat 64)) '(by lia)))
					(lemma 'lc_types_list 'local '((G X class) (bound n t s set)) "lc_types G X → sx_isList sxt_Bind X"
						'(u "lc_types G X → sx_isList sxt_Bind X ∧ ∀ n ∀ t (sx_isNat n ∧ pr (natv n) t ∈ G → t = yb_bv (natv (ab_width X n)) ∨ (∃ s t = yb_code s ∧ natv (ab_width X n) = mz))" Lid) '(Lsyl anl u))
					(lemma 'lc_const_done 'local
						(append '((O W Y F V A In Stop C Z U J H End Source B M D E T class) (bound v c e d p i g r x y w a h u j set) (Q (wff v c e d p i g r x y w a h u)) (bound z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 o set))
							(append (state-hyps "M")
								(list '(mk "Q → yj_branches M U (lc_record_at U c) J (yp_field M A blf_change) H End") '(bl "Q → pr z1 z3 ∈ W → word_below (natv Z) z1") '(st "Q → lc_state O W Y F Z In A H B C U J M v c e d p i u1") '(hm "Q → yp_field M A blf_held = mz")
									'(go "Q → lc_gone M D A C U J Z c H B e e") (list 'px (cat "Q → " (same "pos" "D" "M"))) (list 'nx (cat "Q → " (f "D" "next") " = pAdd In u")) '(md "Q → yi_memory D") (list 'sd (cat "Q → yv_state D A" run-text)) (list 'rm (cat "Q → ¬ paLT H (pAdd " (f "D" "change") " #24)"))
									'(me "Q → yi_memory E") (list 'se (cat "Q → yv_state E A" run-text)) '(asg "Q → yp_assigned D E A (yp_place_of A (natv y)) (rl_place_word D A T) V") (list 'gw (cat "Q → yw_lshr u40 u10 (rl_place_word D A T) = " (f "D" "gen")))
									'(rg "Q → rl_regs E A (bl_set r y (sx_pConst a))") '(rr "Q → rbe_Regs r") '(tn "Q → sx_isNat y ∧ (sx_isNat w ∧ sx_isNat a)") '(vb "Q → yb_bits (natv w) (natv a)") '(yl "Q → paLT (natv y) u1000")
									(list 'op (cat "Q → lc_open W M A H B C U Z e v d (single_class " let-node ")")) '(bd "Q → lc_body O W Y F v c h (yb_set g (natv y) (yb_bv (natv w))) u d") '(uq "Q → u = pAdd p #64") '(ty "Q → lc_types g x"))))
						"Q → lc_next O W Y F Z In A H B C U J E"
						(list 'w1 (cat "Q → " (laid-text "M")) '(lc_laid_where m b s)) (list 'w2 (cat "Q → " (laid-text "D")) '(lc_laid_where md b sd)) (list 'w3 (cat "Q → " (laid-text "E")) '(lc_laid_where me b se)) '(nb "Q → pNat A" (yz_nat b))
						'(so "lc_state O W Y F Z In A H B C U J M v c e d p i u1 → ((pNat p ∧ yp_field M A blf_next = pAdd In p) ∧ (pNat i ∧ yp_field M A blf_pos = pAdd H i)) ∧ (ll_state M A H B C (natv Z) e ∧ lc_rest O W Y F Z A C U J M v c e d p i u1)" Lid)
						'(rs "Q → lc_rest O W Y F Z A C U J M v c e d p i u1" (by taut st so)) '(pm "Q → yp_field M A blf_pos = pAdd H i" (by taut st so)) '(np "Q → pNat p ∧ pNat i" (by taut st so))
						'(ru "lc_rest O W Y F Z A C U J M v c e d p i u1 → ((yp_field M A blf_open = lc_record_at U c ∧ yp_field M A blf_body = u1) ∧ (yp_field M A blf_entry_count = mz ∧ yp_field M A blf_longest = blc_most)) ∧ (((lc_waiting v c ∧ lc_arms_read O W Y F v) ∧ (lc_records M A U v ∧ lc_gens M A U J c p)) ∧ (lc_sites M U Z e c ∧ (lc_known W M C Z d i u1 ∧ lc_first M A C d p i u1)))" Lid)
						'(om "Q → yp_field M A blf_open = lc_record_at U c" (by taut rs ru)) '(wt "Q → lc_waiting v c" (by taut rs ru)) '(nc "Q → pNat c" (Lsyl lc_waiting_nat wt))
						# the memory
						'(gu "lc_gone M D A C U J Z c H B e e → (lc_calm M D A C U Z c ∧ lc_past M D A J) ∧ (ll_state D A H B C (natv Z) e ∧ ll_less D (yp_field D A blf_pos) e M (yp_field M A blf_pos) e H B C (natv Z))" Lid)
						'(od "Q → yp_field D A blf_open = lc_record_at U c" (mEqTrd (lc_kept_open nb (Lsyl (Lsyl (Lsyl anl anl) gu) go)) om))
						(list 'g2 (cat "Q → lc_gone D E A C U J Z c H B e e ∧ (" (same "next" "E" "D") " ∧ " (same "pos" "E" "D") ")") '(!! lc_gone_assign z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 md b sd rm od nc (iand (Lsyl anl tn) yl) asg gw (Lsyl (Lsyl (Lsyl anl anr) gu) go)))
						'(n1 "Q → pNat A ∧ pNat J" (by taut w1)) (list 'n2 (cat "Q → (pNat " (f "M" "change") " ∧ pNat " (f "D" "change") ") ∧ pNat " (f "E" "change")) '(by taut w1 w2 w3))
						(list 'g3 "Q → lc_gone M E A C U J Z c H B e e" '(!! lc_gone_then z1 z2 z3 z4 z5 z6 z7 n1 n2 go (Lsyl anl g2)))
						(list 'ne (cat "Q → " (f "E" "next") " = pAdd In u") '(mEqTrd (Lsyl (Lsyl anl anr) g2) nx)) (list 'pe (cat "Q → " (f "E" "pos") " = pAdd H i") '(mEqTrd (Lsyl (Lsyl anr anr) g2) (mEqTrd px pm)))
						# the places
						'(c0 "j = i → pAdd H j = pAdd H i" (by congr)) '(c1 "j = i → pAdd H i = pAdd H j" (opsSym c0)) '(c2 "j = i → (pNat j ↔ pNat i)" (by congr)) '(c3 "j = i → (paLT j i ↔ paLT i i)" (by congr)) '(ir "pNat i → ¬ paLT i i" ordIrrefl)
						(list 'iy (cat K " → (pNat i ∧ pNat j) ∧ ¬ paLT j i") '(by taut np c2 c3 ir))
						'(c4 "u = pAdd p #64 → (pNat u ↔ pNat (pAdd p #64))" (by congr)) '(c5 "u = pAdd p #64 → (paLT u p ↔ paLT (pAdd p #64) p)" (by congr)) '(c6 "pNat p → pNat (pAdd p #64) ∧ ¬ paLT (pAdd p #64) p" lc_behind)
						'(pl "Q → (pNat p ∧ pNat u) ∧ ¬ paLT u p" (by taut np uq c4 c5 c6))
						# what the op is
						'(hi "Q → pNat H ∧ pNat i" (by taut w1 np)) '(cn "Q → lc_code E e A H B C Z i sx_Nil i" (!! lc_code_none z1 z2 z3 z4 z5 z6 z7 hi pe))
						'(c7 "sx_Nil = sx_Nil ∧ i = j → (lc_code E e A H B C Z i sx_Nil i ↔ lc_code E e A H B C Z i sx_Nil j)" lc_code_cg) '(rn "sx_Nil = sx_Nil" mEqId) '(rf "j = i → i = j" (opsSym Lid))
						(list 'cd (cat K " → lc_code E e A H B C Z i sx_Nil j") '(by taut cn c7 rn rf))
						'(ob "bl_op r (sx_bConst w a) = sx_Nil ∧ bl_after r y (sx_bConst w a) = bl_set r y (sx_pConst a)" lc_after_const) '(oe "bl_op r (sx_bConst w a) = sx_Nil" (ax_mp ob anl)) '(ae "bl_after r y (sx_bConst w a) = bl_set r y (sx_pConst a)" (ax_mp ob anr)) '(te "ab_ty (sx_bConst w a) x = w" lc_width_const)
						(list 'fo "Q → rbe_letOp W (lc_layout z5 Z) z5 Z x (sx_bConst w a) (yb_const (natv w) (natv a))" '(Lsyl (!! lc_form_const z1) (iand (Lsyl anr tn) vb)))
						'(ys "Q → rbe_name y" (iand (Lsyl anl tn) yl)) '(lx "lc_types g x → sx_isList sxt_Bind x" (!! lc_types_list z1 z2 z3))
						'(t2 "Q → lc_types (yb_set g (natv y) (yb_bv (natv w))) (sx_Cons (sx_bind y w) x)" (Lsyl (!! lc_types_let z1 z2 z3) (iand (iand ys (Lsyl (Lsyl anl anr) tn)) ty)))
						'(l2 "lc_types (yb_set g (natv y) (yb_bv (natv w))) (sx_Cons (sx_bind y w) x) → sx_isList sxt_Bind (sx_Cons (sx_bind y w) x)" (!! lc_types_list z1 z2 z3)) '(sl "sx_isList sxt_Bind (sx_Cons (sx_bind y w) x) → is_set (sx_Cons (sx_bind y w) x)" sx_indSet)
						'(f0 "Q → is_set (sx_bConst w a)" (La1i (ax_mp set_is_set (ax_mp set_is_set sx_bConst_set)))) '(g0 "Q → is_set (yb_const (natv w) (natv a))" (La1i ym_pair_set))
						'(r1 "rl_regs E A (bl_set r y (sx_pConst a)) → sx_isRegs (bl_set r y (sx_pConst a))" anl) '(r2 "sx_isRegs (bl_set r y (sx_pConst a)) → is_set (bl_set r y (sx_pConst a))" sx_indSet)
						'(rk "Q → rbe_Regs (bl_set r y (sx_pConst a))" (Lsyl lc_regs_const (iand rr (iand (Lsyl anl tn) (Lsyl (Lsyl anr anr) tn)))))
						(list 'z (cat K " → lc_next O W Y F Z In A H B C U J E")
							(append '(!! lc_let_after y h v c e d u j) (append zs
								(list 'o '(yz_lift m) '(yz_lift b) '(yz_lift s) '(yz_lift mk) '(yz_lift bl) '(yz_lift st) '(yz_lift hm) '(yz_lift g3) '(yz_lift ne) '(mEqTrd (yz_lift pe) (Lsyl c1 anr)) '(yz_lift pl) 'iy '(yz_lift op) 'cd
									'(yz_lift (iand (iand rr (Lsyl lx ty)) ys)) '(La1i oe) '(La1i ae) '(La1i te) '(yz_lift (yz_lift fo)) '(yz_lift f0) '(yz_lift g0) '(yz_lift bd) '(yz_lift t2) '(yz_lift (iand rg rk)) '(La1i (ax_mp set_is_set yn_set_set))
									'(yz_lift (Lsyl r2 (Lsyl r1 rg))) '(yz_lift (Lsyl sl (Lsyl l2 t2)))))))
						'(!! lc_use j (La1i set_is_set) z))
					)))
		))
