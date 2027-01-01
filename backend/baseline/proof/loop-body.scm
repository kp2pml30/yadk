# What a row with a body open has of `next`, for any op
#
#   lc_held_free               when no comparison waits, the open statement is the rest of the body
#   lc_not_end_at              the record isn't the end
#   lc_code_start, lc_short_out the output is from 168 to `blc_most` octets long
#   lc_head_facts              what `take` takes is a register, and the places are places with it and without
#   lc_width_up                a width that the row has checked
(define-library (backend baseline proof loop-body)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-ne)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (backend baseline proof number-proofs) num)
		(only (backend baseline proof facts) field)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof safe) fact-theorem)
		(only (backend baseline proof regs-calls) field-area)
		(only (backend baseline proof loop-gone) laid-text run-text)
		(prefix (only (backend baseline proof loop-sum) F) backend/baseline/proof/loop-sum:)
		(prefix (only (backend baseline proof loop-const-walk) F) backend/baseline/proof/loop-const-walk:))
	(export F state-text open-text)
	(begin
		(define F (unit "backend/baseline/proof/loop-body"))
		(import-unit F backend/baseline/proof/loop-sum:F)
		(import-unit F backend/baseline/proof/loop-const-walk:F)
		(define cat string-append)
		(define (hidden d) (ilist (car d) (cadr d) 'local (cdddr d)))
		(define (f m x) (cat "(yp_field " m " A blf_" x ")"))
		(define state-text "lc_state O W Y F Z In A H B C U J M v c e d p i u1")
		(define (node l) (cat "lc_open W M A H B C U Z e v d (single_class (rbe_node " l " r x i))"))
		(define (regs-and l) (cat "((rl_regs M A r ∧ rbe_Regs r) ∧ " (node l) ")"))
		(define open-text (cat "((lc_body O W Y F v c k g p d ∧ lc_types g x) ∧ " (regs-and "k") ")"))
		(define held-2 "((((rbe_name x ∧ rbe_name y) ∧ rbe_name z) ∧ ((yp_field M A blf_held_x = natv x ∧ yp_field M A blf_held_y = natv y) ∧ yp_field M A blf_held_z = natv z)) ∧ (((yp_field M A blf_held = Tb1 u2 ∧ f = sx_bEq y z) ∨ (yp_field M A blf_held = Tb0 (Tb1 u1) ∧ f = sx_bLtu y z)) ∧ ((L = yb_let (natv x) (sxd_op f) K ∧ sx_isList sxt_Bind X) ∧ lc_types G (sx_Cons (sx_bind x (sx_B1 sx_Z)) X))))")
		(define (rest-of body) (cat "((yp_field M A blf_open = lc_record_at U c ∧ yp_field M A blf_body = " body ") ∧ (yp_field M A blf_entry_count = mz ∧ yp_field M A blf_longest = blc_most)) ∧ (((lc_waiting v c ∧ lc_arms_read O W Y F v) ∧ (lc_records M A U v ∧ lc_gens M A U J c p)) ∧ (lc_sites M U Z e c ∧ (lc_known W M C Z d i " body " ∧ lc_first M A C d p i " body ")))"))
		(define D0 "(sx_arg1 (rl_head_of R))")
		(define X0 "(sx_arg2 (rl_head_of R))")
		(define E0 "(sx_arg1 R)")
		(define Ef "(sx_arg1 (rl_freed R))")
		(define F
			(add-decls F
					(list
						(hidden (fact-theorem 'lc_stop 'next '((1 A 64)) '() (list '(wceq (yw_get M A) Stop))))
						(hidden (fact-theorem 'lc_in_nat 'next '((1 A 64)) '() (list '(pNat In))))
						# --Where no comparison waits, the rest of the body is what is left of it
						(lemma 'lc_held_free_1 'local '((M A K G L X class) (bound x y z f set)) "lc_held M A K G L X → yp_field M A blf_held = mz → L = K ∧ lc_types G X"
							(list 'un (cat "lc_held M A K G L X → (yp_field M A blf_held = mz ∧ (L = K ∧ lc_types G X)) ∨ ∃ x ∃ y ∃ z ∃ f " held-2) 'Lid)
							(list 'n5 "¬ mz = Tb1 u2" (bkM-ne 0 5)) (list 'n6 "¬ mz = Tb0 (Tb1 u1)" (bkM-ne 0 6))
							'(c5 "yp_field M A blf_held = mz → (yp_field M A blf_held = Tb1 u2 ↔ mz = Tb1 u2)" Teqeq1) '(c6 "yp_field M A blf_held = mz → (yp_field M A blf_held = Tb0 (Tb1 u1) ↔ mz = Tb0 (Tb1 u1))" Teqeq1)
							(list 'no (cat held-2 " → ¬ yp_field M A blf_held = mz") '(by taut n5 n6 c5 c6))
							(list 'ns (cat "∃ x ∃ y ∃ z ∃ f " held-2 " → ¬ yp_field M A blf_held = mz") '(!! eex x (!! eex y (!! eex z (!! eex f no)))))
							'(by taut un ns))
						(lemma 'lc_held_free 'local '((M A K G L X class)) "lc_held M A K G L X → yp_field M A blf_held = mz → L = K ∧ lc_types G X" '(!! lc_held_free_1 x1 y1 z1 f1))
						(lemma 'lc_node_as 'local '((W M A H B C U Z S V D K L R X I class)) "L = K → (lc_open W M A H B C U Z S V D (single_class (rbe_node L R X I)) ↔ lc_open W M A H B C U Z S V D (single_class (rbe_node K R X I)))"
							'(c "L = K → single_class (rbe_node L R X I) = single_class (rbe_node K R X I)" (by congr)) '(Lsyl lc_open_cg c))
						(lemma 'lc_state_is 'local '((O W Y F Z In A H B C U J M class) (v c e d p i set)) (cat state-text " → ((pNat p ∧ yp_field M A blf_next = pAdd In p) ∧ (pNat i ∧ yp_field M A blf_pos = pAdd H i)) ∧ (ll_state M A H B C (natv Z) e ∧ (" (rest-of "u1") "))") 'Lid)
						# --The record
						(lemma 'lc_not_end 'local '((I P S class)) "(pNat I ∧ pNat P) ∧ ¬ paLT S (pAdd (pAdd I P) #64) → ¬ pAdd I P = S"
							'(z1 "pNat I ∧ pNat P → paLT (pAdd I P) (pAdd (pAdd I P) #64)" (by lia)) '(c "pAdd I P = S → (paLT (pAdd I P) (pAdd (pAdd I P) #64) ↔ paLT S (pAdd (pAdd I P) #64))" (by congr)) '(by taut z1 c))
						(lemma 'lc_not_end_at 'local
							(list '(Q wff) '(M A In Stop C Z U J H End Source P class) '(m "Q → yi_memory M") '(ab "Q → yb_bits u40 A") (list 'sm (cat "Q → yv_state M A" run-text)) '(nx "Q → yw_get M (pAdd A #8) = pAdd In P") '(np "Q → pNat P") '(st "Q → ¬ paLT Stop (pAdd (pAdd In P) #64)"))
							"Q → ¬ yw_get M (pAdd A #8) = yw_get M A"
							'(ps "Q → yw_get M A = Stop" (lc_stop m ab sm)) '(mo "Q → ¬ pAdd In P = Stop" (Lsyl lc_not_end (iand (iand (lc_in_nat m ab sm) np) st)))
							'(c2 "yw_get M (pAdd A #8) = pAdd In P ∧ yw_get M A = Stop → (yw_get M (pAdd A #8) = yw_get M A ↔ pAdd In P = Stop)" (by congr anl anr)) '(by taut nx ps mo c2))
						# --The output
						(hidden (fact-theorem 'lc_code_start 'next '((1 A 64)) '() (list (list 'wn (list 'paLT (list 'yw_get 'M (list 'pAdd 'A (num (field "pos")))) (list 'pAdd 'Out (num 168)))))))
						(lemma 'lc_code_low 'local '((H I P class)) "(pNat H ∧ pNat I) ∧ (P = pAdd H I ∧ ¬ paLT P (pAdd H #168)) → ¬ paLT I #168"
							'(c "P = pAdd H I → (paLT P (pAdd H #168) ↔ paLT (pAdd H I) (pAdd H #168))" (by congr)) '(z "(pNat H ∧ pNat I) ∧ ¬ paLT (pAdd H I) (pAdd H #168) → ¬ paLT I #168" (by lia :cert ((0 1)))) '(by taut c z))
						(lemma 'lc_short_out 'local
							(list '(Q wff) '(N A In Stop C Z U J H End Source I class) '(mn "Q → yi_memory N") '(ab "Q → yb_bits u40 A") (list 'sn (cat "Q → yv_state N A" run-text)) (list 'pm (cat "Q → " (f "N" "pos") " = pAdd H I")) '(hi "Q → pNat H ∧ pNat I") (list 'lg (cat "Q → " (f "N" "longest") " = blc_most"))
								(list 'sh (cat "Q → paLT (yw_sub u40 " (f "N" "pos") " " (f "N" "out") ") " (f "N" "longest"))))
							"Q → paLT I #2143289344"
							(list 'w (cat "Q → " (laid-text "N")) '(lc_laid_where mn ab sn)) '(nb "Q → pNat A" (yz_nat ab)) '(ar "Q → ya_area N A blc_size_arena" (lw_arena sn ab))
							(list 'bp (cat "Q → yb_bits u40 " (f "N" "pos")) (list 'yz_word_bits (list 'yz_get 'mn (field-area 'pos 'ar 'nb)))) (list 'bh (cat "Q → yb_bits u40 " (f "N" "out")) (list 'yz_word_bits (list 'yz_get 'mn (field-area (field "out") 'ar 'nb))))
							(list 'lp (cat "yb_bits u40 " (f "N" "pos") " → pNat " (f "N" "pos") " ∧ paLT " (f "N" "pos") " #18446744073709551616") 'rl_word_lt) (list 'c1 (cat (f "N" "pos") " = pAdd H I → (paLT " (f "N" "pos") " #18446744073709551616 ↔ paLT (pAdd H I) #18446744073709551616)") '(by congr))
							'(l1 "(pNat H ∧ pNat I) ∧ paLT (pAdd H I) #18446744073709551616 → paLT I #18446744073709551616" (by lia :cert ((0 1)))) '(wi "pNat I ∧ paLT I #18446744073709551616 → yb_bits u40 I" rl_word) '(bi "Q → yb_bits u40 I" (by taut bp lp c1 pm hi l1 wi))
							(list 'oh (cat "Q → " (f "N" "out") " = H") '(by taut w)) (list 'c3 (cat (f "N" "out") " = H → pAdd I " (f "N" "out") " = pAdd I H") '(by congr)) '(co "pNat H ∧ pNat I → pAdd I H = pAdd H I" (by lia))
							(list 'su (cat "Q → yw_sub u40 " (f "N" "pos") " " (f "N" "out") " = I") '(Lsyl yw_sub_known (iand (iand bp bh) (iand bi (mEqTrd (Lsyl c3 oh) (mEqTrd (Lsyl co hi) (opsSym pm)))))))
							(list 'c4 (cat "yw_sub u40 " (f "N" "pos") " " (f "N" "out") " = I ∧ " (f "N" "longest") " = blc_most → (paLT (yw_sub u40 " (f "N" "pos") " " (f "N" "out") ") " (f "N" "longest") " ↔ paLT I blc_most)") '(by congr anl anr))
							'(y "Q → paLT I blc_most" (mpbid (Lsyl c4 (iand su lg)) sh)) '(z "Q → paLT I #2143289344" y) 'z)
						# --The registers
						(lemma 'lc_head_facts 'local '((Q wff) (N A R class) (mn "Q → yi_memory N") (ar "Q → ya_area N A blc_size_arena") (rg "Q → rl_regs N A R") (rr "Q → rbe_Regs R"))
							(cat "Q → ((sx_isNat " D0 " ∧ sx_isNat " X0 ") ∧ abl_num " D0 ") ∧ ((sx_isPlaces " E0 " ∧ sx_isPlaces " Ef ") ∧ ¬ sx_head (sx_arg2 R) = sym_Nil)")
							'(hd "Q → rl_head_of R ∈ sxt_Slot ∧ rl_slot (rl_first N A) (rl_head_of R)" (rl_first_is (iand mn ar) rg)) (list 'sl (cat "rl_head_of R ∈ sxt_Slot → sx_isNat " D0 " ∧ sx_isNat " X0) 'rl_slot_nat)
							(list 's0 (cat "rl_slot (rl_first N A) (rl_head_of R) → (paLT (natv " D0 ") u10 ∧ paLT (natv " X0 ") u1000) ∧ rl_first N A = pAdd (pMul (natv " D0 ") u1000) (natv " X0 ")") 'Lid) (list 'nu (cat "sx_isNat " D0 " ∧ paLT (natv " D0 ") u10 → abl_num " D0) 'Lid)
							'(pl "Q → rl_places N A (sx_arg1 R)" (Lsyl (Lsyl (Lsyl anl anl) rl_regs_parts) rg)) '(sp "Q → sx_isPlaces (sx_arg1 R) ∧ paLT (yp_field N A blf_gen) u1000000000000" (rl_places_ok pl))
							(list 'et (cat "sx_isPlaces " E0 " → sx_isNat " D0 " → sx_isNat " X0 " → sx_isPlaces (bl_evict " E0 " " D0 " " X0 ")") 'bl_evictTy) (list 'a0 (cat "sx_arg1 (sx_regs (bl_evict " E0 " " D0 " " X0 ") (sx_arg2 R)) = bl_evict " E0 " " D0 " " X0) 'sx_arg1Node)
							(list 'a1 (cat Ef " = bl_evict " E0 " " D0 " " X0) 'a0) (list 'ec (cat Ef " = bl_evict " E0 " " D0 " " X0 " → (sx_isPlaces " Ef " ↔ sx_isPlaces (bl_evict " E0 " " D0 " " X0 "))") 'sx_indCong)
							'(u "rbe_Regs R → abl_regsOk R ∧ rbe_queue (sx_arg2 R)" Lid) '(ko "abl_regsOk R ↔ (sx_isRegs R ∧ sx_head (sx_arg2 R) = sym_Cons) ∧ (abl_homesOk (sx_arg1 R) (sx_arg2 R) ∧ abl_queue (sx_arg2 R))" abl_regsParts)
							(list 'no "¬ sym_Cons = sym_Nil" (sx-sym-ne 'Cons 'Nil)) '(n1 "sx_head (sx_arg2 R) = sym_Cons → (sx_head (sx_arg2 R) = sym_Nil ↔ sym_Cons = sym_Nil)" Teqeq1)
							(list 'z1 (cat "Q → (sx_isNat " D0 " ∧ sx_isNat " X0 ") ∧ abl_num " D0) '(by taut hd sl s0 nu)) (list 'z2 (cat "Q → sx_isPlaces " E0 " ∧ sx_isPlaces " Ef) '(by taut sp z1 et a1 ec)) '(z3 "Q → ¬ sx_head (sx_arg2 R) = sym_Nil" (by taut rr u ko no n1)) '(iand z1 (iand z2 z3)))
						(lemma 'lc_width_up 'local '((X class)) "yb_bits u40 X ∧ paLT (yw_sub u40 X u1) #64 → paLT mz X ∧ ¬ paLT #64 X"
							(list 'k1 "yb_bits u40 u1" (list 'ax_mp (list 'iani (bkM-nat 1) (bkM-lt 1 (expt 2 64))) 'rl_word)) '(a "yb_bits u40 X ∧ yb_bits u40 u1 → yb_bits u40 (yw_sub u40 X u1) ∧ yv_sub u40 X u1 (yw_sub u40 X u1)" yw_sub_is)
							'(u "yv_sub u40 X u1 (yw_sub u40 X u1) → paRem (pAdd (yw_sub u40 X u1) u1) (pow2 u40) X" Lid) '(lx "yb_bits u40 X → pNat X ∧ paLT X #18446744073709551616" rl_word_lt) '(lz "yb_bits u40 (yw_sub u40 X u1) → pNat (yw_sub u40 X u1) ∧ paLT (yw_sub u40 X u1) #18446744073709551616" rl_word_lt)
							(list 'n "pNat (yw_sub u40 X u1) → pNat (pAdd (yw_sub u40 X u1) u1)" (list 'lc_add_nat (bkM-nat 1)))
							'(m1 "pNat (yw_sub u40 X u1) ∧ paLT (yw_sub u40 X u1) #64 → paLT (pAdd (yw_sub u40 X u1) u1) #18446744073709551616" (by lia :cert ((0 1)))) '(m2 "pNat (yw_sub u40 X u1) ∧ paLT (yw_sub u40 X u1) #64 → ¬ paLT #64 (pAdd (yw_sub u40 X u1) u1)" (by lia :cert ((0 1)))) '(m3 "pNat (yw_sub u40 X u1) → paLT mz (pAdd (yw_sub u40 X u1) u1)" (by lia))
							'(r "(pNat (pAdd (yw_sub u40 X u1) u1) ∧ paLT (pAdd (yw_sub u40 X u1) u1) #18446744073709551616) ∧ (pNat X ∧ paRem (pAdd (yw_sub u40 X u1) u1) (pow2 u40) X) → X = pAdd (yw_sub u40 X u1) u1" rl_rem_small)
							'(e "yb_bits u40 X ∧ paLT (yw_sub u40 X u1) #64 → X = pAdd (yw_sub u40 X u1) u1" (by taut k1 a u lx lz n m1 r))
							'(c1 "X = pAdd (yw_sub u40 X u1) u1 → (paLT mz X ↔ paLT mz (pAdd (yw_sub u40 X u1) u1))" (by congr)) '(c2 "X = pAdd (yw_sub u40 X u1) u1 → (paLT #64 X ↔ paLT #64 (pAdd (yw_sub u40 X u1) u1))" (by congr))
							'(by taut k1 a lz e c1 c2 m2 m3)))))
		))
