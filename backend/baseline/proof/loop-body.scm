# What a row with a body open has of `next`, for any op
#
#   lc_open_case               what follows from the state and the open body follows from the invariant
#   lc_rec_N                   the word N of the record, as the row reads it
#   lc_not_end_at, lc_behind_op that the record isn't the end, and where the next one is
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
		(prefix (only (backend baseline proof loop-const-next) F) backend/baseline/proof/loop-const-next:))
	(export F state-text open-text node)
	(begin
		(define F (unit "backend/baseline/proof/loop-body"))
		(import-unit F backend/baseline/proof/loop-sum:F)
		(import-unit F backend/baseline/proof/loop-const-next:F)
		(define cat string-append)
		(define dec number->string)
		(define (sym . s) (string->symbol (apply cat s)))
		(define (hidden d) (ilist (car d) (cadr d) 'local (cdddr d)))
		(define (f m x) (cat "(yp_field " m " A blf_" x ")"))
		(define state-text "lc_state O W Y F Z In A H B C U J M v c e d p i u1")
		(define (node l) (cat "lc_open W M A H B C U Z e v d (single_class (rbe_node " l " r x i))"))
		(define (regs-and l) (cat "((rl_regs M A r ∧ rbe_Regs r) ∧ " (node l) ")"))
		(define open-text (cat "((lc_body O W Y F v c k g p d ∧ lc_types g x) ∧ " (regs-and "k") ")"))
		(define inside (cat "((lc_body O W Y F v c k g p d ∧ lc_held M A k g s1 x) ∧ " (regs-and "s1") ")"))
		(define Q1 (cat "((Q ∧ " state-text ") ∧ " inside ")"))
		(define between "lc_between O W Y F Z In A H B C U J M v c e d p i")
		(define within "lc_inside O W Y F Z In A H B C U J M v c e d p i")
		(define either (cat "(" between " ∨ " within ")"))
		(define (over vs s) (foldr (λ (v s) (list '!! 'opsElim v s)) (list 'exp s) vs))
		(define (rest-of body) (cat "((yp_field M A blf_open = lc_record_at U c ∧ yp_field M A blf_body = " body ") ∧ (yp_field M A blf_entry_count = mz ∧ yp_field M A blf_longest = blc_most)) ∧ (((lc_waiting v c ∧ lc_arms_read O W Y F v) ∧ (lc_records M A U v ∧ lc_gens M A U J c p)) ∧ (lc_sites M U Z e c ∧ (lc_known W M C Z d i " body " ∧ lc_first M A C d p i " body ")))"))
		(define at-record "yw_get M (pAdd A #8)")
		(define (rec n) (cat "yw_get M (pAdd (" at-record ") #" n ")"))
		(define (record-word k)
			(define n (dec k))
			(lemma (sym "lc_rec_" n) 'local (list '(Q wff) '(M A X V class) '(nx "Q → yw_get M (pAdd A #8) = X") (list 'v (cat "Q → yw_get M (pAdd X #" n ") = V"))) (cat "Q → " (rec n) " = V")
				(list 'c (cat at-record " = X → pAdd (" at-record ") #" n " = pAdd X #" n) '(by congr)) (list 'g (cat "Q → " (rec n) " = yw_get M (pAdd X #" n ")") '(yx_get_at (Lsyl c nx))) '(mEqTrd g v)))
		(define D0 "(sx_arg1 (rl_head_of R))")
		(define X0 "(sx_arg2 (rl_head_of R))")
		(define E0 "(sx_arg1 R)")
		(define Ef "(sx_arg1 (rl_freed R))")
		(define F
			(add-decls F
				(append (map record-word '(8 16 24 32 40))
					(list
						(lemma 'lc_open_case 'local
							(list '(Q R wff) '(O W Y F Z In A H B C U J M class) '(bound v c e d p i k g s1 r x set) '(hm "Q → yp_field M A blf_held = mz") '(iv "Q → lc_next O W Y F Z In A H B C U J M") '(bo "Q → yp_field M A blf_body = u1") (list 'to (cat "(Q ∧ " state-text ") ∧ " open-text " → R")))
							"Q → R"
							'(hx "lc_held M A k g s1 x → yp_field M A blf_held = mz → s1 = k ∧ lc_types g x" lc_held_free) (list 'hi (cat Q1 " → lc_held M A k g s1 x") '(Lsyl (Lsyl anr anl) anr)) (list 'hf (cat Q1 " → s1 = k ∧ lc_types g x") '(by taut hi hx hm))
							(list 'op (cat Q1 " → " (node "k")) '(mpbid (Lsyl lc_node_as (Lsyl anl hf)) (Lsyl (Lsyl anr anr) anr)))
							(list 'g2 (cat Q1 " → R") '(Lsyl to (iand anl (iand (iand (Lsyl (Lsyl anl anl) anr) (Lsyl anr hf)) (iand (Lsyl (Lsyl anl anr) anr) op)))))
							(list 'g3 (cat "(Q ∧ " state-text ") → ∃ k ∃ g ∃ s1 ∃ r ∃ x " inside " → R") (over '(k g s1 r x) 'g2))
							(list 'iu (cat within " → " state-text " ∧ ∃ k ∃ g ∃ s1 ∃ r ∃ x " inside) 'Lid)
							# with no body open `body` is 0
							(list 'bu (cat between " → lc_state O W Y F Z In A H B C U J M v c e d p i mz ∧ (yp_field M A blf_held = mz ∧ (lc_after O W Y F v c p d ∧ lc_open W M A H B C U Z e v d empty_class))") 'Lid)
							'(bs "lc_state O W Y F Z In A H B C U J M v c e d p i mz → ((pNat p ∧ yp_field M A blf_next = pAdd In p) ∧ (pNat i ∧ yp_field M A blf_pos = pAdd H i)) ∧ (ll_state M A H B C (natv Z) e ∧ lc_rest O W Y F Z A C U J M v c e d p i mz)" Lid)
							(list 'br (cat "lc_rest O W Y F Z A C U J M v c e d p i mz → " (rest-of "mz")) 'Lid)
							(list 'b0 (cat between " → yp_field M A blf_body = mz") '(Lsyl (Lsyl anr (Lsyl anl anl)) (Lsyl br (Lsyl (Lsyl anr anr) (Lsyl bs (Lsyl anl bu))))))
							(list 'n1 "¬ u1 = mz" (bkM-ne 1 0)) '(c1 "yp_field M A blf_body = u1 → (yp_field M A blf_body = mz ↔ u1 = mz)" Teqeq1) (list 'nb (cat "Q → ¬ " between) '(by taut bo n1 c1 b0))
							(list 'g4 (cat "Q ∧ " either " → R") '(by taut nb iu g3)) (list 'g5 (cat "Q → ∃ v ∃ c ∃ e ∃ d ∃ p ∃ i " either " → R") (over '(v c e d p i) 'g4))
							(list 'iw (cat "lc_next O W Y F Z In A H B C U J M → ∃ v ∃ c ∃ e ∃ d ∃ p ∃ i " either) 'Lid) '(by taut iv iw g5))
						(lemma 'lc_state_is 'local '((O W Y F Z In A H B C U J M class) (v c e d p i set)) (cat state-text " → ((pNat p ∧ yp_field M A blf_next = pAdd In p) ∧ (pNat i ∧ yp_field M A blf_pos = pAdd H i)) ∧ (ll_state M A H B C (natv Z) e ∧ (" (rest-of "u1") "))") 'Lid)
						# --The record
						(lemma 'lc_not_end_at 'local
							(list '(Q wff) '(M A In Stop C Z U J H End Source P class) '(m "Q → yi_memory M") '(ab "Q → yb_bits u40 A") (list 'sm (cat "Q → yv_state M A" run-text)) '(nx "Q → yw_get M (pAdd A #8) = pAdd In P") '(np "Q → pNat P") '(st "Q → ¬ paLT Stop (pAdd (pAdd In P) #64)"))
							"Q → ¬ yw_get M (pAdd A #8) = yw_get M A"
							'(ps "Q → yw_get M A = Stop" (lc_stop m ab sm)) '(mo "Q → ¬ pAdd In P = Stop" (Lsyl lc_not_end (iand (iand (lc_in_nat m ab sm) np) st)))
							'(c2 "yw_get M (pAdd A #8) = pAdd In P ∧ yw_get M A = Stop → (yw_get M (pAdd A #8) = yw_get M A ↔ pAdd In P = Stop)" (by congr anl anr)) '(by taut nx ps mo c2))
						(lemma 'lc_behind_op 'local
							(list '(Q wff) '(M A In P T class) '(nn "Q → pNat In ∧ pNat P") '(nx "Q → yw_get M (pAdd A #8) = pAdd In P") (list 'g2 (cat "Q → " (rec "16") " = mz")) '(uq "Q → T = pAdd P #64"))
							(cat "Q → pAdd (pAdd (yw_get M (pAdd A #8)) #64) (pMul (" (rec "16") ") #8) = pAdd In T")
							'(nl "pNat In ∧ pNat P → pAdd (pAdd (pAdd In P) #64) mz = pAdd In (pAdd P #64)" (by lia)) '(mu "pMul mz #8 = mz" (by lia))
							(list 'pc (cat "yw_get M (pAdd A #8) = pAdd In P ∧ " (rec "16") " = mz → pAdd (pAdd (yw_get M (pAdd A #8)) #64) (pMul (" (rec "16") ") #8) = pAdd (pAdd (pAdd In P) #64) (pMul mz #8)") '(by congr anl anr))
							'(pz "pMul mz #8 = mz → pAdd (pAdd (pAdd In P) #64) (pMul mz #8) = pAdd (pAdd (pAdd In P) #64) mz" (by congr)) '(ue "T = pAdd P #64 → pAdd In (pAdd P #64) = pAdd In T" (by congr (opsSym Lid)))
							'(mEqTrd (Lsyl pc (iand nx g2)) (mEqTrd (La1i (ax_mp mu pz)) (mEqTrd (Lsyl nl nn) (Lsyl ue uq)))))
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
							'(by taut k1 a lz e c1 c2 m2 m3))))))
		))
