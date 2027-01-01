# The walk of `const` from its row to `next`
#
#   lc_item_N                  the word N of the item, as the rows read it
#   lc_returns_BLOCK           where a call returns to, by the word in its frame
#   lc_const_back              from where `assign` returns to
#   lc_const_call              `assign`, by its contract
#   lc_const_row               the row
(define-library (backend baseline proof loop-const-walk)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (backend baseline proof walk) term->text)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof facts) field)
		(only (backend baseline proof states) sets variables-of number-of-block)
		(only (backend baseline proof closed) block-of)
		(only (backend baseline proof regs-calls) field-area)
		(only (backend baseline proof loop-way) facts-at)
		(only (backend baseline proof loop-gone) run-text)
		(prefix (only (backend baseline proof loop-row) F) backend/baseline/proof/loop-row:)
		(prefix (only (backend baseline proof loop-const) F) backend/baseline/proof/loop-const:))
	(export F returns returns-as)
	(begin
		(define F (unit "backend/baseline/proof/loop-const-walk"))
		(import-unit F backend/baseline/proof/loop-row:F)
		(import-unit F backend/baseline/proof/loop-const:F)
		(define cat string-append)
		(define dec number->string)
		(define (sym . s) (string->symbol (apply cat s)))
		(define (f m x) (cat "(yp_field " m " A blf_" x ")"))
		(define (same x n m) (cat (f n x) " = " (f m x)))
		(define (lift s) (list 'yz_lift s))

		# --The item
		(define item "lc_item N A X0 X1 X2 X3 X4 X5 X6 X7 X8")
		(define (word k) (cat "(yw_get N (pAdd (yw_get N (pAdd A #16)) #" (dec k) "))"))
		(define (item-word k)
			(define x (cat "X" (dec (quotient k 8))))
			(lemma (sym "lc_item_" (dec k)) 'local (list '(Q wff) '(N A X0 X1 X2 X3 X4 X5 X6 X7 X8 class) '(nb "Q → pNat A") (list 'it (cat "Q → " item))) (cat "Q → " (word k) " = " x)
				(list 'd (cat item " → yw_get N (pAdd A #16) = pAdd A #24") '(by taut (lc_item N A X0 X1 X2 X3 X4 X5 X6 X7 X8))) (list 'v (cat item " → yw_get N (pAdd A #" (dec (+ k 24)) ") = " x) '(by taut (lc_item N A X0 X1 X2 X3 X4 X5 X6 X7 X8)))
				(list 'c (cat "yw_get N (pAdd A #16) = pAdd A #24 → pAdd (yw_get N (pAdd A #16)) #" (dec k) " = pAdd (pAdd A #24) #" (dec k)) '(by congr)) (list 'a (cat "pNat A → pAdd (pAdd A #24) #" (dec k) " = pAdd A #" (dec (+ k 24))) '(by lia))
				'(mEqTrd (yx_get_at (mEqTrd (Lsyl c (Lsyl d it)) (Lsyl a nb))) (Lsyl v it))))

		# --Where a call returns to
		# PREDICATE says that the word is the address of a block with these TYPES
		(define (returns-as block frame predicate types)
			(define B (cat "bln_" block))
			(define field-of (cat "blf_" frame))
			(lemma (sym "lc_returns_" block) 'local
				(list '(Q wff) '(P L N A class) '(has "blb_has P") '(links "Q → yw_links P L") '(alone "Q → yw_alone L") '(m "Q → yi_memory N") '(b "Q → pNat A") '(ar "Q → ya_area N A blc_size_arena") (list 'w (cat "Q → ya_word N (pAdd A " field-of ") u8 (yw_word L " B ")")))
				(cat "Q → " predicate " P L N A " field-of " " B)
				(list 'af (cat "Q → ya_area N (pAdd A " field-of ") u8") (field-area (field frame) 'ar 'b))
				(list 'e (cat "yi_memory N ∧ ya_area N (pAdd A " field-of ") u8 → ya_word N (pAdd A " field-of ") u8 (yw_word L " B ") → yp_field N A " field-of " = yw_word L " B) 'yp_get)
				(list 'q (cat "pr " B " (pr " types " blb_" block ") ∈ P") (list 'ax_mp 'has (sym "blb_at_" block)))
				(list 't (cat "(yw_links P L ∧ yw_alone L) ∧ pr " B " (pr " types " blb_" block ") ∈ P → yw_target P L " types " " B " (yw_word L " B ")") (list 'yw_target_word (list 'ax_mp (bkM-nat (number-of-block (string->symbol block))) 'yn_number) 'ym_pair_set))
				(list 'c (cat "yp_field N A " field-of " = yw_word L " B " → (yw_target P L " types " " B " (yp_field N A " field-of ") ↔ yw_target P L " types " " B " (yw_word L " B "))") '(by congr))
				(list 'z (cat "Q → yw_target P L " types " " B " (yp_field N A " field-of ")") '(by taut links alone q t c m af e w)) (list 'out (cat "Q → " predicate " P L N A " field-of " " B) 'z) 'out))
		(define (returns block frame) (returns-as block frame "yp_returns" "(sxd_from1 (sxd_cons (yb_bv u40) mz))"))

		# --What is so at `next`, in M, and of the record there
		(define let-node "(rbe_node (yb_let (natv y) (yb_const (natv w) (natv a)) h) r x i)")
		(define (next m) (cat "pair bln_next (pair (yp_1 A) (pair " m " Tr))"))
		(define goal "lc_to P L All Exit Ends")
		(define (state m) (cat "yv_state " m " A" run-text))
		(define classes '(P L Exit All Ends Tr O W Y F A In Stop C Z U J H End Source B))
		(define used '(v c e d p i g r x y w a h u))
		(define at-next
			(list '(m "Q → yi_memory M") '(b "Q → yb_bits u40 A") (list 's (cat "Q → " (state "M"))) '(bl "Q → pr z1 z3 ∈ W → word_below (natv Z) z1") '(st "Q → lc_state O W Y F Z In A H B C U J M v c e d p i u1") '(hm "Q → yp_field M A blf_held = mz")
				'(rr "Q → rbe_Regs r") '(tn "Q → sx_isNat y ∧ (sx_isNat w ∧ sx_isNat a)") '(vb "Q → yb_bits (natv w) (natv a)")
				(list 'op (cat "Q → lc_open W M A H B C U Z e v d (single_class " let-node ")")) '(bd "Q → lc_body O W Y F v c h (yb_set g (natv y) (yb_bv (natv w))) u d") '(uq "Q → u = pAdd p #64") '(ty "Q → lc_types g x")))
		(define program (list '(has "blb_has P") '(keeps "yk_part P L All All yk_all") '(links "Q → yw_links P L") '(sh "is_set Tr") (list 'l (cat "lc_layer All L A" run-text))))
		(define (goes-on e) (list 'to (cat "Q ∧ ((yi_memory " e " ∧ " (state e) ") ∧ (lc_next O W Y F Z In A H B C U J " e " ∧ " (next e) " ∈ All)) → " (next e) " ∈ " goal)))
		(define zs '(z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17))
		(define marks '(mk "Q → yj_branches M U (lc_record_at U c) J (yp_field M A blf_change) H End"))
		(define placed "rl_place_word D A T")
		# at the row, in N
		(define at-row
			(list '(alone "Q → yw_alone L") '(su "is_set M") (list 'inn (cat "Q → " (next "M") " ∈ All")) (list 'kn (cat "Q → yi_memory N ∧ (" (state "N") " ∧ (yv_at_sink_const N A" run-text " ∧ yb_bits u40 A))")) '(wy "Q → lc_way M N A") (list 'it (cat "Q → " item))
				'(q3 "Q → X3 = natv y") '(q1 "Q → X1 = natv w") '(q7 "Q → X7 = natv a") (list 'nn (cat "Q → " (f "N" "next") " = pAdd In u")) '(rl "Q → rl_regs M A r")))
		(define TW (cat "(yw_add u40 (yw_shl u40 u8 " (word 8) ") u2)"))
		(define VW (word 56))
		(define (gen-word m) (cat "(yw_add u40 " TW " (yw_shl u40 u10 " (f m "gen") "))"))
		(define frame-window "(union_class (ym_window (pAdd A blf_assign_frame) u8) empty_class)")
		(define at-call (cat "yp_at bln_assign (yp_4 A (yp_place_of A (natv y)) (rl_place_word D A " TW ") " VW ") D Tr"))
		(define as-called (cat "pair bln_assign (pair (yp_4 A (pAdd (pAdd A blf_places) (pMul " (word 24) " u10)) " (gen-word "N") " " VW ") (pair D Tr))"))
		(define back-facts (cat "yi_memory E ∧ (" (state "E") " ∧ yb_bits u40 A)"))
		(define Q2 (cat "(Q ∧ pair bln_sink_const_39 (pair (yp_1 A) (pair E Tr)) ∈ All)"))
		(define rest-39 (cat "(" (state "E") " ∧ yb_bits u40 A)"))
		(define Q3 (cat "((" Q2 " ∧ " rest-39 ") ∧ " (next "E") " ∈ All)"))
		(define up3 '(Lsyl (Lsyl anl anl) anl))
		(define (up s) (list 'Lsyl s up3))

		(define F
			(add-decls F
				(append (map item-word '(8 24 56))
					(list
						(returns "sink_const_39" "assign_frame")
						(lemma 'lc_const_back 'local
							(append (list (append classes '(M D E T V class)) (append '(bound) (append used '(set))) (list 'Q (cons 'wff used)) (append '(bound n j) (append zs '(set))))
								(append program (append at-next
									(list marks '(go "Q → lc_gone M D A C U J Z c H B e e") (list 'px (cat "Q → " (same "pos" "D" "M"))) (list 'nx (cat "Q → " (f "D" "next") " = pAdd In u")) '(md "Q → yi_memory D") (list 'sd (cat "Q → " (state "D"))) (list 'rm (cat "Q → ¬ paLT H (pAdd " (f "D" "change") " #24)"))
										'(le "is_set E") (list 'asg (cat "Q → yp_assigned D E A (yp_place_of A (natv y)) (" placed ") V")) (list 'gw (cat "Q → yw_lshr u40 u10 (" placed ") = " (f "D" "gen"))) '(rg "Q → rl_regs E A (bl_set r y (sx_pConst a))") '(yl "Q → paLT (natv y) u1000") (goes-on "E")))))
							(cat "Q → pair bln_sink_const_39 (pair (yp_1 A) (pair E Tr)) ∈ " goal)
							(list 'k (cat Q2 " → " back-facts) (list 'Lsyl (list 'ax_mp 'l (ilist '!! 'lk_sink_const_39 (append (sets (variables-of (block-of 'sink_const_39))) '(le sh)))) 'anr))
							(list 'dn (cat Q3 " → lc_next O W Y F Z In A H B C U J E")
								(append '(!! lc_const_done v c e d p i g r x y w a h u j) (append zs
									(append (map up '(m b s mk bl st hm go px nx md sd rm)) (append (list '(Lsyl anl (Lsyl k (Lsyl anl anl))) '(Lsyl anl (Lsyl anr anl))) (map up '(asg gw rg rr tn vb yl op bd uq ty)))))))
							(list 'nt (cat Q3 " → " (next "E") " ∈ " goal) (list 'Lsyl 'to (list 'iand up3 '(iand (iand (Lsyl anl (Lsyl k (Lsyl anl anl))) (Lsyl anl (Lsyl anr anl))) (iand dn anr)))))
							(list 'n2 (cat Q2 " ∧ " rest-39 " → " (next "E") " ∈ " goal) '(Lsyl (lc_to_if ym_pair_set) (exp nt)))
							(list 'bk (cat Q2 " → pair bln_sink_const_39 (pair (yp_1 A) (pair E Tr)) ∈ " goal) '(!! yu_sink_const_39 n has keeps (yz_lift links) (La1i (iani le sh)) k n2))
							'(Lsyl (lc_to_if ym_pair_set) (exp bk)))
						(lemma 'lc_width_low 'local '((B class)) "pNat B ∧ ¬ paLT #64 B → paLT B #256" '(by lia :cert ((0 1))))
						(lemma 'lc_short_low 'local '((B class)) "pNat B ∧ paLT B u10000 → paLT B u10000000000000000" '(by lia :cert ((0 1))))
						(lemma 'lc_const_call 'local
							(append (list (append classes '(M N D X0 X1 X2 X3 X4 X5 X6 X7 X8 class)) (append '(bound) (append used '(set))) (list 'Q (cons 'wff used)) (append '(bound n j q) (append zs '(set))))
								(append program (append at-next (append at-row
									(list '(md "Q → yi_memory D") '(si "is_set D") (list 'sw (cat "Q → ya_same_but N D " frame-window)) '(wf "Q → ya_word D (pAdd A blf_assign_frame) u8 (yw_word L bln_sink_const_39)") (list 'sd (cat "Q → " (state "D")))
										(list 'yb (cat "Q → paLT " (word 24) " u1000")) (list 'vw (cat "Q → yb_bits u40 " VW)) (goes-on "q"))))))
							(cat "Q → " as-called " ∈ " goal)
							'(nb "Q → pNat A" (yz_nat b)) '(mn "Q → yi_memory N" (Lsyl anl kn)) (list 'sn (cat "Q → " (state "N")) '(Lsyl (Lsyl anl anr) kn)) '(fn "Q → yv_at_sink_const N A In Stop C (natv Z) U J H End Source" (Lsyl (Lsyl anl (Lsyl anr anr)) kn))
							'(so "lc_state O W Y F Z In A H B C U J M v c e d p i u1 → ((pNat p ∧ yp_field M A blf_next = pAdd In p) ∧ (pNat i ∧ yp_field M A blf_pos = pAdd H i)) ∧ (ll_state M A H B C (natv Z) e ∧ lc_rest O W Y F Z A C U J M v c e d p i u1)" Lid)
							'(rs "Q → lc_rest O W Y F Z A C U J M v c e d p i u1" (by taut st so)) '(tl "Q → ll_state M A H B C (natv Z) e" (by taut st so))
							'(ru "lc_rest O W Y F Z A C U J M v c e d p i u1 → ((yp_field M A blf_open = lc_record_at U c ∧ yp_field M A blf_body = u1) ∧ (yp_field M A blf_entry_count = mz ∧ yp_field M A blf_longest = blc_most)) ∧ (((lc_waiting v c ∧ lc_arms_read O W Y F v) ∧ (lc_records M A U v ∧ lc_gens M A U J c p)) ∧ (lc_sites M U Z e c ∧ (lc_known W M C Z d i u1 ∧ lc_first M A C d p i u1)))" Lid)
							'(om "Q → yp_field M A blf_open = lc_record_at U c" (by taut rs ru)) '(wt "Q → lc_waiting v c" (by taut rs ru)) '(nc "Q → pNat c" (Lsyl lc_waiting_nat wt))
							'(mk "Q → yj_branches M U (lc_record_at U c) J (yp_field M A blf_change) H End" (lc_marks (yz_set_from1 (yz_set_cons ym_pair_set (ax_mp pZeroNat yn_number))) su sh (La1i l) inn om))
							# at the call
							(list 'ro (cat "Q → ¬ paLT H (pAdd " (f "N" "change") " #24)") '(lc_room_const mn b sn fn))
							(list 'rd (cat "Q → (lc_gone M D A C U J Z c H B e e ∧ rl_regs D A r) ∧ ((" (same "pos" "D" "M") " ∧ (" (same "next" "D" "N") " ∧ " (same "gen" "D" "N") ")) ∧ ¬ paLT H (pAdd " (f "D" "change") " #24))")
								(append '(!! lc_ready_assign_frame z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16) (append '() '(m b s wy sn md sw ro om nc tl rl))))
							'(go "Q → lc_gone M D A C U J Z c H B e e" (Lsyl (Lsyl anl anl) rd)) '(re "Q → rl_regs D A r" (Lsyl (Lsyl anr anl) rd)) (list 'px (cat "Q → " (same "pos" "D" "M")) '(Lsyl (Lsyl anl (Lsyl anl anr)) rd)) (list 'rm (cat "Q → ¬ paLT H (pAdd " (f "D" "change") " #24)") '(Lsyl (Lsyl anr anr) rd))
							(list 'nx (cat "Q → " (f "D" "next") " = pAdd In u") '(mEqTrd (Lsyl (Lsyl anl (Lsyl anr (Lsyl anl anr))) rd) nn)) (list 'ge (cat "Q → " (same "gen" "D" "N")) '(Lsyl (Lsyl anr (Lsyl anr (Lsyl anl anr))) rd))
							'(ar "Q → ya_area D A blc_size_arena" (lw_arena sd b)) (list 'gb (cat "Q → yb_bits u40 " (f "D" "gen")) (list 'yz_word_bits (list 'yz_get 'md (field-area 'gen 'ar 'nb))))
							# the words that it gets
							(list 'w24 (cat "Q → " (word 24) " = natv y") '(mEqTrd (lc_item_24 nb it) q3)) (list 'w8 (cat "Q → " (word 8) " = natv w") '(mEqTrd (lc_item_8 nb it) q1)) (list 'w56 (cat "Q → " (word 56) " = natv a") '(mEqTrd (lc_item_56 nb it) q7))
							(list 'c1 (cat (word 24) " = natv y → (paLT " (word 24) " u1000 ↔ paLT (natv y) u1000)") '(by congr)) '(yl "Q → paLT (natv y) u1000" (by taut yb w24 c1))
							'(b1 "yb_bits (natv w) (natv a) → pNat (natv w) ∧ ¬ paLT u40 (natv w)" (by taut (yb_bits (natv w) (natv a)))) '(b2 "pNat (natv w) ∧ ¬ paLT #64 (natv w) → paLT (natv w) #256" lc_width_low)
							(list 'c2 (cat (word 8) " = natv w → (pNat " (word 8) " ↔ pNat (natv w))") '(by congr)) (list 'c3 (cat (word 8) " = natv w → (paLT " (word 8) " u100 ↔ paLT (natv w) u100)") '(by congr))
							(list 't8 (cat "Q → pNat " (word 8) " ∧ paLT " (word 8) " u100") '(by taut vb b1 b2 w8 c2 c3))
							(list 'tw (cat "Q → (pNat " TW " ∧ paLT " TW " u10000) ∧ yw_trunc u40 u8 " TW " = u2") '(Lsyl lc_number_word t8))
							(list 'tp (cat "Q → (pNat " TW " ∧ paLT " TW " u10000) ∧ rl_place " TW " " VW " (sx_pConst a)") '(iand (Lsyl anl tw) (Lsyl lc_number_place (iand t8 (opsSym w56)))))
							(list 'gw (cat "Q → yw_lshr u40 u10 (rl_place_word D A " TW ") = " (f "D" "gen")) '(!! lc_gen_word z1 md ar re (Lsyl anl tp) gb))
							(list 'tb (cat "Q → yb_bits u40 " TW) '(Lsyl rl_word (iand (Lsyl (Lsyl anl anl) tp) (Lsyl lc_short_low (Lsyl anl tp)))))
							(list 'wb (cat "Q → yb_bits u40 (rl_place_word D A " TW ") ∧ yb_bits u40 " VW) (list 'iand (list 'yz_left (list 'yz_add_any 'tb (list 'yz_left (list 'yz_shl_any (bkM-nat 16) 'gb)))) 'vw))
							'(ba "Q → yp_returns P L D A blf_assign_frame bln_sink_const_39" (lc_returns_sink_const_39 has links alone md nb ar wf))
							(list 'kb (cat "Q ∧ (yp_assigned D q A (yp_place_of A (natv y)) (rl_place_word D A " TW ") " VW " ∧ rl_regs q A (bl_set r y (sx_pConst a))) → yp_at bln_sink_const_39 (yp_1 A) q Tr ∈ " goal)
								(append '(!! lc_const_back) (append used (append '(n j) (append zs
									(append '(has keeps (yz_lift links) sh l) (append (map (λ (h) (lift (car h))) at-next)
										(append (map lift '(mk go px nx md sd rm)) '(set_is_set (Lsyl anl anr) (yz_lift gw) (Lsyl anr anr) (yz_lift yl) (Lsyl to (iand (Lsyl anl anl) anr)))))))))))
							(list 'ca (cat "Q → yp_at bln_assign (yp_4 A (yp_place_of A (natv y)) (rl_place_word D A " TW ") " VW ") D Tr ∈ yk_until P L yp_assign_in Exit (" goal ")")
								'(!! rl_does_assign q has links (La1i (iani si sh)) md (lc_can md b sd rm) re (iand (Lsyl anl tn) yl) (Lsyl sx_isPlace_pConst (Lsyl (Lsyl anr anr) tn)) tp wb ba kb))
							(list 'su2 (cat "yk_until P L yp_assign_in Exit (" goal ") ⊆ " goal) '(ax_mp keeps lc_to_call))
							(list 'sb (cat "yk_until P L yp_assign_in Exit (" goal ") ⊆ " goal " → " at-call " ∈ yk_until P L yp_assign_in Exit (" goal ") → " at-call " ∈ " goal) '(yp_sub ym_pair_set))
							(list 'in2 (cat "Q → " at-call " ∈ " goal) '(Lsyl (ax_mp su2 sb) ca))
							(list 'ew (cat (same "gen" "D" "N") " → " (gen-word "D") " = " (gen-word "N")) '(by congr))
							(list 'es (cat "(" (word 24) " = natv y ∧ " (gen-word "D") " = " (gen-word "N") ") → " as-called " = pair bln_assign (pair (yp_4 A (pAdd (pAdd A blf_places) (pMul (natv y) u10)) " (gen-word "D") " " VW ") (pair D Tr))")
								'(by congr (opsSym anr)))
							(list 'eq (cat "Q → " at-call " ∈ " goal " → " as-called " ∈ " goal) '(Lsyl xElL (opsSym (Lsyl es (iand w24 (Lsyl ew ge))))))
							'(by taut eq in2))
						(lemma 'lc_const_row 'local
							(append (list (append classes '(M N X0 X1 X2 X3 X4 X5 X6 X7 X8 class)) (append '(bound) (append used '(set))) (list 'Q (cons 'wff used)) (append '(bound n t j q) (append zs '(set))))
								(append program (append at-next (append at-row (list '(refuses "lc_refuses Exit") '(ns "is_set N") (goes-on "q"))))))
							(cat "Q → pair bln_sink_const (pair (yp_1 A) (pair N Tr)) ∈ " goal)
							(list '!! 'yu_sink_const 'n 'has 'keeps 'links '(La1i (iani ns sh)) 'kn
								(let ((of (λ (s) (list 'Lsyl s '(Lsyl (Lsyl anl anl) (Lsyl anl anl))))) (mem (λ (s) (list 'Lsyl s '(Lsyl anr anl)))))
									(append '(!! lc_const_call) (append used (append '(t j q) (append zs
										(append (list 'has 'keeps (of 'links) 'sh 'l) (append (map (λ (h) (of (car h))) at-next) (append (map (λ (h) (if (eq? (car h) 'su) 'su (of (car h)))) at-row)
											(list (mem 'anl) 'set_is_set (mem '(Lsyl anl anr)) (mem '(Lsyl anr anr)) '(Lsyl anl anr) '(Lsyl (Lsyl anr anl) (Lsyl anl anl)) '(Lsyl anr (Lsyl anr (Lsyl anr (Lsyl anr (Lsyl anr (Lsyl anr anr))))))
												(list 'Lsyl 'to (list 'iand (list 'Lsyl '(Lsyl (Lsyl anl anl) (Lsyl anl anl)) 'anl) 'anr)))))))))))
								'(lw_refused has keeps (Lsyl links (Lsyl (Lsyl anl anl) anl)) refuses (La1i (iani ns sh)) (iand (Lsyl (Lsyl anl kn) (Lsyl (Lsyl anl anl) anl)) anr))
								'(lw_refused has keeps (Lsyl links (Lsyl anl anl)) refuses (La1i (iani ns sh)) (iand (Lsyl (Lsyl anl kn) (Lsyl anl anl)) anr))))
						))))
		))
