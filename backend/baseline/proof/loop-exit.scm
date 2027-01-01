# `exit` from `next`, over `ended`, to `next` with no body open
#
#   lc_exit_done               `lc_next` behind it: M is the memory at the record, N that at the row, E that at `ended` and T that at `next`
#   lc_exit_row, lc_exit_at    from the row's memory, and from `next`, with the record read
#   lc_exit                    the theorem
(define-library (backend baseline proof loop-exit)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-ne)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof loop-gone) laid-text state-hyps run-text)
		(only (backend baseline proof closed) set-of-block)
		(only (backend baseline proof loop-ran) ran)
		(only (backend baseline proof loop-sum) goal at)
		(only (backend baseline proof loop-body) state-text open-text)
		(only (backend baseline proof loop-leave) exit-at)
		(only (backend baseline proof loop-exit-walk) behind-text exit-code)
		(only (backend baseline proof loop-add) bl inn known-of next next-facts parts-of-state program reading-hyps rename rows run-classes state to zs)
		(prefix (only (backend baseline proof loop-close) F) backend/baseline/proof/loop-close:)
		(prefix (only (backend baseline proof loop-leave) F) backend/baseline/proof/loop-leave:)
		(prefix (only (backend baseline proof loop-exit-walk) F) backend/baseline/proof/loop-exit-walk:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-exit"))
		(import-unit F backend/baseline/proof/loop-close:F)
		(import-unit F backend/baseline/proof/loop-leave:F)
		(import-unit F backend/baseline/proof/loop-exit-walk:F)
		(define cat string-append)
		(define dec number->string)
		(define (sym . s) (string->symbol (apply cat s)))
		(define (f m x) (cat "(yp_field " m " A blf_" x ")"))
		(define (same x n m) (cat (f n x) " = " (f m x)))
		(define (of s p) (list 'Lsyl s p))
		(define (path . ps) (let loop ((ps ps)) (if (null? (cdr ps)) (car ps) (of (car ps) (loop (cdr ps))))))
		(define (lift s) (list 'yz_lift s))
		(define used '(v c e d p i k g r x y q))
		(define here (exit-at "v c"))
		(define G (exit-code "r" "y"))
		(define ran-row '(("D" "N") ("K" "c") ("X0" "e") ("I" "i")))
		(define ran-end (rename ran-row (ran "E" G "#32" "r")))
		(define body-window "(union_class (ym_window (pAdd A #12584) #8) empty_class)")
		(define here-hyps (list (list 'st (cat "Q → " state-text)) '(hm "Q → yp_field M A blf_held = mz") (list 'ot (cat "Q → " open-text)) (list 'ab (cat "Q → " here))))
		(define open-rl '(Lsyl (Lsyl anl (Lsyl anl anr)) ot)) (define open-rr '(Lsyl (Lsyl anr (Lsyl anl anr)) ot))
		(define nat-y '(Lsyl (Lsyl (Lsyl anl anl) anl) ab))
		(define record-of '(Lsyl (Lsyl anr anr) ab)) # the address behind it, and that it is in the input
		(define (quiet tag m n . how)
			(list tag (cat "Q → lc_gone " m " " n " A C U J Z c H B e e ∧ ((rl_regs " n " A r ∧ " (same "change" n m) ") ∧ " (same "pos" n m) ")") (append '(!! lc_quiet_way z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15) how)))
		(define (gone-of m n s r) (cat "lc_gone " m " " n " A C U J Z c H B " s " " r))

		# --Behind the row
		(define done-hyps
			(append (state-hyps "M") (cons bl (append here-hyps
				(list '(mk "Q → yj_branches M U (lc_record_at U c) J (yp_field M A blf_change) H End") (list 'go (cat "Q → " (gone-of "M" "N" "e" "e"))) (list 'po (cat "Q → " (same "pos" "N" "M"))) (list 'nn (cat "Q → " (f "N" "next") " = pAdd In q"))
					'(mn "Q → yi_memory N") (list 'sn (cat "Q → " (state "N"))) '(me "Q → yi_memory E") (list 'se (cat "Q → " (state "E"))) (list 'rn (cat "Q → " ran-end)) (list 'up (cat "Q → paLT " (f "N" "pos") " " (f "E" "pos"))) '(yr "Q → rbe_name y")
					'(mt "Q → yi_memory T") (list 'sw (cat "Q → ya_same_but E T " body-window)) (list 'bz (cat "Q → " (f "T" "body") " = mz")))))))
		(define piece (cat "lc_piece N E A C U J Z c H B e o " G " i j #32"))
		(define Q2 (cat "(Q ∧ " piece ")"))
		(define node "(rbe_node (linux_amd64_exit (natv y)) r x i)")
		(define (pc . ps) (of (apply path ps) 'pi))
		(define F
			(add-decls F
				(list
					(lemma 'lc_not_under 'local '((I J class)) "(pNat I ∧ pNat J) ∧ paLT I J → ¬ paLT J I" '(by lia :cert ((0 1))))
					(apply lemma
						(append
							(list 'lc_exit_done 'local
								(append (list '(O W Y F A In Stop C Z U J H End Source B M N E T class) (append '(bound) (append used '(set))) (list 'Q (cons 'wff used)) (append '(bound o j) (append zs '(z17 z18 z19 z20 set)))) done-hyps)
								"Q → lc_next O W Y F Z In A H B C U J T")
							(append (parts-of-state)
								(list
									(list 'w1 (cat "Q → " (laid-text "M")) '(lc_laid_where m b s)) (list 'w2 (cat "Q → " (laid-text "N")) '(lc_laid_where mn b sn)) (list 'w3 (cat "Q → " (laid-text "E")) '(lc_laid_where me b se)) '(nb "Q → pNat A" (yz_nat b)) '(ar "Q → ya_area M A blc_size_arena" (lw_arena s b))
									'(n1 "Q → pNat A ∧ pNat J" (by taut w1)) (list 'n2 (cat "Q → (pNat " (f "M" "change") " ∧ pNat " (f "N" "change") ") ∧ pNat " (f "E" "change")) '(by taut w1 w2 w3)) '(nh "Q → pNat H" (by taut w1)) '(ng "Q → pNat U ∧ pNat c" (by taut w1 nc))
									(list 'hf "Q → ((sx_isNat (sx_arg1 (rl_head_of r)) ∧ sx_isNat (sx_arg2 (rl_head_of r))) ∧ abl_num (sx_arg1 (rl_head_of r))) ∧ ((sx_isPlaces (sx_arg1 r) ∧ sx_isPlaces (sx_arg1 (rl_freed r))) ∧ ¬ sx_head (sx_arg2 r) = sym_Nil)" (list 'lc_head_facts 'm 'ar open-rl open-rr))
									'(ph "Q → sx_isPlaces (sx_arg1 r)" (Lsyl (Lsyl anl (Lsyl anl anr)) hf))
									# the op
									(list 'oe (cat "Q → lc_exits r y = " G) (list 'lc_code_exit 'ph nat-y)) (list 'gi (cat "Q → sx_isList abs_ins " G) (list 'mpbid '(Lsyl sx_indCong oe) (list 'lc_ins_exits 'ph nat-y)))
									'(lx "lc_types g x → sx_isList sxt_Bind x" (!! lc_types_list z1 z2 z3)) '(xl "Q → sx_isList sxt_Bind x" (Lsyl lx (Lsyl (Lsyl anr anl) ot)))
									(list 'op (cat "Q → lc_open W M A H B C U Z e v d (single_class " node ")") '(mpbid (Lsyl lc_node_as (Lsyl (Lsyl anr (Lsyl anl anl)) ab)) (Lsyl (Lsyl anr anr) ot)))
									'(c4 "q = pAdd p #64 → (pNat q ↔ pNat (pAdd p #64))" (by congr)) '(c5 "q = pAdd p #64 → (paLT q p ↔ paLT (pAdd p #64) p)" (by congr)) '(c6 "pNat p → pNat (pAdd p #64) ∧ ¬ paLT (pAdd p #64) p" lc_behind) (list 'uq "Q → q = pAdd p #64" (of 'anl record-of))
									'(pl "Q → (pNat p ∧ pNat q) ∧ ¬ paLT q p" (by taut pn uq c4 c5 c6))
									# what the calls wrote
									(list 'ru (cat ran-end " → (rl_regs E A r ∧ sx_isList sxt_Ins " G ") ∧ ∃ o ∃ j " piece) '(!! lc_ran_is o j))
									(list 'pi (cat Q2 " → ((lc_gone N E A C U J Z c H B e o ∧ (e ⊆ o ∧ ∀ z1 ∀ z2 ∀ z3 (pair z1 (pair z2 z3) ∈ o → pair z1 (pair z2 z3) ∈ e ∨ paLT z2 (natv Z)))) ∧ (yv_alike N E (pAdd A #8) (pAdd A #128) ∧ (yp_field N A blf_pos = pAdd H i ∧ yp_field E A blf_pos = pAdd H j))) ∧ (((pNat i ∧ pNat j) ∧ (¬ paLT j i ∧ ¬ paLT (pAdd i #32) j)) ∧ lc_puts E o A H B C Z i " G " j)") '(Lsyl (!! lc_piece_is z1 z2 z3) anr))
									(list 'gg (cat Q2 " → " (gone-of "M" "E" "e" "o")) (list '!! 'lc_gone_then 'z1 'z2 'z3 'z4 'z5 'z6 'z7 '(yz_lift n1) '(yz_lift n2) '(yz_lift go) (pc 'anl 'anl 'anl)))
									'(i8 "pNat A → yv_inside (pAdd A #8) #8 (pAdd A #8) (pAdd A #128)" lc_ahead_8) (list 'ne (cat Q2 " → yp_field E A blf_next = pAdd In q") (list 'mEqTrd (list 'yv_alike_at (pc 'anl 'anr 'anl) '(Lsyl i8 (yz_lift nb))) '(yz_lift nn)))
									(list 'px (cat Q2 " → yp_field E A blf_pos = pAdd H j") (pc 'anr 'anr 'anr 'anl))
									# the output has got longer
									(list 'cu (cat (f "N" "pos") " = pAdd H i ∧ " (f "E" "pos") " = pAdd H j → (paLT " (f "N" "pos") " " (f "E" "pos") " ↔ paLT (pAdd H i) (pAdd H j))") '(by congr anl anr)) '(l1 "((pNat H ∧ pNat i) ∧ pNat j) ∧ paLT (pAdd H i) (pAdd H j) → paLT i j" lc_pos_up)
									(list 'iy (cat Q2 " → (pNat i ∧ pNat j) ∧ paLT i j") '(by taut pi nh up cu l1))
									(list 'c7 (cat (f "N" "pos") " = " (f "M" "pos") " → (paLT " (f "N" "pos") " " (f "E" "pos") " ↔ paLT " (f "M" "pos") " " (f "E" "pos") ")") '(by congr)) (list 'np (cat "Q → pNat " (f "M" "pos") " ∧ pNat " (f "E" "pos")) '(by taut w1 w3))
									(list 'lu (cat "Q → ¬ paLT " (f "E" "pos") " " (f "M" "pos")) '(Lsyl lc_not_under (iand np (mpbid (Lsyl c7 po) up))))
									# the open statement
									(list 'cd0 (cat Q2 " → lc_code E o A H B C Z i " G " j") (list '!! 'lc_puts_code 'z1 'z2 'z3 'z4 'z5 'z6 'z7 'z8 'z9 'z10 (pc 'anr 'anr) (list 'iand '(yz_lift nh) (pc 'anr 'anl 'anl 'anr)) 'px '(yz_lift gi)))
									(list 'cd (cat Q2 " → lc_code E o A H B C Z i (lc_exits r y) j") '(mpbird (Lsyl lc_code_cg (iand (yz_lift oe) (La1i mEqId))) cd0))
									(list 'gu (cat (gone-of "M" "E" "e" "o") " → (lc_calm M E A C U Z c ∧ lc_past M E A J) ∧ (ll_state E A H B C (natv Z) o ∧ ll_less E (yp_field E A blf_pos) o M (yp_field M A blf_pos) e H B C (natv Z))") 'Lid)
									(list 'le (cat Q2 " → lc_less E o M e A H B C Z") '(lc_less_of (yz_lift (iand (iand nh (Lsyl anl np)) (Lsyl anr np))) (yz_lift lu) (Lsyl (Lsyl (Lsyl anr anr) gu) gg)))
									'(cv "lc_calm M E A C U Z c → ((yv_alike M E (pAdd A blf_blocks) (pAdd A blf_change) ∧ yv_alike M E (pAdd A blf_out) (pAdd A blf_pos)) ∧ (yv_alike M E (pAdd A blf_out_end) (pAdd A blf_order) ∧ yv_alike M E (pAdd A blf_entry_count) (pAdd A blf_next_entry))) ∧ (lc_seen M E C Z ∧ yv_alike M E U (lc_record_at U c))" Lid)
									(list 'qu (cat Q2 " → lc_quads E M U c") '(!! lc_quads_same z1 (yz_lift ng) (Lsyl (Lsyl (Lsyl (Lsyl anr anr) cv) (Lsyl (Lsyl anl anl) gu)) gg)))
									(list 'wa "Q → lc_waiting v c" (path 'anl 'anl 'anl 'anr 'anr 'anr 'lc_state_is 'st))
									(list 'on (cat Q2 " → lc_open W E A H B C U Z o v d empty_class") (list '!! 'lc_open_exit 'y 'j 'z1 'z2 '(yz_lift op) 'le '(iand (yz_lift wa) qu) 'cd (list 'yz_lift (list 'iand (list 'iand open-rr 'xl) 'yr)) '(Lsyl anr iy)))
									# the body is over
									(list 'cl (cat Q2 " → lc_state O W Y F Z In A H B C U J T v c o d q j mz ∧ (yp_field T A blf_held = mz ∧ lc_open W T A H B C U Z o v d empty_class)")
										(append '(!! lc_close) (append '(z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20)
											(list '(yz_lift m) '(yz_lift b) '(yz_lift s) '(yz_lift me) '(yz_lift se) '(yz_lift mt) '(yz_lift sw) '(yz_lift bz) '(yz_lift mk) '(yz_lift bl) '(yz_lift st) '(yz_lift hm) 'gg (pc 'anl 'anr 'anl 'anl) '(!! lc_piece_at z2 z3 z4 anr) 'ne 'px '(yz_lift pl) 'iy 'on))))
									(list 'z (cat Q2 " → lc_next O W Y F Z In A H B C U J T") (list '!! 'lc_next_between 'v 'c 'o 'd 'q 'j '(Lsyl anl cl) (list 'iand '(Lsyl (Lsyl anl anr) cl) (list 'iand '(yz_lift (Lsyl (Lsyl anl anr) ab)) '(Lsyl (Lsyl anr anr) cl)))))
									(list 'zz (cat "Q → ∃ o ∃ j " piece " → lc_next O W Y F Z In A H B C U J T") '(!! opsElim o (!! opsElim j (exp z)))) '(by taut ru rn zz)))))

					# --From the memory at the row
					(let* ((end-text (cat "(rbe_name y ∧ " (rename '(("m8" "o") ("m9" "j")) (rename ran-row (behind-text G "r"))) ")")) (ctx (cat "(Q ∧ " end-text ")")))
						(apply lemma
							(append
								(list 'lc_exit_row 'local
									(append (list (append run-classes '(M N V0 V1 V2 V3 V4 V5 V6 V7 V8 class)) (append '(bound) (append used '(set))) (list 'Q (cons 'wff used)) (append '(bound o j n m9) (append zs '(z17 z18 z19 z20 z21 z22 z23 z24 set))))
										(append program (append (state-hyps "M") (cons bl (cons inn (append here-hyps
											(list (list 'kn (cat "Q → yi_memory N ∧ (" (state "N") " ∧ (yv_at_sink_exit N A" run-text " ∧ yb_bits u40 A))")) '(ns "is_set N") '(wy "Q → lc_way M N A") '(it "Q → lc_item N A V0 V1 V2 V3 V4 V5 V6 V7 V8") '(e4 "Q → V4 = natv y")
												(list 'nn (cat "Q → " (f "N" "next") " = pAdd In q")) '(lo "Q → paLT (yw_sub u40 (yp_field N A blf_pos) (yp_field N A blf_out)) (yp_field N A blf_longest)")
												(list 'to (cat "Q ∧ (" (known-of "j") " ∧ (lc_next O W Y F Z In A H B C U J j ∧ " (next "j") " ∈ All)) → " (next "j") " ∈ " goal)))))))))
									(cat "Q → " (at "sink_exit" "(yp_1 A)" "N") " ∈ " goal))
								(append (parts-of-state)
									(list
										'(mn "Q → yi_memory N" (Lsyl anl kn)) (list 'sn (cat "Q → " (state "N")) '(Lsyl (Lsyl anl anr) kn)) '(nb "Q → pNat A" (yz_nat b)) '(ar "Q → ya_area M A blc_size_arena" (lw_arena s b))
										'(mk "Q → yj_branches M U (lc_record_at U c) J (yp_field M A blf_change) H End" (lc_marks (yz_set_from1 (yz_set_cons ym_pair_set (ax_mp pZeroNat yn_number))) su sh (La1i l) inn om))
										'(wu "lc_way M N A → yi_memory N ∧ ya_same_but M N (ym_window (pAdd A #8) #152)" Lid) '(sw "Q → ya_same_but M N (union_class (ym_window (pAdd A #8) #152) empty_class)" (ya_same_wider (yz_always yp_left) (Lsyl (Lsyl anr wu) wy)))
										(quiet 'g1 "M" "N" 'm 'b 's 'mn 'sw 'om 'nc 'tl open-rl)
										(list 'gu (cat (gone-of "M" "N" "e" "e") " → (lc_calm M N A C U Z c ∧ lc_past M N A J) ∧ (ll_state N A H B C (natv Z) e ∧ ll_less N (yp_field N A blf_pos) e M (yp_field M A blf_pos) e H B C (natv Z))") 'Lid)
										'(ca "Q → lc_calm M N A C U Z c" (Lsyl (Lsyl (Lsyl anl anl) gu) (Lsyl anl g1))) '(o2 "Q → yp_field N A blf_open = lc_record_at U c" (mEqTrd (lc_kept_open nb ca) om)) '(l2 "Q → yp_field N A blf_longest = blc_most" (mEqTrd (lc_kept_longest nb ca) lg))
										'(px "Q → yp_field N A blf_pos = yp_field M A blf_pos" (Lsyl (Lsyl anr anr) g1)) '(p2 "Q → yp_field N A blf_pos = pAdd H i" (mEqTrd px pm)) '(rl "Q → rl_regs N A r" (Lsyl (Lsyl anl (Lsyl anl anr)) g1))
										(quiet 'g2 "N" "N" 'mn 'b 'sn 'mn 'rl_same_self 'o2 'nc '(Lsyl (Lsyl (Lsyl anl anr) gu) (Lsyl anl g1)) 'rl)
										(list 'w1 (cat "Q → " (laid-text "M")) '(lc_laid_where m b s)) (list 'w2 (cat "Q → " (laid-text "N")) '(lc_laid_where mn b sn)) (list 'dn (cat "Q → pNat " (f "N" "change")) '(by taut w2)) '(hi "Q → pNat H ∧ pNat i" (by taut w1 ni))
										(list 'rn (cat "Q → " (rename ran-row (ran "N" "sx_Nil" "mz" "r"))) '(!! lc_ran_start z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 hi p2 (Lsyl anl g2) rl))
										'(l1 "Q → ¬ paLT i #168" (Lsyl lc_code_low (iand hi (iand pm (lc_code_start m b s))))) '(l3 "Q → paLT i #2143289344" (lc_short_out mn b sn p2 hi l2 lo))
										(list 'dd (cat ctx " → lc_next O W Y F Z In A H B C U J j")
											(append (ilist '!! 'lc_exit_done (append used (append '(n m9) (append zs '(z17 z18 z19 z20)))))
												(map (λ (h)
														(case (car h)
															((go) '(yz_lift (Lsyl anl g1))) ((po) '(yz_lift px)) ((yr) (path 'anl 'anr))
															((me) (path 'anl 'anl 'anl 'anr 'anr)) ((se) (path 'anr 'anl 'anl 'anr 'anr)) ((rn) (path 'anl 'anr 'anl 'anr 'anr)) ((up) (path 'anr 'anr 'anl 'anr 'anr))
															((mt) (path 'anl 'anl 'anr 'anr 'anr)) ((sw) (path 'anl 'anl 'anr 'anr 'anr 'anr)) ((bz) (path 'anr 'anl 'anr 'anr 'anr 'anr)) (else (lift (car h)))))
													done-hyps)))
										(list 'tt (cat ctx " → " (next "j") " ∈ " goal) (list 'Lsyl 'to (list 'iand 'anl (list 'iand (path 'anl 'anr 'anr 'anr) (list 'iand 'dd (path 'anr 'anr 'anr 'anr 'anr))))))
										(list '!! 'lc_exit_walk 'o 'j 'has 'keeps 'links 'alone 'refuses 'sh 'l 'b 'dn 'o2 'nc '(iand (iand ni l1) l3) 'it 'e4 nat-y 'ns 'mn 'sn 'rn 'kn 'tt)))))))))

		# --From `next`
		(define (rec n) (cat "yw_get M (pAdd (yw_get M (pAdd A #8)) #" n ")"))
		(define words-of '(Lsyl (Lsyl anr anl) ab))
		(define number '(hd "Q → yw_get M (yw_get M (pAdd A #8)) = #22"))
		(define (up3 s) (lift (lift (lift s))))
		(define Q1 (cat "((Q ∧ " state-text ") ∧ " open-text ")"))
		(define F
			(add-decls F
				(list
					(apply lemma
						(append
							(list 'lc_exit_at 'local
								(append (list (append run-classes '(M class)) (append '(bound) (append used '(set))) (list 'Q (cons 'wff used)) (append '(bound n q2 o j) (append zs '(set))))
									(append program (append (list rows bl inn number) (append here-hyps (list (list 'to (cat "Q ∧ (" (known-of "q2") " ∧ (lc_next O W Y F Z In A H B C U J q2 ∧ " (next "q2") " ∈ All)) → " (next "q2") " ∈ " goal)))))))
								(cat "Q → " (next "M") " ∈ " goal))
							(append next-facts (append (parts-of-state)
								(list (list 'n1 "¬ u1 = mz" (bkM-ne 1 0)) '(c1 "yp_field M A blf_body = u1 → (yp_field M A blf_body = mz ↔ u1 = mz)" Teqeq1) '(b1 "Q → ¬ yp_field M A blf_body = mz" (by taut bo n1 c1)) '(open "Q → ¬ yw_get M (pAdd A blf_body) = mz" b1)
									(list 'more "Q → ¬ yw_get M (pAdd A #8) = yw_get M A" (list 'lc_not_end_at 'm 'b 's 'nx 'pn (of 'anr record-of)))
									(list 'r32 (cat "Q → " (rec "32") " = natv y") (list 'lc_rec_32 'nx (of 'anl words-of))) (list 'r16 (cat "Q → " (rec "16") " = mz") (list 'lc_rec_16 'nx (of 'anr words-of)))
									(list 'pl (cat "Q → pAdd (pAdd (yw_get M (pAdd A #8)) #64) (pMul (" (rec "16") ") #8) = pAdd In q") (list 'lc_behind_op '(iand (lc_in_nat m b s) pn) 'nx 'r16 (of 'anl record-of)))
									(list '!! 'lw_start_sink_exit 'n 'has 'keeps 'links 'alone 'refuses 'su 'sh 'l 'rows 'inn 'more 'hd 'open 'hm
										(append (ilist '!! 'lc_exit_row (append used (append '(o q2 j n2) (append zs '(z17 z18 z19 z20 z21 z22 z23 z24)))))
											'(has keeps (yz_lift links) (yz_lift alone) refuses su sh l (yz_lift m) (yz_lift b) (yz_lift s) (yz_lift bl) (yz_lift inn) (yz_lift st) (yz_lift hm) (yz_lift ot) (yz_lift ab)
												(Lsyl anl (Lsyl anr anr)) set_is_set (Lsyl (Lsyl anl anl) (Lsyl anl anr)) (Lsyl anr (Lsyl anl anr)) (yz_lift r32) (mEqTrd (Lsyl (Lsyl anr anl) (Lsyl anl anr)) (yz_lift pl)) (Lsyl (Lsyl anr anr) anr)
												(Lsyl to (iand (Lsyl anl anl) anr))))))))))
					(apply lemma
						(append
							(list 'lc_exit 'pub
								(append (list '(Q wff) (append run-classes '(M class)) '(bound z1 z3 q set))
									(append program (append (list rows) (append reading-hyps (list bl inn '(hm "Q → yp_field M A blf_held = mz") number '(iv "Q → lc_next O W Y F Z In A H B C U J M") '(bo "Q → yp_field M A blf_body = u1") to)))))
								(cat "Q → " (next "M") " ∈ " goal))
							(append next-facts
								(list
									(list 'rd "Q → yj_read Source M A In Stop" (list 'lw_reads (set-of-block 'next) '(yz_set_from1 (yz_set_cons ym_pair_set (ax_mp pZeroNat yn_number))) 'su 'sh 'l 'lw_not_left_next 'inn))
									(list 'nx (cat Q1 " → yw_get M (pAdd A #8) = pAdd In p") (path 'anr 'anl 'anl 'lc_state_is 'anr 'anl)) (list 'pn (cat Q1 " → pNat p") (path 'anl 'anl 'anl 'lc_state_is 'anr 'anl))
									(list 'ho (cat Q1 " → yw_get M (pAdd In p) = #22") '(mEqTrd (opsSym (yx_get_at nx)) (yz_lift (yz_lift hd))))
									(list 'gq (cat Q1 " ∧ (" (rename '(("q" "q3")) here) ") → " (next "M") " ∈ " goal)
										(append (ilist '!! 'lc_exit_at (append '(v c e d p i k g r x y q3) (append '(n0 q o0 j0) zs)))
											(list 'has 'keeps (up3 'links) (up3 'alone) 'refuses 'su 'sh 'l 'rows (up3 'bl) (up3 'inn) (up3 'hd) '(Lsyl (Lsyl anr anl) anl) (up3 'hm) '(Lsyl anr anl) 'anr '(Lsyl to (iand (Lsyl (Lsyl anl (Lsyl anl anl)) anl) anr)))))
									(list 'rr (cat Q1 " → " (next "M") " ∈ " goal)
										(append (ilist '!! 'lc_read_exit 'q3 'c3 'y '(nj nn na nb nc nd nv))
											(append zs '(z17 z18 z19 z20 src ob i0 (yz_lift (yz_lift rd)) (iand (yz_lift (yz_lift (lc_in_nat m b s))) pn) (Lsyl (Lsyl anl anl) anr) ho gq))))
									'(!! lc_open_case v c e d p i k g s1 r x hm iv bo rr))))))))
		))
