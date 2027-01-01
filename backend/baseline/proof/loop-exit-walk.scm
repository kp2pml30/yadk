# The walk of the row of `exit`, from its block to `next`: D is the memory at the row, M that behind the call of `move`, m8 that at `ended` and m9 that at `next`
#
#   lc_ran_room                layer 1's room behind the output, as a step that writes there wants it
#   lc_ran_up                  the output has not got shorter in the row
#   lc_sysexit_wrote           what the store of the system call has done
#   lc_sysexit                 from behind the call of `move` to `next`
#   lc_exit_call, lc_exit_walk the call, and the whole row
(define-library (backend baseline proof loop-exit-walk)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-add)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof regs-calls) not-below field-area)
		(only (backend baseline proof regs-emits) literal value-of)
		(only (backend baseline proof loop-inside) keeps-All)
		(only (backend baseline proof loop-gone) laid-text run-text)
		(only (backend baseline proof loop-ran) ran piece start-hyps short-hyps)
		(only (backend baseline proof loop-does) lift-by bounds)
		(only (backend baseline proof loop-const-walk) returns)
		(only (backend baseline proof loop-sum) item known known-at known-by goal at hidden room-theorem frame-theorem)
		(only (backend baseline proof loop-exits) octets word syscall)
		(prefix (only (backend baseline proof loop-add) F) backend/baseline/proof/loop-add:)
		(prefix (only (backend baseline proof loop-exits) F) backend/baseline/proof/loop-exits:))
	(export F behind-text exit-code classes)
	(begin
		(define F (unit "backend/baseline/proof/loop-exit-walk"))
		(import-unit F backend/baseline/proof/loop-add:F)
		(import-unit F backend/baseline/proof/loop-exits:F)
		(define cat string-append)
		(define dec number->string)
		(define (sym . s) (string->symbol (apply cat s)))
		(define (f m x) (cat "(yp_field " m " A blf_" x ")"))
		(define (of s p) (list 'Lsyl s p))
		(define (path . ps) (let loop ((ps ps)) (if (null? (cdr ps)) (car ps) (of (car ps) (loop (cdr ps))))))
		(define (state m) (cat "yv_state " m " A" run-text))
		(define one "(yp_1 A)")
		(define (next m) (at "next" one m))
		(define (here26 m) (at "sink_exit_26" one m))
		(define seven (literal 7))
		(define puts (cat "(ab_puts " syscall " sx_noLabel sx_Nil)"))
		(define (moved r y) (cat "(list_append sx_Nil (bl_mov (sx_arg1 " r ") " seven " " y " sx_Nil))"))
		(define (exit-code r y) (cat "(list_append " (moved r y) " " syscall ")"))
		(define body-window "(union_class (ym_window (pAdd A #12584) #8) empty_class)")
		(define start-row (append start-hyps (filter (λ (h) (eq? (car h) 'li)) short-hyps)))
		(define program (list '(has "blb_has P") keeps-All '(links "Q → yw_links P L") '(alone "Q → yw_alone L") '(refuses "lc_refuses Exit") '(sh "is_set Tr") (list 'la (cat "lc_layer All L A" run-text)) '(b "Q → yb_bits u40 A")))
		(define classes '(P L Exit All Ends Tr A In Stop C Z U J H End Source D K B X0 I))
		# at `next`, with the code G
		(define (behind-text g r)
			(cat "((" (known "m8") " ∧ (" (ran "m8" g "#32" r) " ∧ paLT " (f "D" "pos") " " (f "m8" "pos") ")) ∧ (" (known "m9") " ∧ ((ya_same_but m8 m9 " body-window " ∧ " (f "m9" "body") " = mz) ∧ " (next "m9") " ∈ All)))"))
		(define (end g r) (list 'to (cat "Q ∧ " (behind-text g r) " → " (next "m9") " ∈ " goal)))
		(define (at-m r) (list '(su "is_set M") '(m "Q → yi_memory M") (list 's (cat "Q → " (state "M"))) (list 'rn (cat "Q → " r))))
		(define sixteen (list 'tn "pNat #16 ∧ ¬ paLT #4096 #16" (list 'iani (bkM-nat 16) (not-below 4096 16))))

		(define F
			(add-decls F
				(list
					(frame-theorem "move8" 15944 8) (returns "sink_exit_26" "move_frame")
					(hidden (room-theorem 'lc_room_sysexit 'sink_exit_26 "pos" 8 'End))
					(lemma 'lc_up_7 'local '((H I E class)) "((pNat H ∧ pNat I) ∧ pNat E) ∧ ¬ paLT E I → paLT (pAdd H I) (pAdd (pAdd H E) #7)" '(by lia :cert ((0 1))))
					(lemma 'lc_ran_up 'local (list '(Q wff) '(D M A C U J Z K H B X0 G I T R class) '(bound p l k c d set) '(nh "Q → pNat H") (list 'rn (cat "Q → " (ran "M" "G" "T" "R")))) (cat "Q → paLT " (f "D" "pos") " (pAdd " (f "M" "pos") " #7)")
						(list 'un (cat (piece "D" "M" "X0" "c" "G" "I" "d" "T") " → ((lc_gone D M A C U J Z K H B X0 c ∧ (X0 ⊆ c ∧ ∀ p ∀ l ∀ k (pair p (pair l k) ∈ c → pair p (pair l k) ∈ X0 ∨ paLT l (natv Z)))) ∧ (yv_alike D M (pAdd A u8) (pAdd A u80) ∧ (" (f "D" "pos") " = pAdd H I ∧ " (f "M" "pos") " = pAdd H d))) ∧ (((pNat I ∧ pNat d) ∧ (¬ paLT d I ∧ ¬ paLT (pAdd I T) d)) ∧ lc_puts M c A H B C Z I G d)")
							'(!! lc_piece_is p l k))
						(list 'cg (cat (f "D" "pos") " = pAdd H I ∧ " (f "M" "pos") " = pAdd H d → (paLT " (f "D" "pos") " (pAdd " (f "M" "pos") " #7) ↔ paLT (pAdd H I) (pAdd (pAdd H d) #7))") '(by congr anl anr))
						'(u "((pNat H ∧ pNat I) ∧ pNat d) ∧ ¬ paLT d I → paLT (pAdd H I) (pAdd (pAdd H d) #7)" lc_up_7)
						(list 'z (cat "Q ∧ " (piece "D" "M" "X0" "c" "G" "I" "d" "T") " → paLT " (f "D" "pos") " (pAdd " (f "M" "pos") " #7)") '(by taut nh un cg u)) '(!! lc_ran_open c d rn z))
					(lemma 'lc_ran_room 'local
						(append (list '(Q wff) '(D M A In Stop C Z U J H End Source K B X0 G I T R V class) '(bound p l k c d set) '(m "Q → yi_memory M") '(b "Q → yb_bits u40 A") (list 's (cat "Q → " (state "M"))))
							(append start-hyps (append short-hyps (list '(nz "pNat V") (list 'z0 (cat "Q → ¬ paLT End (pAdd " (f "M" "pos") " V)")) (list 'rn (cat "Q → " (ran "M" "G" "T" "R")))))))
						"Q → rl_room M A V"
						'(!! lc_ran_open c d rn (lc_room_at (Lsyl (Lsyl anl anl) (!! lc_ran_fit p l k (yz_lift m) (yz_lift b) (yz_lift s) (yz_lift dn) (yz_lift do) (yz_lift k0) (yz_lift li) tn anr)) nz (yz_lift z0))))
					(lemma 'lc_sysexit_wrote 'local
						(append (list '(Q wff) '(D M N A In Stop C Z U J H End Source K B X0 I G R class) (append '(bound) (append bounds '(c9 d9 set))) '(m "Q → yi_memory M") '(b "Q → yb_bits u40 A") (list 's (cat "Q → " (state "M"))))
							(append start-row
								(list (list 'rn (cat "Q → " (ran "M" "G" "#16" "R"))) (list 'z0 (cat "Q → ¬ paLT End (pAdd " (f "M" "pos") " #8)")) '(mn "Q → yi_memory N") (list 'sn (cat "Q → " (state "N")))
									(list 'sw (cat "Q → ya_same_but M N (rl_adds_writes A " (f "M" "pos") " u8 empty_class)")) (list 'w (cat "Q → ya_word N " (f "M" "pos") " u8 " word)) (list 'p9 (cat "Q → ya_word N (pAdd A blf_pos) u8 (pAdd " (f "M" "pos") " #7)")))))
						(cat "Q → " (ran "N" (cat "(list_append G " syscall ")") "#32" "R") " ∧ paLT " (f "D" "pos") " " (f "N" "pos"))
						sixteen '(ar "Q → ya_area M A blc_size_arena" (lw_arena s b)) (list 'lw (cat "Q → " (laid-text "N")) '(lc_laid_where mn b sn)) (list 'ca (cat "Q → pNat " (f "N" "change")) '(by taut lw)) '(nh "Q → pNat H" (by taut lw))
						(list 'rm "Q → rl_room M A #8" (list '!! 'lc_ran_room 'p 'l 'k 'c9 'd9 'm 'b 's 'dn 'do 'k0 'li 'tn (bkM-nat 8) 'z0 'rn))
						(list 'rr (cat "rl_room M A #8 → ya_area M A blc_size_arena ∧ (ya_area M " (f "M" "pos") " #8 ∧ ya_apart " (f "M" "pos") " #8 A blc_size_arena)") 'Lid)
						'(rg "Q → rl_regs M A R" (Lsyl (Lsyl (Lsyl anl anl) (!! lc_ran_is c9 d9)) rn))
						(list 'ad (cat "Q → rl_adds M N A empty_class empty_class u8 #7 " octets) (list 'rl_adds_store (bkM-nat 7) (not-below 8 7) 'ar '(iand mn sw) 'w 'p9 '(La1i lc_starts_exit)))
						(list 'au (cat "Q → rl_added M N A empty_class empty_class u8 " puts) '(Lsyl rl_adds_added (iand ad (La1i lc_octets_exit))))
						(list 'rz "Q → rl_regs N A R" '(rl_adds_regs (iand m ar) (Lsyl (Lsyl anr (Lsyl anr rr)) rm) yz_into_none rg ad))
						'(sl "ws_isSet sx_noLabel" (ax_mp sx_isLabels_noLabel sx_indSet)) (list 'sa (cat "Q ∧ ws_isSet l → ab_puts " syscall " l sx_Nil = " puts) '(Lsyl lc_same_exit (iand (La1i lc_type_exit) (iand anr (La1i sl)))))
						(list 'rN (cat "Q → " (ran "N" (cat "(list_append G " syscall ")") "#32" "R"))
							(ilist '!! 'lc_ran_added (append bounds (list 'c9 'd9 'm 'b 's 'dn 'do 'k0 'li 'tn 'mn 'ca (bkM-nat 8) 'au 'yz_into_none 'yz_into_none 'sa '(La1i lc_short_exit) '(La1i lc_type_exit) 'rz (bkM-add 16 16) 'rn))))
						(list 'du (cat "rl_adds M N A empty_class empty_class u8 #7 " octets " → " (f "N" "pos") " = pAdd " (f "M" "pos") " #7") 'anr) (list 'cu (cat (f "N" "pos") " = pAdd " (f "M" "pos") " #7 → (paLT " (f "D" "pos") " " (f "N" "pos") " ↔ paLT " (f "D" "pos") " (pAdd " (f "M" "pos") " #7))") '(by congr))
						(list 'u7 (cat "Q → paLT " (f "D" "pos") " (pAdd " (f "M" "pos") " #7)") '(!! lc_ran_up p l k c9 d9 nh rn))
						'(iand rN (mpbird (Lsyl cu (Lsyl du ad)) u7))))))

		# --From behind the call
		(define (both m n) (cat "(Q ∧ (yi_memory " n " ∧ (ya_same_but M " n " (rl_adds_writes A " (f "M" "pos") " u8 empty_class) ∧ (ya_word " n " " (f "M" "pos") " u8 " word " ∧ ya_word " n " (pAdd A blf_pos) u8 (pAdd " (f "M" "pos") " #7))))) ∧ (" (state n) " ∧ (yv_at_ended " n " A" run-text " ∧ yb_bits u40 A))"))
		(define E1 (cat "(" (both "M" "m8") ")"))
		(define E2 (cat "((" E1 " ∧ (yi_memory m9 ∧ (ya_same_but m8 m9 " body-window " ∧ ya_word m9 (pAdd A #12584) #8 mz))) ∧ (" (state "m9") " ∧ yb_bits u40 A))"))
		(define by1 '(Lsyl anl anl))
		(define by2 '(Lsyl (Lsyl anl anl) (Lsyl anl anl)))
		(define (one-of h) (lift-by by1 h))
		(define F
			(add-decls F
				(list
					(lemma 'lc_sysexit 'local
						(append (list '(Q wff) (append classes '(G R M class)) (append '(bound m8 m9) (append bounds '(c9 d9 set)))) (append program (append start-row (append (at-m (ran "M" "G" "#16" "R")) (list (list 'inn (cat "Q → " (here26 "M") " ∈ All")) (end (cat "(list_append G " syscall ")") "R"))))))
						(cat "Q → " (here26 "M") " ∈ " goal)
						(append (cons 'ky (known-at "exit" "26" one "M")) (list (known-by "exit" "26" 'su))) (list 'kn (cat "Q → yi_memory M ∧ (" (state "M") " ∧ (yv_at_sink_exit_26 M A" run-text " ∧ yb_bits u40 A))") '(Lsyl (ax_mp la ky) inn))
						(list 'z0 (cat "Q → ¬ paLT End (pAdd " (f "M" "pos") " #8)") '(lc_room_sysexit m b s (Lsyl (Lsyl anl (Lsyl anr anr)) kn)))
						(list 'wr (cat E1 " → " (ran "m8" (cat "(list_append G " syscall ")") "#32" "R") " ∧ paLT " (f "D" "pos") " " (f "m8" "pos"))
							(ilist '!! 'lc_sysexit_wrote (append bounds (append '(c9 d9) (append (map one-of (append (list '(m "Q → ") '(b "Q → ") '(s "Q → ")) (append start-row (list '(rn "Q → ") '(z0 "Q → ")))))
								(list (path 'anl 'anr 'anl) (path 'anl 'anr) (path 'anl 'anr 'anr 'anl) (path 'anl 'anr 'anr 'anr 'anl) (path 'anr 'anr 'anr 'anr 'anl)))))))
						# `body` is 0
						(list 'n8 (cat E2 " → pNat A") (list 'yz_nat (of 'b by2))) (list 'a8 (cat E2 " → ya_area m9 A blc_size_arena") (list 'lw_arena '(Lsyl anl anr) (of 'b by2)))
						(list 'pg "yi_memory m9 ∧ ya_area m9 (pAdd A #12584) #8 → ya_word m9 (pAdd A #12584) #8 mz → yw_get m9 (pAdd A #12584) = mz" 'yp_get) (list 'pa (cat E2 " → ya_area m9 (pAdd A #12584) #8") (field-area 12584 'a8 'n8))
						(list 'bz (cat E2 " → yw_get m9 (pAdd A #12584) = mz") '(by taut pg pa)) (list 'bf (cat E2 " → " (f "m9" "body") " = mz") 'bz)
						(list 't9 (cat E2 " ∧ " (next "m9") " ∈ All → " (next "m9") " ∈ " goal)
							(of 'to (list 'iand (of by2 'anl) (list 'iand (list 'iand (list 'iand (path 'anl 'anr 'anl 'anl 'anl 'anl) (path 'anl 'anr 'anl 'anl 'anl)) (path 'wr 'anl 'anl 'anl))
								(list 'iand (list 'iand (path 'anl 'anr 'anl 'anl) (path 'anl 'anr 'anl)) (list 'iand (list 'iand (path 'anl 'anr 'anr 'anl 'anl) (of 'bf 'anl)) 'anr))))))
						(list 'n9 (cat E2 " → " (next "m9") " ∈ " goal) '(Lsyl (ob_to_if ym_pair_set) (exp t9)))
						(list 'ed (cat E1 " → " (at "ended" one "m8") " ∈ " goal) (list '!! 'yu_ended 'm9 'has 'keeps (of 'links by1) '(La1i (iani set_is_set sh)) (list 'iand (path 'anl 'anr 'anl) 'anr) 'n9))
						'(!! yu_sink_exit_26 m8 has keeps links (La1i (iani su sh)) kn ed)))))

		# --The call of `move`
		(define walk-bounds (append '(m8 m9) (append bounds '(z1 z2 z3 z4 z5 z6 c d x8 n9 c9 d9))))
		(define operand "(yw_get D (pAdd (yw_get D (pAdd A #16)) #32))")
		(define called (cat "(rl_3 A (natv " seven ") (natv Y))"))
		(define walked (cat "(rl_3 A #7 " operand ")"))
		(define row (append program (append start-row (list (list 'it (cat "Q → " item)) '(e4 "Q → V4 = natv Y") '(yr "Q → rbe_name Y") '(sd "is_set D") '(md "Q → yi_memory D") (list 'ss (cat "Q → " (state "D"))) (list 'rd (cat "Q → " (ran "D" "sx_Nil" "mz" "R")))))))
		(define item-classes '(V0 V1 V2 V3 V4 V5 V6 V7 V8))
		(define frame-words "(union_class (ym_window (pAdd A blf_move_frame) #8) empty_class)")
		(define back "ya_word N (pAdd A blf_move_frame) u8 (yw_word L bln_sink_exit_26)")
		(define T1 (cat "(Q ∧ (" (known "n9") " ∧ ((" (ran "n9" (moved "R" "Y") "#16" "R") " ∧ (yw_get n9 (pAdd A #15952) = yw_get N (pAdd A #15952) ∧ yw_get n9 (pAdd A #15960) = yw_get N (pAdd A #15960))) ∧ " (here26 "n9") " ∈ All)))"))
		(define (up h) (lift-by 'anl h))
		(define the-end (end (exit-code "R" "Y") "R"))
		(define F
			(add-decls F
				(list
					(lemma 'lc_exit_call 'local
						(append (list '(Q wff) (append classes (append item-classes '(Y R N class))) (append '(bound) (append walk-bounds '(set))))
							(append row (list '(si "is_set N") '(mn "Q → yi_memory N") (list 'sn (cat "Q → " (state "N"))) (list 'sm (cat "Q → ya_same_but D N " frame-words)) (list 'rt (cat "Q → " back)) (list 'room (cat "Q → ¬ paLT End (pAdd " (f "N" "pos") " #10)")) the-end)))
						(cat "Q → " (at "move" walked "N") " ∈ " goal)
						'(nb "Q → pNat A" (yz_nat b)) '(ar "Q → ya_area N A blc_size_arena" (lw_arena sn b)) (list 'tn "pNat mz ∧ ¬ paLT #4096 mz" (list 'iani (bkM-nat 0) (not-below 4096 0)))
						(list 'rN (cat "Q → " (ran "N" "sx_Nil" "mz" "R")) '(!! lc_ran_frames p a t x k v g e f r j n i l u q y z o x1 x2 x5 x6 c d md b ss dn do k0 li tn rd mn sm (Lsyl lc_in_frames_move8 nb)))
						'(rg "Q → rl_regs N A R" (Lsyl (Lsyl (Lsyl anl anl) (!! lc_ran_is c9 d9)) rN)) '(ba "Q → yp_returns P L N A blf_move_frame bln_sink_exit_26" (lc_returns_sink_exit_26 has links alone mn nb ar rt))
						(list 'lo (cat "Q ∧ sx_head (bl_place (sx_arg1 R) Y) = sym_pLab → paLT (natv (sx_arg1 (bl_place (sx_arg1 R) Y))) (natv Z)") '(lc_lab_low (yz_lift mn) (yz_lift b) (yz_lift sn) (yz_lift rg) (yz_lift yr) anr))
						# the number of the register
						(list 'v7 (cat "natv " seven " = #7") (value-of 7)) (list 's7 (cat "sx_isNat " seven) (sxb-isnat 7)) (list 'l7 "paLT #7 #16" (bkM-lt 7 16)) (list 'c7 (cat "natv " seven " = #7 → (paLT (natv " seven ") #16 ↔ paLT #7 #16)") '(by congr))
						(list 'p7 (cat "paLT (natv " seven ") #16") '(by taut v7 l7 c7)) (list 'xr (cat "Q → abl_num " seven) '(La1i (iani s7 p7)))
						(append (cons 'ly (known-at "exit" "26" one "n9")) (list (known-by "exit" "26" 'set_is_set)))
						(list 'lk (cat "Q ∧ " (here26 "n9") " ∈ All → yi_memory n9 ∧ " (state "n9")) '(Lsyl (iand anl (Lsyl anl anr)) (Lsyl (ax_mp la ly) anr)))
						(list 't2 (cat T1 " → " (here26 "n9") " ∈ " goal)
							(ilist '!! 'lc_sysexit 'm8 'm9
								(append bounds (append '(c9 d9) (append (map (λ (h) (if (eq? (car h) 'tn) (car h) (up h))) (append program start-row))
									(list 'set_is_set (path 'anl 'anl 'anr) (path 'anr 'anl 'anr) (path 'anl 'anl 'anr 'anr) (path 'anr 'anr 'anr) '(Lsyl to (iand (Lsyl anl anl) anr))))))))
						(list 'ca (cat "Q → " (at "move" called "N") " ∈ " goal)
							(ilist '!! 'lc_calls_move (append bounds (append '(z1 z2 z3 z4 z5 z6 c d x8 n9 c9 d9 mn b sn dn do k0 li tn has keeps links alone si sh) (list 'room 'xr 'yr 'lo 'ba (bkM-add 0 16) 'lk 't2 'rN)))))
						(list 'y4 (cat "Q → " operand " = natv Y") '(mEqTrd (lc_later_32 nb it yv_alike_self) e4))
						(list 'es (cat "#7 = natv " seven " ∧ " operand " = natv Y → " (at "move" walked "N") " = " (at "move" called "N")) '(by congr anl anr))
						(list 'eq (cat "Q → " (at "move" called "N") " ∈ " goal " → " (at "move" walked "N") " ∈ " goal) '(Lsyl xElL (opsSym (Lsyl es (iand (La1i (Teqcom v7)) y4))))) '(by taut eq ca)))))

		# --The row
		(define F
			(add-decls F
				(list
					(let* ((Q7 (cat "(Q ∧ paLT " operand " #4096)")) (by '(Lsyl (Lsyl anl anl) anl)) (row2 (map (λ (h) (if (eq? (car h) 'yr) '(ny "Q → sx_isNat Y") h)) row)))
						(lemma 'lc_exit_walk 'local
							(append (list '(Q wff) (append classes (append item-classes '(Y R class))) '(bound m8 m9 set))
								(append row2 (list (list 'kn (cat "Q → yi_memory D ∧ (" (state "D") " ∧ (yv_at_sink_exit D A" run-text " ∧ yb_bits u40 A))")) (list 'to (cat "Q ∧ (rbe_name Y ∧ " (behind-text (exit-code "R" "Y") "R") ") → " (next "m9") " ∈ " goal)))))
							(cat "Q → " (at "sink_exit" one "D") " ∈ " goal)
							'(nb "Q → pNat A" (yz_nat b)) (list 'y4 (cat "Q → " operand " = natv Y") '(mEqTrd (lc_later_32 nb it yv_alike_self) e4))
							(list 'nm (cat Q7 " → rbe_name Y") '(Lsyl lc_name_up (iand (iand (yz_lift y4) (yz_lift ny)) anr)))
							(list '!! 'yu_sink_exit 'm7 'has 'keeps 'links '(La1i (iani sd sh)) 'kn
								(ilist '!! 'lc_exit_call
									(append walk-bounds
										(append (map (λ (h) (if (eq? (car h) 'ny) '(Lsyl nm (Lsyl anl anl)) (lift-by by h))) row2)
											(list 'set_is_set (path 'anl 'anr 'anl) (path 'anl 'anr) (path 'anl 'anr 'anr 'anl) (path 'anr 'anr 'anr 'anl)
												(list 'lc_room_move (path 'anl 'anr 'anl) (path 'anl 'anr 'anr 'anr 'anr) (path 'anl 'anr 'anr 'anr 'anr 'anr) (path 'anr 'anr 'anr 'anr 'anr 'anr) (path 'anl 'anr) (path 'anl 'anr 'anr) (path 'anl 'anr 'anr 'anr))
												(of 'to (list 'iand (of by 'anl) (list 'iand '(Lsyl nm (Lsyl (Lsyl anl anl) anl)) 'anr)))))))
								'(lw_refused has keeps (Lsyl links (Lsyl anl anl)) refuses (La1i (iani sd sh)) (iand (Lsyl md (Lsyl anl anl)) anr))))))))
		))
