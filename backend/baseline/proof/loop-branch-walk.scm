# The walk of the row of a branch that isn't fused, from its block to `first-arm`: D is the memory at the row, M that behind the call of `fetch`, and m8 that at `first-arm`
#
#   lc_own_wrote               what a store of 7 octets of its own does to `lc_ran`
#   lc_test_walk               from behind the call of `fetch` to `first-arm`
#   lc_fetch_call, lc_branch_walk the call, and the whole walk
(define-library (backend baseline proof loop-branch-walk)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-add)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof regs-calls) not-below)
		(only (backend baseline proof loop-inside) keeps-All)
		(only (backend baseline proof loop-gone) laid-text run-text)
		(only (backend baseline proof loop-ran) ran start-hyps short-hyps)
		(only (backend baseline proof loop-does) lift-by bounds)
		(only (backend baseline proof loop-const-walk) returns-as)
		(only (backend baseline proof loop-sum) item known goal at hidden known-by room-theorem frame-theorem)
		(only (backend baseline proof loop-test) test-of test-word loaded)
		(prefix (only (backend baseline proof loop-exit-walk) F) backend/baseline/proof/loop-exit-walk:)
		(prefix (only (backend baseline proof loop-test) F) backend/baseline/proof/loop-test:))
	(export F test-code classes to-arm)
	(begin
		(define F (unit "backend/baseline/proof/loop-branch-walk"))
		(import-unit F backend/baseline/proof/loop-exit-walk:F)
		(import-unit F backend/baseline/proof/loop-test:F)
		(define cat string-append)
		(define (f m x) (cat "(yp_field " m " A blf_" x ")"))
		(define (of s p) (list 'Lsyl s p))
		(define (path . ps) (let loop ((ps ps)) (if (null? (cdr ps)) (car ps) (of (car ps) (loop (cdr ps))))))
		(define (state m) (cat "yv_state " m " A" run-text))
		(define (reg r y) (cat "(bl_reg (sx_arg1 " r ") " y " sx_Z)"))
		(define (tested g t) (cat "(list_append " g " " (test-of t) ")"))
		(define (fetched r y) (cat "(list_append sx_Nil " (loaded r y) ")"))
		(define (test-code r y) (tested (fetched r y) (reg r y)))
		(define (here49 t m) (at "sink_branch_49" (cat "(rl_2 A (natv " t "))") m))
		(define (arm m) (at "first_arm" "(rl_3 A #132 mz)" m))
		(define start-row (append start-hyps (filter (λ (h) (eq? (car h) 'li)) short-hyps)))
		(define program (list '(has "blb_has P") keeps-All '(links "Q → yw_links P L") '(alone "Q → yw_alone L") '(refuses "lc_refuses Exit") '(sh "is_set Tr") (list 'la (cat "lc_layer All L A" run-text)) '(b "Q → yb_bits u40 A")))
		(define classes '(P L Exit All Ends Tr A In Stop C Z U J H End Source D K B X0 I))
		# at `first-arm`, with the code G
		(define (to-arm g r) (cat "(" (known "m8") " ∧ (" (ran "m8" g "#32" r) " ∧ (yv_at_first_arm m8 A" run-text " A #132 mz ∧ " (arm "m8") " ∈ All)))"))
		(define (end g r) (list 'to (cat "Q ∧ " (to-arm g r) " → " (arm "m8") " ∈ " goal)))
		(define (at-m r) (list '(su "is_set M") '(m "Q → yi_memory M") (list 's (cat "Q → " (state "M"))) (list 'rn (cat "Q → " r))))
		(define sixteen (list 'tn "pNat #16 ∧ ¬ paLT #4096 #16" (list 'iani (bkM-nat 16) (not-below 4096 16))))
		# all that layer 1 has at `sink_branch_49`
		(define (facts49 m) (cat "yi_memory " m " ∧ (" (state m) " ∧ (yv_at_sink_branch_49 " m " A" run-text " ∧ yb_bits u40 A))"))
		(define (known49 name t m m-set) (list name (cat "lc_layer All L A" run-text " → " (here49 t m) " ∈ All → " (facts49 m)) (known-by "branch" "49" m-set)))

		(define stored "(ab_puts X sx_noLabel sx_Nil)")
		(define F
			(add-decls F
				(list
					(frame-theorem "fetch8" 15880 8) (returns-as "sink_branch_49" "fetch_frame" "rl_returns_2" "(sxd_from1 (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) mz)))")
					(hidden (room-theorem 'lc_room_fetch 'fetch "pos" 10 'End)) (hidden (room-theorem 'lc_room_test 'sink_branch_49 "pos" 8 'End))
					(lemma 'lc_own_wrote 'local
						(append (list '(Q wff) '(D M N A In Stop C Z U J H End Source K B X0 I G R X W O class) (append '(bound) (append bounds '(c9 d9 set))) '(m "Q → yi_memory M") '(b "Q → yb_bits u40 A") (list 's (cat "Q → " (state "M"))))
							(append start-row
								(list (list 'rn (cat "Q → " (ran "M" "G" "#16" "R"))) (list 'z0 (cat "Q → ¬ paLT End (pAdd " (f "M" "pos") " #8)")) '(mn "Q → yi_memory N") (list 'sn (cat "Q → " (state "N")))
									(list 'sw (cat "Q → ya_same_but M N (rl_adds_writes A " (f "M" "pos") " u8 empty_class)")) (list 'w (cat "Q → ya_word N " (f "M" "pos") " u8 W")) (list 'p9 (cat "Q → ya_word N (pAdd A blf_pos) u8 (pAdd " (f "M" "pos") " #7)"))
									'(xs "Q → rl_starts u8 W #7 O") (list 'xo (cat "Q → " stored " = O")) '(xt "Q → sx_isList sxt_Ins X") (list 'xl (cat "Q ∧ ws_isSet l → ab_puts X l sx_Nil = " stored)) (list 'xh (cat "Q → ¬ paLT #16 (natv (list_len " stored "))")))))
						(cat "Q → " (ran "N" "(list_append G X)" "#32" "R"))
						sixteen '(ar "Q → ya_area M A blc_size_arena" (lw_arena s b)) (list 'lw (cat "Q → " (laid-text "N")) '(lc_laid_where mn b sn)) (list 'ca (cat "Q → pNat " (f "N" "change")) '(by taut lw))
						(list 'rm "Q → rl_room M A #8" (list '!! 'lc_ran_room 'p 'l 'k 'c9 'd9 'm 'b 's 'dn 'do 'k0 'li 'tn (bkM-nat 8) 'z0 'rn))
						(list 'rr (cat "rl_room M A #8 → ya_area M A blc_size_arena ∧ (ya_area M " (f "M" "pos") " #8 ∧ ya_apart " (f "M" "pos") " #8 A blc_size_arena)") 'Lid)
						'(rg "Q → rl_regs M A R" (Lsyl (Lsyl (Lsyl anl anl) (!! lc_ran_is c9 d9)) rn))
						(list 'ad "Q → rl_adds M N A empty_class empty_class u8 #7 O" (list 'rl_adds_store (bkM-nat 7) (not-below 8 7) 'ar '(iand mn sw) 'w 'p9 'xs))
						(list 'au (cat "Q → rl_added M N A empty_class empty_class u8 " stored) '(Lsyl rl_adds_added (iand ad xo)))
						(list 'rz "Q → rl_regs N A R" '(rl_adds_regs (iand m ar) (Lsyl (Lsyl anr (Lsyl anr rr)) rm) yz_into_none rg ad))
						(ilist '!! 'lc_ran_added (append bounds (list 'c9 'd9 'm 'b 's 'dn 'do 'k0 'li 'tn 'mn 'ca (bkM-nat 8) 'au 'yz_into_none 'yz_into_none 'xl 'xh 'xt 'rz (bkM-add 16 16) 'rn)))))))

		# --From behind the call
		(define word (test-word "(natv T)"))
		(define E1 (cat "((Q ∧ (yi_memory m8 ∧ (ya_same_but M m8 (rl_adds_writes A " (f "M" "pos") " u8 empty_class) ∧ (ya_word m8 " (f "M" "pos") " u8 " word " ∧ ya_word m8 (pAdd A blf_pos) u8 (pAdd " (f "M" "pos") " #7))))) ∧ ("
			(state "m8") " ∧ (yv_at_first_arm m8 A" run-text " A #132 mz ∧ (yb_bits u40 A ∧ (yb_bits u40 #132 ∧ yb_bits u40 mz)))))"))
		(define by1 '(Lsyl anl anl))
		(define (one-of h) (lift-by by1 h))
		(define F
			(add-decls F
				(list
					(lemma 'lc_test_walk 'local
						(append (list '(Q wff) (append classes '(G R T M class)) (append '(bound m8) (append bounds '(c9 d9 set)))) (append program (append start-row (append (at-m (ran "M" "G" "#16" "R")) (list '(tr "Q → abl_num T") (list 'inn (cat "Q → " (here49 "T" "M") " ∈ All")) (end (tested "G" "T") "R"))))))
						(cat "Q → " (here49 "T" "M") " ∈ " goal)
						(known49 'ky "T" "M" 'su) (list 'kq (cat "Q → " (facts49 "M")) '(Lsyl (ax_mp la ky) inn)) '(tb "Q → yb_bits u40 (natv T)" (Lsyl lc_num_word tr))
						(list 'kn (cat "Q → yi_memory M ∧ (" (state "M") " ∧ (yv_at_sink_branch_49 M A" run-text " ∧ (yb_bits u40 A ∧ yb_bits u40 (natv T))))") '(by taut kq tb))
						(list 'z0 (cat "Q → ¬ paLT End (pAdd " (f "M" "pos") " #8)") '(lc_room_test m b tb s (Lsyl (Lsyl anl (Lsyl anr anr)) kn)))
						'(sl "ws_isSet sx_noLabel" (ax_mp sx_isLabels_noLabel sx_indSet)) '(tn "abl_num T → sx_isNat T" (by taut (abl_num T)))						(list 'wr (cat E1 " → " (ran "m8" (tested "G" "T") "#32" "R"))
							(ilist '!! 'lc_own_wrote (append bounds (append '(c9 d9) (append (map one-of (append (list '(m "Q → ") '(b "Q → ") '(s "Q → ")) (append start-row (list '(rn "Q → ") '(z0 "Q → ")))))
								(list (path 'anl 'anr 'anl) (path 'anl 'anr) (path 'anl 'anr 'anr 'anl) (path 'anl 'anr 'anr 'anr 'anl) (path 'anr 'anr 'anr 'anr 'anl)
									(of 'lc_starts_test (of 'tr by1)) (of (of 'anr 'lc_gives_test) (list 'iand (of 'tr by1) '(La1i sl))) (of (of 'lc_type_test 'tn) (of 'tr by1))
									(of 'lc_same_test (list 'iand (of (of 'lc_type_test 'tn) (of 'tr (of by1 'anl))) '(iand anr (La1i sl)))) (of 'lc_short_test (list 'iand (of 'tr by1) '(La1i sl)))))))))
						(list 't8 (cat E1 " ∧ " (arm "m8") " ∈ All → " (arm "m8") " ∈ " goal) (of 'to (list 'iand (of by1 'anl) (list 'iand (list 'iand (path 'anl 'anr 'anl 'anl) (path 'anl 'anr 'anl)) (list 'iand '(Lsyl wr anl) (list 'iand (path 'anl 'anr 'anr 'anl) 'anr))))))
						(list 'n8 (cat E1 " → " (arm "m8") " ∈ " goal) '(Lsyl (ob_to_if ym_pair_set) (exp t8)))
						'(!! yu_sink_branch_49 m8 has keeps links (La1i (iani su sh)) kn n8)))))

		# --The call of `fetch`
		(define walk-bounds (append '(m8) (append bounds '(z1 z2 z3 z4 z5 z6 c d x8 n9 c9 d9))))
		(define operand "(yw_get D (pAdd (yw_get D (pAdd A #16)) #32))")
		(define called "(rl_3 A (natv Y) (natv sx_Z))")
		(define walked (cat "(rl_3 A " operand " mz)"))
		(define row (append program (append start-row (list (list 'it (cat "Q → " item)) '(e4 "Q → V4 = natv Y") '(yr "Q → rbe_name Y") '(sd "is_set D") '(md "Q → yi_memory D") (list 'ss (cat "Q → " (state "D"))) (list 'rd (cat "Q → " (ran "D" "sx_Nil" "mz" "R")))))))
		(define item-classes '(V0 V1 V2 V3 V4 V5 V6 V7 V8))
		(define frame-words "(union_class (ym_window (pAdd A blf_fetch_frame) #8) empty_class)")
		(define back "ya_word N (pAdd A blf_fetch_frame) u8 (yw_word L bln_sink_branch_49)")
		(define RT (reg "R" "Y"))
		(define T1 (cat "(Q ∧ (" (known "n9") " ∧ ((" (ran "n9" (fetched "R" "Y") "#16" "R") " ∧ (yw_get n9 (pAdd A #15888) = yw_get N (pAdd A #15888) ∧ yw_get n9 (pAdd A #15896) = yw_get N (pAdd A #15896))) ∧ " (here49 RT "n9") " ∈ All)))"))
		(define (up h) (lift-by 'anl h))
		(define the-end (end (test-code "R" "Y") "R"))
		(define F
			(add-decls F
				(list
					(lemma 'lc_fetch_call 'local
						(append (list '(Q wff) (append classes (append item-classes '(Y R N class))) (append '(bound) (append walk-bounds '(set))))
							(append row (list '(si "is_set N") '(mn "Q → yi_memory N") (list 'sn (cat "Q → " (state "N"))) (list 'sm (cat "Q → ya_same_but D N " frame-words)) (list 'rt (cat "Q → " back)) (list 'room (cat "Q → ¬ paLT End (pAdd " (f "N" "pos") " #10)")) the-end)))
						(cat "Q → " (at "fetch" walked "N") " ∈ " goal)
						'(nb "Q → pNat A" (yz_nat b)) '(ar "Q → ya_area N A blc_size_arena" (lw_arena sn b)) (list 'tn "pNat mz ∧ ¬ paLT #4096 mz" (list 'iani (bkM-nat 0) (not-below 4096 0)))
						(list 'rN (cat "Q → " (ran "N" "sx_Nil" "mz" "R")) '(!! lc_ran_frames p a t x k v g e f r j n i l u q y z o x1 x2 x5 x6 c d md b ss dn do k0 li tn rd mn sm (Lsyl lc_in_frames_fetch8 nb)))
						'(rg "Q → rl_regs N A R" (Lsyl (Lsyl (Lsyl anl anl) (!! lc_ran_is c9 d9)) rN)) '(ba "Q → rl_returns_2 P L N A blf_fetch_frame bln_sink_branch_49" (lc_returns_sink_branch_49 has links alone mn nb ar rt))
						(list 'lo (cat "Q ∧ sx_head (bl_place (sx_arg1 R) Y) = sym_pLab → paLT (natv (sx_arg1 (bl_place (sx_arg1 R) Y))) (natv Z)") '(lc_lab_low (yz_lift mn) (yz_lift b) (yz_lift sn) (yz_lift rg) (yz_lift yr) anr))
						'(z0 "abl_num sx_Z ∧ (abl_hi sx_Z = mz ∧ abl_lo sx_Z = mz)" rl_register_0) '(xr "Q → abl_num sx_Z" (La1i (ax_mp z0 anl)))
						'(pl "Q → rl_places N A (sx_arg1 R)" (by taut rg (rl_regs N A R))) (list 'rr (cat "Q → abl_num " RT) '(Lsyl lc_reg_num (iand pl yr)))
						(known49 'ly RT "n9" 'set_is_set)
						(list 'lk (cat "Q ∧ " (here49 RT "n9") " ∈ All → yi_memory n9 ∧ " (state "n9")) '(Lsyl (iand anl (Lsyl anl anr)) (Lsyl (ax_mp la ly) anr)))
						(list 't2 (cat T1 " → " (here49 RT "n9") " ∈ " goal)
							(ilist '!! 'lc_test_walk 'm8
								(append bounds (append '(c9 d9) (append (map up (append program start-row))
									(list 'set_is_set (path 'anl 'anl 'anr) (path 'anr 'anl 'anr) (path 'anl 'anl 'anr 'anr) '(Lsyl rr anl) (path 'anr 'anr 'anr) '(Lsyl to (iand (Lsyl anl anl) anr))))))))
						(list 'ca (cat "Q → " (at "fetch" called "N") " ∈ " goal)
							(ilist '!! 'lc_calls_fetch (append bounds (append '(z1 z2 z3 z4 z5 z6 c d x8 n9 c9 d9 mn b sn dn do k0 li tn has keeps links alone si sh) (list 'room 'xr 'yr 'lo 'ba (bkM-add 0 16) 'lk 't2 'rN)))))
						(list 'y4 (cat "Q → " operand " = natv Y") '(mEqTrd (lc_later_32 nb it yv_alike_self) e4))
						(list 'es (cat operand " = natv Y ∧ mz = natv sx_Z → " (at "fetch" walked "N") " = " (at "fetch" called "N")) '(by congr anl anr))
						(list 'eq (cat "Q → " (at "fetch" called "N") " ∈ " goal " → " (at "fetch" walked "N") " ∈ " goal) '(Lsyl xElL (opsSym (Lsyl es (iand y4 (La1i (Teqcom natv_Z))))))) '(by taut eq ca)))))

		# --The row
		(define held "(yw_get D (pAdd A #12704))")
		(define F
			(add-decls F
				(list
					(let* ((Q8 (cat "((Q ∧ " held " = mz) ∧ paLT " operand " #4096)")) (by '(Lsyl (Lsyl anl anl) (Lsyl anl anl))) (by8 '(Lsyl anl anl)) (row2 (map (λ (h) (if (eq? (car h) 'yr) '(ny "Q → sx_isNat Y") h)) row)))
						(lemma 'lc_branch_walk 'local
							(append (list '(Q wff) (append classes (append item-classes '(Y R class))) '(bound m8 set))
								(append row2 (list (list 'hz (cat "Q → " (f "D" "held") " = mz")) (list 'kn (cat "Q → yi_memory D ∧ (" (state "D") " ∧ (yv_at_sink_branch D A" run-text " ∧ yb_bits u40 A))")) (list 'to (cat "Q ∧ (rbe_name Y ∧ " (to-arm (test-code "R" "Y") "R") ") → " (arm "m8") " ∈ " goal)))))
							(cat "Q → " (at "sink_branch" "(yp_1 A)" "D") " ∈ " goal)
							'(nb "Q → pNat A" (yz_nat b)) (list 'y4 (cat "Q → " operand " = natv Y") '(mEqTrd (lc_later_32 nb it yv_alike_self) e4))
							(list 'nm (cat Q8 " → rbe_name Y") (list 'Lsyl 'lc_name_up (list 'iand (list 'iand (of 'y4 by8) (of 'ny by8)) 'anr)))
							(list 'h0 (cat "Q → " held " = mz") 'hz) (list 'hn (cat "Q → ¬ ¬ " held " = mz") '(by taut h0))
							(list '!! 'yu_sink_branch 'm7 'has 'keeps 'links '(La1i (iani sd sh)) 'kn
								(ilist '!! 'lc_fetch_call
									(append walk-bounds
										(append (map (λ (h) (if (eq? (car h) 'ny) '(Lsyl nm (Lsyl anl anl)) (lift-by by h))) row2)
											(list 'set_is_set (path 'anl 'anr 'anl) (path 'anl 'anr) (path 'anl 'anr 'anr 'anl) (path 'anr 'anr 'anr 'anl)
												(list 'lc_room_fetch (path 'anl 'anr 'anl) (path 'anl 'anr 'anr 'anr 'anr) (path 'anl 'anr 'anr 'anr 'anr 'anr) (path 'anr 'anr 'anr 'anr 'anr 'anr) (path 'anl 'anr) (path 'anl 'anr 'anr) (path 'anl 'anr 'anr 'anr))
												(of 'to (list 'iand (of by 'anl) (list 'iand '(Lsyl nm (Lsyl (Lsyl anl anl) anl)) 'anr)))))))
								'(lw_refused has keeps (Lsyl links (Lsyl (Lsyl anl anl) anl)) refuses (La1i (iani sd sh)) (iand (Lsyl md (Lsyl (Lsyl anl anl) anl)) anr))
								'(Lsyl (lc_no_case hn) anl)))))))
		))
