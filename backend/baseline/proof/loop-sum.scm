# The walk of `sum`, the row of `add`, from its block to `next`
#
#   lc_room_PROC               the room that layer 1 gives at a procedure
#   lc_later_N                 the word N of the item in a later memory of the row
#   lc_NAME_BLOCK              from the block to where its call returns to
#   lc_NAME_tail               from the 2nd block of the row to `next`, with the code of `loop-codes.scm`
(define-library (backend baseline proof loop-sum)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-add bkM-lt)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat)
		(only (backend baseline proof number-proofs) num)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof safe) fact-theorem)
		(only (backend baseline proof facts) field)
		(only (backend baseline proof states) sets variables-of parameters-of)
		(only (backend baseline proof closed) block-of)
		(only (backend baseline proof regs-calls) not-below field-area)
		(only (backend baseline proof regs-emits) literal value-of)
		(only (backend baseline proof loop-gone) run-text)
		(only (backend baseline proof loop-ran) piece ran code frames start-hyps short-hyps)
		(only (backend baseline proof loop-does) lift-by bounds)
		(only (backend baseline proof loop-const-walk) returns returns-as)
		(only (backend baseline proof loop-codes) sums)
		(prefix (only (backend baseline proof loop-marks) F) backend/baseline/proof/loop-marks:)
		(prefix (only (backend baseline proof loop-codes) F) backend/baseline/proof/loop-codes:)
		(prefix (only (backend baseline proof loop-const-walk) F) backend/baseline/proof/loop-const-walk:))
	(export F item names-text row-hyps ran-classes walk-bounds tail-bounds tail-code specs freed known known-at known-by goal at hidden room-theorem frame-theorem)
	(begin
		(define F (unit "backend/baseline/proof/loop-sum"))
		(import-unit F backend/baseline/proof/loop-marks:F)
		(import-unit F backend/baseline/proof/loop-codes:F)
		(import-unit F backend/baseline/proof/loop-const-walk:F)
		(define cat string-append)
		(define dec number->string)
		(define (nr n) (cat "#" (dec n)))
		(define (sym . s) (string->symbol (apply cat s)))
		(define (f m x) (cat "(yp_field " m " A blf_" x ")"))
		(define (hidden d) (ilist (car d) (cadr d) 'local (cdddr d)))
		# the proof S behind P, and a path of them
		(define (of s p) (list 'Lsyl s p))
		(define (path . ps) (let loop ((ps ps)) (if (null? (cdr ps)) (car ps) (of (car ps) (loop (cdr ps))))))

		# --The room at a procedure
		(define (at-field x) (list 'yw_get 'M (list 'pAdd 'A (num (field x)))))
		(define (room-theorem name proc x k y)
			(hidden (fact-theorem name proc (parameters-of (block-of proc)) '() (list (list 'wn (list 'paLT y (list 'pAdd (at-field x) (num k))))))))
		(define F
			(add-decls F
				(list (room-theorem 'lc_room_take 'take "pos" 8 'End) (room-theorem 'lc_rows_take 'take "change" 24 'Out)
					(room-theorem 'lc_room_move 'move "pos" 10 'End) (room-theorem 'lc_room_alu 'alu "pos" 18 'End)
					(room-theorem 'lc_room_narrow 'narrow "pos" 12 'End) (room-theorem 'lc_rows_given 'given "change" 24 'Out))))

		# --The item in a later memory
		(define item "lc_item D A V0 V1 V2 V3 V4 V5 V6 V7 V8")
		(define front "yv_alike D M (pAdd A #8) (pAdd A #128)")
		(define (word-in k) (cat "(yw_get M (pAdd (yw_get M (pAdd A #16)) " (nr k) "))"))
		(define (in-front k)
			(lemma (sym "lc_ahead_" (dec k)) 'local '((A class)) (cat "pNat A → yv_inside (pAdd A " (nr k) ") #8 (pAdd A #8) (pAdd A #128)")
				(list 'z (cat "pNat A → pNat (pAdd A " (nr k) ") ∧ (¬ paLT (pAdd A " (nr k) ") (pAdd A #8) ∧ ¬ paLT (pAdd A #128) (pAdd (pAdd A " (nr k) ") #8))") (list 'iand (list 'lc_add_nat (bkM-nat k)) '(iand (by lia) (by lia))))
				(list 'out (cat "pNat A → yv_inside (pAdd A " (nr k) ") #8 (pAdd A #8) (pAdd A #128)") 'z) 'out))
		(define (later k)
			(define v (cat "V" (dec (quotient k 8))))
			(define there (cat "(pAdd A " (nr (+ k 24)) ")"))
			(define (inside k) (list 'yv_alike_at 'al (of (sym "lc_ahead_" (dec k)) 'nb)))
			(lemma (sym "lc_later_" (dec k)) 'local (list '(Q wff) '(D M A V0 V1 V2 V3 V4 V5 V6 V7 V8 class) '(nb "Q → pNat A") (list 'it (cat "Q → " item)) (list 'al (cat "Q → " front))) (cat "Q → " (word-in k) " = " v)
				(list 'd (cat item " → yw_get D (pAdd A #16) = pAdd A #24") '(by taut (lc_item D A V0 V1 V2 V3 V4 V5 V6 V7 V8))) (list 'v (cat item " → yw_get D " there " = " v) '(by taut (lc_item D A V0 V1 V2 V3 V4 V5 V6 V7 V8)))
				(list 'i1 "Q → yw_get M (pAdd A #16) = yw_get D (pAdd A #16)" (inside 16)) (list 'i2 (cat "Q → yw_get M " there " = yw_get D " there) (inside (+ k 24)))
				(list 'c (cat "yw_get M (pAdd A #16) = pAdd A #24 → pAdd (yw_get M (pAdd A #16)) " (nr k) " = pAdd (pAdd A #24) " (nr k)) '(by congr)) (list 'a (cat "pNat A → pAdd (pAdd A #24) " (nr k) " = pAdd A " (nr (+ k 24))) '(by lia))
				'(mEqTrd (yx_get_at (mEqTrd (Lsyl c (mEqTrd i1 (Lsyl d it))) (Lsyl a nb))) (mEqTrd i2 (Lsyl v it)))))

		# --The frames
		(define (frame-window o k) (cat "(union_class (ym_window (pAdd A " (nr o) ") " (nr k) ") empty_class)"))
		(define (frame-theorem name o k)
			(define d (- o 15688))
			(lemma (sym "lc_in_frames_" name) 'local '((A class)) (cat "pNat A → " (frame-window o k) " ⊆ " frames)
				(list 'nf "pNat #15688" (bkM-nat 15688)) (list 'nd (cat "pNat " (nr d)) (bkM-nat d))
				(list 'off (cat "pNat A → ya_off (pAdd A " (nr o) ") (pAdd A #15688) " (nr d) " " (nr d)) (list 'yv_off (list 'lc_add_nat (bkM-nat o)) '(lc_add_nat nf) 'nd 'nd '(by lia) '(by lia)))
				(list 'yz_into_and (list 'rl_window_in (list 'iani (bkM-nat 712) (bkM-nat k)) (bkM-add d k) (not-below 712 (+ d k)) 'off) 'yz_into_none)))

		(define F
			(add-decls F
				(append (map in-front '(16 32 48 56 64))
					(append (map later '(8 24 32 40))
						(list
							(frame-theorem "take" 16328 8) (frame-theorem "move" 15944 16) (frame-theorem "alu" 16008 16) (frame-theorem "narrow" 16072 8) (frame-theorem "given" 16392 8)
							(lemma 'lc_num_word 'local '((X class)) "abl_num X → yb_bits u40 (natv X)" '(n "sx_isNat X → pNat (natv X)" natvNat) '(z "pNat (natv X) ∧ paLT (natv X) #16 → paLT (natv X) #18446744073709551616" (by lia :cert ((0 1))))
								'(w "pNat (natv X) ∧ paLT (natv X) #18446744073709551616 → yb_bits u40 (natv X)" rl_word) '(by taut n z w (abl_num X)))
							(lemma 'lc_width_word 'local '((B class)) "pNat B ∧ ¬ paLT #64 B → paLT B #18446744073709551616" '(by lia :cert ((0 1))))
							(lemma 'lc_ran_front 'local '((D M A C U J Z K H B X0 G I T R class) (bound c d p l k set)) (cat (ran "M" "G" "T" "R") " → " front)
								(list 'ru (cat (ran "M" "G" "T" "R") " → (rl_regs M A R ∧ " code "G) ∧ ∃ c ∃ d " (piece "D" "M" "X0" "c" "G" "I" "d" "T")) '(!! lc_ran_is c d))
								(list 'a1 (cat (piece "D" "M" "X0" "c" "G" "I" "d" "T") " → " front) '(Lsyl (Lsyl anl (Lsyl anr anl)) (!! lc_piece_is p l k)))
								(list 'rw (cat "∃ c ∃ d " (piece "D" "M" "X0" "c" "G" "I" "d" "T") " → " front) '(!! eex c (!! eex d a1))) '(Lsyl rw (Lsyl anr ru))))))))

		# --What is so in the whole row: D is the memory at its block, and M that at the block where it is
		(define walk-bounds (append bounds '(z1 z2 z3 z4 z5 z6 c d x8 n9 c9 d9 x3 x4)))
		(define names-text "((rbe_name NY ∧ (rbe_name NA ∧ rbe_name NB)) ∧ (sx_isNat NW ∧ (paLT mz (natv NW) ∧ ¬ paLT u40 (natv NW))))")
		(define all-text (cat "lc_layer All L A" run-text))
		(define (known m) (cat "(yi_memory " m " ∧ yv_state " m " A" run-text ")"))
		(define row-hyps
			(append (list '(has "blb_has P") '(keeps "yk_part P L All All yk_all") '(links "Q → yw_links P L") '(alone "Q → yw_alone L") '(refuses "lc_refuses Exit") '(sh "is_set Tr") (list 'la all-text) '(b "Q → yb_bits u40 A"))
				(append (filter (λ (h) (not (eq? (car h) 'tn))) (append start-hyps short-hyps))
					(list (list 'it (cat "Q → " item)) '(e1 "Q → V1 = natv NW") '(e3 "Q → V3 = natv NY") '(e4 "Q → V4 = natv NA") '(e5 "Q → V5 = natv NB") (list 'nm (cat "Q → " names-text))))))
		(define ran-classes '(P L Exit All Ends Tr A In Stop C Z U J H End Source D K B X0 I NW NY NA NB V0 V1 V2 V3 V4 V5 V6 V7 V8))
		(define goal "lc_to P L All Exit Ends")
		(define (at block args m) (cat "pair bln_" block " (pair " args " (pair " m " Tr))"))
		(define one "(yp_1 A)")
		(define freed "(rl_freed R)")
		(define D0 "(sx_arg1 (rl_head_of R))")
		(define (behind g x) (cat "(list_append " g " " x ")"))
		(define (kept m k) (cat "yw_get " m " (pAdd A " (nr k) ") = natv X"))
		(define nameY '(Lsyl (Lsyl anl anl) nm)) (define nameA '(Lsyl (Lsyl anl (Lsyl anr anl)) nm)) (define nameB '(Lsyl (Lsyl anr (Lsyl anr anl)) nm))

		# --A call: what is so of the block and of the procedure that it calls
		(define (spec . xs) xs)
		(define (at-spec k) (λ (s) (list-ref s k)))
		(define tag-of (at-spec 0)) (define args-of (at-spec 1)) # of the block
		(define proc-of (at-spec 2)) (define offset-of (at-spec 3)) # the procedure, and its frame
		(define put-of (at-spec 4)) # the word that the block puts behind the return address, or #false
		(define back-of (at-spec 5)) (define bargs-of (at-spec 6)) # where it returns to
		(define code-of (at-spec 7)) (define regs-of (at-spec 8)) # there, from the code G, the registers R and the register X here
		(define rooms-of (at-spec 9))
		(define called-of (at-spec 10)) (define walked-of (at-spec 11)) (define eqs-of (at-spec 12)) # the arguments by the contract and by the walk, and why they are the same
		(define held-of (at-spec 13)) # the offset of the word X in the arena, or #false
		(define own-of (at-spec 14)) # the contract's own hypotheses
		(define (given? s) (equal? (proc-of s) "given"))
		(define (operand-of s) (cond ((equal? (proc-of s) "move") "NA") ((equal? (proc-of s) "alu") "NB") (else #false)))
		(define (stays-at s) (+ 8 (offset-of s)))
		(define (size-of s) (if (put-of s) 16 8))
		(define (with-x? s) (not (or (given? s) (equal? (tag-of s) "112"))))
		(define (word-eq k n) (list (cat (word-in k) " = natv " n) (sym "y" (dec k))))
		(define (specs o)
			(define op (literal (list-ref o 2))) (define g (literal (list-ref o 3)))
			(list
				(spec "112" "(rl_3 X1 A X3)" "take" 16328 #false "106" (λ (g r x) (cat "(rl_2 A (natv " x "))")) (λ (g r x) (behind g (cat "(rl_take_spill " r ")"))) (λ (r) (cat "(rl_freed " r ")"))
					'(("pos" 8 "End" room "lc_room_take") ("change" 24 "H" rm "lc_rows_take")) one one '() #false '(room rm ba tv))
				(spec "106" "(rl_2 A (natv X))" "move" 15944 "(natv X)" "97" (λ (g r x) one) (λ (g r x) (behind g (cat "(bl_mov (sx_arg1 " r ") " x " NA sx_Nil)"))) (λ (r) r)
					'(("pos" 10 "End" room "lc_room_move")) "(rl_3 A (natv X) (natv NA))" (cat "(rl_3 A (natv X) " (word-in 32) ")") (list (word-eq 32 "NA")) #false (list 'room 'xr nameA 'lo 'ba 'tv))
				(spec "97" one "alu" 16008 "(yw_get M (pAdd A #15952))" "88" (λ (g r x) one) (λ (g0 r x) (behind g0 (cat "(bl_alu (sx_arg1 " r ") " op " " g " " x " NB sx_Nil)"))) (λ (r) r)
					'(("pos" 18 "End" room "lc_room_alu")) (cat "(yp_4 A (natv X) (natv NB) (natv " g "))") (cat "(yp_4 A (yw_get M (pAdd A #15952)) " (word-in 40) " " (nr (list-ref o 3)) ")")
					(list (list (kept "M" 15952) 'kw) (word-eq 40 "NB") (list (cat (nr (list-ref o 3)) " = natv " g) 'gq)) 15952 (list 'room 'xr nameB 'lo 'ba 'tv 'gn))
				(spec "88" one "narrow" 16072 #false "83" (λ (g r x) one) (λ (g r x) (behind g (cat "(bl_mask NW " x " sx_Nil)"))) (λ (r) r)
					'(("pos" 12 "End" room "lc_room_narrow")) "(rl_3 A (natv X) (natv NW))" (cat "(rl_3 A (yw_get M (pAdd A #16016)) " (word-in 8) ")") (list (list (kept "M" 16016) 'kw) (word-eq 8 "NW")) 16016 '(room xr wl ba tv))
				(spec "83" one "given" 16392 #false "78" (λ (g r x) one) (λ (g r x) g) (λ (r) (cat "(bl_take " r " NY)"))
					'(("change" 24 "H" rm "lc_rows_given")) "(rl_3 A (natv NY) (natv NW))" (cat "(rl_3 A " (word-in 24) " " (word-in 8) ")") (list (word-eq 24 "NY") (word-eq 8 "NW")) #false (list 'rm nameY 'ws 'ba 're))))
		(define (frame-name s) (cat (proc-of s) "_frame"))
		(define (x-of s) (if (equal? (tag-of s) "112") D0 "X"))
		(define (regs-at s r) (if (given? s) (cat "(rl_freed " r ")") r))
		# the block B of the row in M
		(define (block-at name b args m) (at (cat "sink_" name "_" b) args m))
		# from Q, behind the call, at the memory M
		(define (goes-on name s m q g t r x)
			(define r2 (ran m ((code-of s) g r x) t ((regs-of s) r)))
			(define stays (cat "yw_get " m " (pAdd A " (nr (stays-at s)) ") = natv " x))
			(cat q " ∧ (" (known m) " ∧ (" (if (put-of s) (cat "(" r2 " ∧ " stays ")") r2) " ∧ " (block-at name (back-of s) ((bargs-of s) g r x) m) " ∈ All))"))
		(define (own-hyps s) (append (if (with-x? s) '((xr "Q → abl_num X")) '()) (if (held-of s) (list (list 'kw (cat "Q → " (kept "M" (held-of s))))) '())))
		(define (at-block s)
			(list '(tn "pNat T ∧ ¬ paLT #4096 T") '(su "is_set M") '(m "Q → yi_memory M") (list 's (cat "Q → yv_state M A" run-text)) (list 'rn (cat "Q → " (ran "M" "G" "T" (regs-at s "R"))))))
		(define (end-hyps name s)
			(append (if (given? s) '() '((tv "pAdd T #16 = V")))
				(list (list 'to (cat (goes-on name s "n9" "Q" "G" (if (given? s) "T" "V") "R" (x-of s)) " → " (block-at name (back-of s) ((bargs-of s) "G" "R" (x-of s)) "n9") " ∈ " goal)))))
		(define (classes-with s more) (append ran-classes (append more (append (if (with-x? s) '(X) '()) (append (if (given? s) '() '(V)) '(R G T M class))))))
		(define (conj xs) (if (null? (cdr xs)) (car xs) (cat "(" (car xs) " ∧ " (conj (cdr xs)) ")")))
		(define (iands xs) (if (null? (cdr xs)) (car xs) (list 'iand (car xs) (iands (cdr xs)))))
		# the parts of a conjunction of N
		(define (projections n)
			(define (down i) (if (= i 1) 'anr (of 'anr (down (- i 1)))))
			(map (λ (i) (cond ((= i (- n 1)) (down i)) ((= i 0) 'anl) (else (of 'anl (down i))))) (iota 0 1 n)))
		(define (theorem-at name s t) (sym "lc_" name "_" (tag-of s) t))
		(define (known-at name b args m)
			(list (cat all-text " → " (block-at name b args m) " ∈ All → yi_memory " m " ∧ (yv_state " m " A" run-text " ∧ " (if (equal? b "78") "yb_bits u40 A)" (cat "(yv_at_sink_" name "_" b " " m " A" run-text " ∧ yb_bits u40 A))")))))
		(define (known-by name b m-set) (let ((n (sym "sink_" name "_" b))) (ilist '!! (sym "lk_" (symbol->string n)) (append (sets (variables-of (block-of n))) (list m-set 'sh)))))

		# where the call is, in the memory N behind the writes to the frame
		(define (call-theorem o s)
			(define name (car o))
			(define frame (frame-name s))
			(define BL (cat "sink_" name "_" (back-of s)))
			(define bargs ((bargs-of s) "G" "R" (x-of s)))
			(define back (at BL bargs "n9"))
			(define put (put-of s)) (define stay (stays-at s))
			(define word-hyp (cat "ya_word N (pAdd A blf_" frame ") u8 (yw_word L bln_" BL ")"))
			(define r (regs-at s "R"))
			(define called (at (proc-of s) (called-of s) "N")) (define walked (at (proc-of s) (walked-of s) "N"))
			(define eqs (eqs-of s))
			(define gi (list-ref o 3)) (define oi (list-ref o 2)) (define g (literal gi)) (define op (literal oi))
			(define (word-of k) (find (λ (q) (eq? (cadr q) (sym "y" (dec k)))) eqs))
			(define operand (operand-of s))
			(apply lemma
				(append
					(list (theorem-at name s "_call") 'local
						(append (list '(Q wff) (cons 'N (classes-with s '())) (append '(bound) (append walk-bounds '(set)))) (append row-hyps (append (own-hyps s) (append (at-block s)
							(append (list '(si "is_set N") '(mn "Q → yi_memory N") (list 'sn (cat "Q → yv_state N A" run-text)) (list 'sm (cat "Q → ya_same_but M N (union_class (ym_window (pAdd A blf_" frame ") " (nr (size-of s)) ") empty_class)")) (list 'wf (cat "Q → " (if put (cat word-hyp " ∧ ya_word N (pAdd A " (nr stay) ") u8 " put) word-hyp))))
								(append (map (λ (x) (list (list-ref x 3) (cat "Q → ¬ paLT " (list-ref x 2) " (pAdd " (f "N" (car x)) " " (nr (cadr x)) ")"))) (rooms-of s))
									(end-hyps name s)))))))
						(cat "Q → " walked " ∈ " goal)
						'(nb "Q → pNat A" (yz_nat b)) '(ar "Q → ya_area N A blc_size_arena" (lw_arena sn b)) (list 'al (cat "Q → " front) '(Lsyl (!! lc_ran_front c9 d9 p l k) rn)))
					(append
						(map (λ (k) (list (sym "y" (dec k)) (cat "Q → " (car (word-of k))) (list 'mEqTrd (list (sym "lc_later_" (dec k)) 'nb 'it 'al) (sym "e" (dec (quotient k 8)))))) (filter word-of '(8 24 32 40)))
						(append
							(list (list 'rN (cat "Q → " (ran "N" "G" "T" r)) (append '(!! lc_ran_frames p a t x k v g e f r j n i l u q y z o x1 x2 x3 x4 c d m b s dn do k0 li tn rn mn sm) (list (of (sym "lc_in_frames_" (proc-of s)) 'nb))))
								(list 'rg (cat "Q → rl_regs N A " r) '(Lsyl (Lsyl (Lsyl anl anl) (!! lc_ran_is c9 d9)) rN)) (list 'rt (cat "Q → " word-hyp) (if put '(Lsyl anl wf) 'wf))
								(list 'ba (cat "Q → " (if (equal? (proc-of s) "take") "rl_returns_2" "yp_returns") " P L N A blf_" frame " bln_" BL) (list (sym "lc_returns_" BL) 'has 'links 'alone 'mn 'nb 'ar 'rt))
								(append (cons 'ly (known-at name (back-of s) bargs "n9")) (list (known-by name (back-of s) 'set_is_set)))
								(list 'lk (cat "Q ∧ " back " ∈ All → yi_memory n9 ∧ yv_state n9 A" run-text) '(Lsyl (iand anl (Lsyl anl anr)) (Lsyl (ax_mp la ly) anr))))
							(append
								(if operand
									(let ((p (cat "(bl_place (sx_arg1 R) " operand ")")))
										(list (list 'lo (cat "Q ∧ sx_head " p " = sym_pLab → paLT (natv (sx_arg1 " p ")) (natv Z)") (list 'lc_lab_low '(yz_lift mn) '(yz_lift b) '(yz_lift sn) '(yz_lift rg) (list 'yz_lift (if (equal? operand "NA") nameA nameB)) 'anr))))
									'())
								(append
									(if (equal? (proc-of s) "alu")
										(list (list 'gv (cat "natv " g " = " (nr gi)) (value-of gi)) (list 'ov (cat "natv " op " = " (nr oi)) (value-of oi)) (list 'gs (cat "sx_isNat " g) (sxb-isnat gi)) (list 'os (cat "sx_isNat " op) (sxb-isnat oi)) (list 'gq (cat "Q → " (nr gi) " = natv " g) '(La1i (Teqcom gv)))
											(list 'gl (cat "paLT " (nr gi) " #16") (bkM-lt gi 16)) (list 'ol (cat "paLT " (nr oi) " #256") (bkM-lt oi 256)) (list 'g1 (cat "natv " g " = " (nr gi) " → (paLT (natv " g ") #16 ↔ paLT " (nr gi) " #16)") '(by congr)) (list 'o1 (cat "natv " op " = " (nr oi) " → (paLT (natv " op ") #256 ↔ paLT " (nr oi) " #256)") '(by congr))
											(list 'g2 (cat "paLT (natv " g ") #16") '(by taut gv g1 gl)) (list 'o2 (cat "paLT (natv " op ") #256") '(by taut ov o1 ol)) (list 'gz (cat "abl_num " g) '(iani gs g2)) (list 'ob (cat op " ∈ abs_byte") '(ax_mp o2 (ax_mp os abs_byteI)))
											(list 'oe (cat (nr oi) " = pAdd (pMul " (nr gi) " u8) (Tb1 u1)") '(by lia)) (list 'oc (cat "natv " g " = " (nr gi) " → pAdd (pMul (natv " g ") u8) (Tb1 u1) = pAdd (pMul " (nr gi) " u8) (Tb1 u1)") '(by congr))
											(list 'od (cat "natv " op " = pAdd (pMul (natv " g ") u8) (Tb1 u1)") '(Teqtr ov (Teqtr oe (Teqcom (ax_mp gv oc)))))
											(list 'gn (cat "Q → abl_num " g " ∧ (" op " ∈ abs_byte ∧ natv " op " = pAdd (pMul (natv " g ") u8) (Tb1 u1))") '(La1i (iani gz (iani ob od)))))
										'())
									(append
										(if (given? s) (list (list 're (cat freed " = " freed) 'mEqId) '(wa "pNat (natv NW) ∧ ¬ paLT #64 (natv NW) → paLT (natv NW) #256" lc_width_low) '(wn "sx_isNat NW → pNat (natv NW)" natvNat) '(ws "Q → pNat (natv NW) ∧ paLT (natv NW) u100" (by taut nm wn wa))) '())
										(append
											(if (equal? (proc-of s) "narrow") (list '(wa "pNat (natv NW) ∧ ¬ paLT #64 (natv NW) → paLT (natv NW) #18446744073709551616" lc_width_word) '(wn "sx_isNat NW → pNat (natv NW)" natvNat) '(wl "Q → sx_isNat NW ∧ paLT (natv NW) u10000000000000000" (by taut nm wn wa))) '())
											(append
												(if put
													(let ((there (cat "yw_get N (pAdd A " (nr stay) ")")) (r2 (ran "n9" ((code-of s) "G" "R" "X") "V" ((regs-of s) "R"))))
														(list (list 'pg (cat "yi_memory N ∧ ya_area N (pAdd A " (nr stay) ") u8 → ya_word N (pAdd A " (nr stay) ") u8 " put " → " there " = " put) 'yp_get) (list 'pa (cat "Q → ya_area N (pAdd A " (nr stay) ") u8") (field-area stay 'ar 'nb))
															(list 'pw (cat "Q → " there " = " put) '(by taut pg pa mn wf)) (list 'pz (cat "Q → " there " = natv X") (if (held-of s) '(mEqTrd pw kw) 'pw))
															(list 'to2 (cat "Q ∧ (" (known "n9") " ∧ ((" r2 " ∧ yw_get n9 (pAdd A " (nr stay) ") = " there ") ∧ " back " ∈ All)) → " back " ∈ " goal)
																(of 'to (list 'iand 'anl (list 'iand (path 'anl 'anr) (list 'iand (list 'iand (path 'anl 'anl 'anr 'anr) (list 'mEqTrd (path 'anr 'anl 'anr 'anr) '(yz_lift pz))) (path 'anr 'anr 'anr))))))))
													'())
												(append
													(list (list 'ca (cat "Q → " called " ∈ " goal)
														(ilist '!! (sym "lc_calls_" (proc-of s))
															(append bounds (append (if operand '(z1 z2 z3 z4 z5 z6 c d) '()) (append '(x8 n9 c9 d9 mn b sn dn do k0 li tn has keeps links alone si sh) (append (own-of s) (list 'lk (if put 'to2 'to) 'rN))))))))
													(if (null? eqs) '(ca)
														(list (list 'es (cat (conj (map car eqs)) " → " walked " = " called) (if (null? (cdr eqs)) '(by congr) (ilist 'by 'congr (projections (length eqs)))))
															(list 'eq (cat "Q → " called " ∈ " goal " → " walked " ∈ " goal) (of 'xElL (list 'opsSym (of 'es (iands (map cadr eqs)))))) '(by taut eq ca))))))))))))))

		# from the block to where its call returns to
		(define (block-theorem o s)
			(define name (car o)) (define tag (tag-of s))
			(define take? (equal? tag "112"))
			(define by (if take? '(Lsyl anl (Lsyl anl anl)) '(Lsyl anl anl)))
			(define count (length (parameters-of (block-of (sym (proc-of s))))))
			(define bits (if (= count 1) (list (path 'anr 'anr 'anr 'anr)) (map (λ (p) (path p 'anr 'anr 'anr 'anr)) (projections count))))
			(define here (at (cat "sink_" name "_" tag) (args-of s) "M"))
			(define hyps (append row-hyps (append (own-hyps s) (at-block s))))
			(define (by-q h) (lift-by by h))
			(define (room x) (ilist (sym (list-ref x 4)) (path 'anl 'anr 'anl) (append bits (list (path 'anl 'anr) (path 'anl 'anr 'anr) (path 'anl 'anr 'anr 'anr)))))
			(define exit
				(ilist '!! (theorem-at name s "_call")
					(append walk-bounds
						(append (map by-q hyps)
							(append (list 'set_is_set (path 'anl 'anr 'anl) (path 'anl 'anr) (path 'anl 'anr 'anr 'anl) (path 'anr 'anr 'anr 'anl))
								(append (map room (rooms-of s)) (map by-q (end-hyps name s))))))))
			(define own (if take? (list (list 'kn (cat "Q → yi_memory M ∧ (yv_state M A" run-text " ∧ (yv_at_sink_" name "_112 M A" run-text " ∧ (yb_bits u40 X1 ∧ (yb_bits u40 A ∧ yb_bits u40 X3))))"))) (list (list 'inn (cat "Q → " here " ∈ All")))))
			(define layer (if take? '() (list (append (cons 'ky (known-at name tag (args-of s) "M")) (list (known-by name tag 'su))))))
			(apply lemma
				(append
					(list (theorem-at name s "") 'local (append (list '(Q wff) (classes-with s (if take? '(X1 X3) '())) (append '(bound m9) (append walk-bounds '(set)))) (append hyps (append own (end-hyps name s)))) (cat "Q → " here " ∈ " goal))
					(append layer
						(append
							(if (equal? tag "106")
								(list '(xb "Q → yb_bits u40 (natv X)" (Lsyl lc_num_word xr)) (list 'kn (cat "Q → yi_memory M ∧ (yv_state M A" run-text " ∧ (yv_at_sink_" name "_106 M A" run-text " ∧ (yb_bits u40 A ∧ yb_bits u40 (natv X))))") '(by taut ky la inn xb)))
								'())
							(list
								(append (list '!! (sym "yu_sink_" name "_" tag) 'm9 'has 'keeps 'links '(La1i (iani su sh)) (if (or take? (equal? tag "106")) 'kn '(Lsyl (ax_mp la ky) inn)) exit)
									(if take? (list '(lw_refused has keeps (Lsyl links (Lsyl anl anl)) refuses (La1i (iani su sh)) (iand (Lsyl m (Lsyl anl anl)) anr))) '()))))))))
		(define (last-theorem o)
			(define name (car o))
			(define here (at (cat "sink_" name "_78") one "M")) (define next (at "next" one "M"))
			(lemma (sym "lc_" name "_78") 'local
				(list '(Q wff) '(P L Exit All Ends Tr A In Stop C Z U J H End Source M class) '(bound m9 set) '(has "blb_has P") '(keeps "yk_part P L All All yk_all") '(links "Q → yw_links P L") '(sh "is_set Tr") (list 'la all-text) '(su "is_set M")
					(list 'inn (cat "Q → " here " ∈ All")) (list 'to (cat "Q ∧ " next " ∈ All → " next " ∈ " goal)))
				(cat "Q → " here " ∈ " goal)
				(append (cons 'ky (known-at name "78" one "M")) (list (known-by name "78" 'su)))
				(list 'n1 (cat "(Q ∧ (yv_state M A" run-text " ∧ yb_bits u40 A)) ∧ " next " ∈ All → " next " ∈ " goal) '(Lsyl to (iand (Lsyl anl anl) anr)))
				(list 'n2 (cat "Q ∧ (yv_state M A" run-text " ∧ yb_bits u40 A) → " next " ∈ " goal) '(Lsyl (lc_to_if ym_pair_set) (exp n1)))
				(list '!! (sym "yu_sink_" name "_78") 'm9 'has 'keeps 'links '(La1i (iani su sh)) '(Lsyl (ax_mp la ky) inn) 'n2)))

		# --The blocks 1 after the other
		(define memories '("m1" "m2" "m3" "m4" "m5"))
		(define tail-bounds (append (map sym memories) (cons 'm9 walk-bounds)))
		# the registers that the call K gets, from 1, and the code behind the first K calls
		(define (tail-regs k) (if (or (= k 1) (= k 5)) "R" freed))
		(define (tail-code ss k) (if (= k 0) "sx_Nil" ((code-of (list-ref ss (- k 1))) (tail-code ss (- k 1)) (tail-regs k) D0)))
		(define (most k) (if (= k 0) "mz" (nr (* 16 (min k 4)))))
		(define (tail-theorem o)
			(define name (car o)) (define ss (specs o))
			(define (context k) (if (= k 0) "Q" (cat "(" (goes-on name (list-ref ss (- k 1)) (list-ref memories (- k 1)) (context (- k 1)) (tail-code ss (- k 1)) (most k) (tail-regs k) D0) ")")))
			(define (up k) (if (= k 1) 'anl (of (up (- k 1)) 'anl)))
			(define last-memory "m5")
			# at the block behind K calls, in the context K
			(define (step k)
				(define s (list-ref ss k))
				(define first? (= k 0))
				(define put? (and (not first?) (put-of (list-ref ss (- k 1)))))
				(define (said h)
					(case (car h)
						((tn) (list 'iani (bkM-nat (* 16 k)) (not-below 4096 (* 16 k)))) ((tv) (bkM-add (* 16 k) 16)) ((to) (sym "s" (dec (+ k 1))))
						(else
							(if first? (car h)
								(case (car h)
									((su) 'set_is_set) ((m) (path 'anl 'anl 'anr)) ((s) (path 'anr 'anl 'anr)) ((rn) (if put? (path 'anl 'anl 'anr 'anr) (path 'anl 'anr 'anr))) ((kw) (path 'anr 'anl 'anr 'anr)) ((inn) (path 'anr 'anr 'anr))
									((xr) (of 'xr (up k))) (else (lift-by (up k) h)))))))
				(define hyps (append row-hyps (append (own-hyps s) (append (at-block s) (cons (if first? '(kn "") '(inn "")) (end-hyps name s))))))
				(define args (cond (first? "(rl_3 X1 A X3)") ((= k 1) (cat "(rl_2 A (natv " D0 "))")) (else one)))
				(list (sym "s" (dec k)) (cat (context k) " → " (at (cat "sink_" name "_" (tag-of s)) args (if first? "D" (list-ref memories (- k 1)))) " ∈ " goal)
					(ilist '!! (theorem-at name s "") (append (cons 'm9 (map (λ (x) (if (eq? x 'n9) (sym (list-ref memories k)) x)) walk-bounds)) (map said hyps)))))
			(define next (at "next" one last-memory))
			(apply lemma
				(append
					(list (sym "lc_" name "_tail") 'local
						(append (list '(Q wff) (append ran-classes '(X1 X3 R class)) (append '(bound) (append tail-bounds '(set)))) (append row-hyps
							(list '(su "is_set D") '(m "Q → yi_memory D") (list 's (cat "Q → yv_state D A" run-text)) (list 'rn (cat "Q → " (ran "D" "sx_Nil" "mz" "R"))) (list 'xr (cat "Q → abl_num " D0))
								(list 'kn (cat "Q → yi_memory D ∧ (yv_state D A" run-text " ∧ (yv_at_sink_" name "_112 D A" run-text " ∧ (yb_bits u40 X1 ∧ (yb_bits u40 A ∧ yb_bits u40 X3))))"))
								(list 'to (cat "Q ∧ (" (known last-memory) " ∧ (" (ran last-memory (tail-code ss 5) "#64" "(bl_take R NY)") " ∧ " next " ∈ All)) → " next " ∈ " goal)))))
						(cat "Q → " (at (cat "sink_" name "_112") "(rl_3 X1 A X3)" "D") " ∈ " goal)
						(list 's5 (cat (context 5) " → " (at (cat "sink_" name "_78") one last-memory) " ∈ " goal)
							(list '!! (sym "lc_" name "_78") 'm9 'has 'keeps (of 'links (up 5)) 'sh 'la 'set_is_set (path 'anr 'anr 'anr)
								(of 'to (list 'iand (of (up 5) 'anl) (list 'iand (path 'anl 'anr 'anl) (list 'iand (path 'anl 'anr 'anr 'anl) 'anr)))))))
					(append (map step '(4 3 2 1)) (list (caddr (step 0)))))))
		(define (row-of o)
			(append (append (map (λ (s) (call-theorem o s)) (specs o)) (map (λ (s) (block-theorem o s)) (specs o))) (list (last-theorem o) (tail-theorem o))))
		(define walked (list (car sums)))
		(define F
			(add-decls F
				(foldr append '()
					(map (λ (o) (define B (cat "sink_" (car o) "_"))
							(append
								(list (returns-as (cat B "106") "take_frame" "rl_returns_2" "(sxd_from1 (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) mz)))") (returns (cat B "97") "move_frame") (returns (cat B "88") "alu_frame") (returns (cat B "83") "narrow_frame") (returns (cat B "78") "given_frame"))
								(row-of o)))
						walked))))
		))
