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
		(only (backend baseline proof loop-inside) keeps-All to-All)
		(only (backend baseline proof loop-gone) run-text)
		(only (backend baseline proof loop-ran) piece ran code frames start-hyps short-hyps)
		(only (backend baseline proof loop-does) lift-by bounds)
		(only (backend baseline proof loop-const-walk) returns returns-as)
		(only (backend baseline proof loop-codes) sums wide?)
		(only (backend baseline proof loop-walks) rows)
		(prefix (only (backend baseline proof loop-marks) F) backend/baseline/proof/loop-marks:)
		(prefix (only (backend baseline proof loop-codes) F) backend/baseline/proof/loop-codes:)
		(prefix (only (backend baseline proof loop-const-walk) F) backend/baseline/proof/loop-const-walk:))
	(export F item names-text row-hyps ran-classes walk-bounds tail-bounds tail-code tail-most first-w memories-of specs freed known known-at known-by goal at hidden room-theorem frame-theorem)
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
							(frame-theorem "take8" 16328 8) (frame-theorem "take16" 16328 16) (frame-theorem "move16" 15944 16) (frame-theorem "move24" 15944 24) (frame-theorem "alu16" 16008 16) (frame-theorem "narrow8" 16072 8) (frame-theorem "given8" 16392 8)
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
		(define (row-hyps o)
			(append (list '(has "blb_has P") keeps-All '(links "Q → yw_links P L") '(alone "Q → yw_alone L") '(refuses "lc_refuses Exit") '(sh "is_set Tr") (list 'la all-text) '(b "Q → yb_bits u40 A"))
				(append (filter (λ (h) (not (eq? (car h) 'tn))) (append start-hyps short-hyps))
					(cons (list 'it (cat "Q → " item)) (append (if (wide? o) '() '((e1 "Q → V1 = natv NW"))) (list '(e3 "Q → V3 = natv NY") '(e4 "Q → V4 = natv NA") '(e5 "Q → V5 = natv NB") (list 'nm (cat "Q → " names-text))))))))
		(define ran-classes '(P L Exit All Ends Tr A In Stop C Z U J H End Source D K B X0 I NW NY NA NB V0 V1 V2 V3 V4 V5 V6 V7 V8))
		(define goal to-All)
		(define (at block args m) (cat "pair bln_" block " (pair " args " (pair " m " Tr))"))
		(define one "(yp_1 A)")
		(define freed "(rl_freed R)")
		(define D0 "(sx_arg1 (rl_head_of R))")
		(define (behind g x) (cat "(list_append " g " " x ")"))
		(define (word-of-row m k) (cat "(yw_get " m " (pAdd A " (nr k) "))"))
		(define nameY '(Lsyl (Lsyl anl anl) nm)) (define nameA '(Lsyl (Lsyl anl (Lsyl anr anl)) nm)) (define nameB '(Lsyl (Lsyl anr (Lsyl anr anl)) nm))

		# --A call: what is so of the block and of the procedure that it calls
		(define (spec . xs) xs)
		(define (at-spec k) (λ (s) (list-ref s k)))
		(define tag-of (at-spec 0)) (define args-of (at-spec 1)) # of the block
		(define proc-of (at-spec 2)) (define offset-of (at-spec 3)) # the procedure, and its frame
		(define puts-of (at-spec 4)) # the words that the block puts behind the return address: each as it is, its value, and the hypothesis on it or #false
		(define back-of (at-spec 5)) (define bargs-of (at-spec 6)) # where it returns to
		(define code-of (at-spec 7)) (define regs-of (at-spec 8)) # there, from the code G, the registers R and the register X here
		(define rooms-of (at-spec 9))
		(define called-of (at-spec 10)) (define walked-of (at-spec 11)) (define eqs-of (at-spec 12)) # the arguments by the contract and by the walk, and why they are the same
		(define held-of (at-spec 13)) # the words of the row in the arena that the block reads: each by its offset and its value, for the hypotheses kw1, kw2
		(define own-of (at-spec 14)) # the contract's own hypotheses
		(define (given? s) (equal? (proc-of s) "given"))
		(define (operand-of s) (cond ((equal? (proc-of s) "move") "NA") ((equal? (proc-of s) "alu") "NB") (else #false)))
		(define (stays-at s) (+ 8 (offset-of s)))
		(define (size-of s) (+ 8 (* 8 (length (puts-of s)))))
		(define (take? s) (equal? (proc-of s) "take"))
		(define (stays? s) (not (or (given? s) (equal? (proc-of s) "narrow")))) # the contract says that the 2 words behind the return address stay
		(define (with-x? s) (not (or (given? s) (take? s))))
		(define (word-eq k n) (list (cat (word-in k) " = natv " n) (sym "y" (dec k))))
		# the blocks of the row behind its 1st one, by their numbers
		(define (tags-of o)
			(define skip (+ (string-length "sink__") (string-length (car o))))
			(define r (or (assq (sym "sink_" (car o)) rows) (error "loop-sum: no row of " (car o))))
			(map (λ (b) (let ((b (symbol->string b))) (substring b skip (string-length b)))) (append (cadr r) (caddr r))))
		(define (last-of xs) (if (null? (cdr xs)) (car xs) (last-of (cdr xs))))
		# the values: the register X, and the octet W0 of the width, which the 1st block has from its argument
		(define (value-x x w) (cat "(natv " x ")")) (define (value-w x w) w)
		(define first-w "(yw_lshr u40 u8 X1)")
		(define (w-of s) (if (take? s) first-w "W0"))
		(define (specs o)
			(define op (literal (list-ref o 2))) (define g (literal (list-ref o 3)))
			(define tags (tags-of o)) (define (tag k) (list-ref tags k))
			(define (word k) (word-of-row "M" k))
			(define (is-held k v h) (list (cat (word k) " = " (v "X" "W0")) h))
			# the block K of the row with each procedure; AT is the word with X
			(define (taking k args puts)
				(spec (tag k) args "take" 16328 puts (tag (+ k 1)) (λ (g r x) (cat "(rl_2 A (natv " x "))")) (λ (g r x) (behind g (cat "(rl_take_spill " r ")"))) (λ (r) (cat "(rl_freed " r ")"))
					'(("pos" 8 "End" room "lc_room_take") ("change" 24 "H" rm "lc_rows_take")) one one '() '() '(room rm ba tv)))
			(define (moving k puts held)
				(spec (tag k) "(rl_2 A (natv X))" "move" 15944 puts (tag (+ k 1)) (λ (g r x) one) (λ (g r x) (behind g (cat "(bl_mov (sx_arg1 " r ") " x " NA sx_Nil)"))) (λ (r) r)
					'(("pos" 10 "End" room "lc_room_move")) "(rl_3 A (natv X) (natv NA))" (cat "(rl_3 A (natv X) " (word-in 32) ")") (list (word-eq 32 "NA")) held (list 'room 'xr nameA 'lo 'ba 'tv)))
			(define (adding k puts held at h)
				(spec (tag k) one "alu" 16008 puts (tag (+ k 1)) (λ (g r x) one) (λ (g0 r x) (behind g0 (cat "(bl_alu (sx_arg1 " r ") " op " " g " " x " NB sx_Nil)"))) (λ (r) r)
					'(("pos" 18 "End" room "lc_room_alu")) (cat "(yp_4 A (natv X) (natv NB) (natv " g "))") (cat "(yp_4 A " (word at) " " (word-in 40) " " (nr (list-ref o 3)) ")")
					(list (is-held at value-x h) (word-eq 40 "NB") (list (cat (nr (list-ref o 3)) " = natv " g) 'gq)) held (list 'room 'xr nameB 'lo 'ba 'tv 'gn)))
			(define (narrowing k at h)
				(spec (tag k) one "narrow" 16072 '() (tag (+ k 1)) (λ (g r x) one) (λ (g r x) (behind g (cat "(bl_mask NW " x " sx_Nil)"))) (λ (r) r)
					'(("pos" 12 "End" room "lc_room_narrow")) "(rl_3 A (natv X) (natv NW))" (cat "(rl_3 A " (word at) " " (word-in 8) ")") (list (is-held at value-x h) (word-eq 8 "NW")) (list (list at value-x)) '(room xr wl ba tv)))
			(define (giving k width walked is held small)
				(spec (tag k) one "given" 16392 '() (tag (+ k 1)) (λ (g r x) one) (λ (g r x) g) (λ (r) (cat "(bl_take " r " NY)"))
					'(("change" 24 "H" rm "lc_rows_given")) (cat "(rl_3 A (natv NY) " width ")") (cat "(rl_3 A " (word-in 24) " " walked ")") (list (word-eq 24 "NY") is) held (list 'rm nameY small 'ba 're)))
			(if (wide? o)
				(list
					(taking 0 "(rl_2 X1 A)" (list (list first-w value-w #false)))
					(moving 1 (list (list (word 16336) value-w 'kw1) (list "(natv X)" value-x #false)) (list (list 16336 value-w)))
					(adding 2 (list (list (word 15952) value-w 'kw1)) (list (list 15952 value-w) (list 15960 value-x)) 15960 'kw2)
					(giving 3 "W0" (word 16016) (is-held 16016 value-w 'kw1) (list (list 16016 value-w)) 'wb))
				(list
					(taking 0 "(rl_3 X1 A X3)" '())
					(moving 1 (list (list "(natv X)" value-x #false)) '())
					(adding 2 (list (list (word 15952) value-x 'kw1)) (list (list 15952 value-x)) 15952 'kw1)
					(narrowing 3 16016 'kw1)
					(giving 4 "(natv NW)" (word-in 8) (word-eq 8 "NW") '() 'ws))))
		(define (frame-name s) (cat (proc-of s) "_frame"))
		(define (x-of s) (if (take? s) D0 "X"))
		(define (regs-at s r) (if (given? s) (cat "(rl_freed " r ")") r))
		# the block B of the row in M
		(define (block-at name b args m) (at (cat "sink_" name "_" b) args m))
		(define (conj xs) (if (null? (cdr xs)) (car xs) (cat "(" (car xs) " ∧ " (conj (cdr xs)) ")")))
		(define (numbered xs) (zip cons (iota 1 1 (+ 1 (length xs))) xs))
		(define (stay-of s i) (+ (stays-at s) (* 8 (- i 1)))) # the offset of the word I, from 1
		# from Q, behind the call, at the memory M
		(define (goes-on name s m q g t r x w)
			(define r2 (ran m ((code-of s) g r x) t ((regs-of s) r)))
			(define stays (map (λ (p) (cat (word-of-row m (stay-of s (car p))) " = " ((list-ref p 2) x w))) (numbered (puts-of s))))
			(cat q " ∧ (" (known m) " ∧ (" (if (null? stays) r2 (cat "(" r2 " ∧ " (conj stays) ")")) " ∧ " (block-at name (back-of s) ((bargs-of s) g r x) m) " ∈ All))"))
		(define (held-name i) (sym "kw" (dec i)))
		(define (small-w? s) (memq 'wb (own-of s)))
		(define (own-hyps s)
			(append (if (with-x? s) '((xr "Q → abl_num X")) '()) (append (map (λ (h) (list (held-name (car h)) (cat "Q → " (word-of-row "M" (cadr h)) " = " ((list-ref h 2) "X" "W0")))) (numbered (held-of s)))
				(if (small-w? s) '((wb "Q → pNat W0 ∧ paLT W0 u100")) '()))))
		(define (at-block s)
			(list '(tn "pNat T ∧ ¬ paLT #4096 T") '(su "is_set M") '(m "Q → yi_memory M") (list 's (cat "Q → yv_state M A" run-text)) (list 'rn (cat "Q → " (ran "M" "G" "T" (regs-at s "R"))))))
		(define (end-hyps name s)
			(append (if (given? s) '() '((tv "pAdd T #16 = V")))
				(list (list 'to (cat (goes-on name s "n9" "Q" "G" (if (given? s) "T" "V") "R" (x-of s) (w-of s)) " → " (block-at name (back-of s) ((bargs-of s) "G" "R" (x-of s)) "n9") " ∈ " goal)))))
		(define (with-w? s) (and (not (take? s)) (pair? (filter (λ (v) (eq? v value-w)) (append (map cadr (puts-of s)) (map cadr (held-of s)))))))
		(define (classes-with s more) (append ran-classes (append more (append (if (with-x? s) '(X) '()) (append (if (with-w? s) '(W0) '()) (append (if (given? s) '() '(V)) '(R G T M class)))))))
		(define (iands xs) (if (null? (cdr xs)) (car xs) (list 'iand (car xs) (iands (cdr xs)))))
		# the parts of a conjunction of N
		(define (projections n)
			(define (down i) (if (= i 1) 'anr (of 'anr (down (- i 1)))))
			(map (λ (i) (cond ((= i (- n 1)) (down i)) ((= i 0) 'anl) (else (of 'anl (down i))))) (iota 0 1 n)))
		(define (theorem-at name s t) (sym "lc_" name "_" (tag-of s) t))
		(define lasts (map (λ (o) (cat (car o) "_" (last-of (tags-of o)))) sums)) # layer 1 says nothing of its own there
		(define (known-at name b args m)
			(list (cat all-text " → " (block-at name b args m) " ∈ All → yi_memory " m " ∧ (yv_state " m " A" run-text " ∧ " (if (find (λ (x) (equal? x (cat name "_" b))) lasts) "yb_bits u40 A)" (cat "(yv_at_sink_" name "_" b " " m " A" run-text " ∧ yb_bits u40 A))")))))
		(define (known-by name b m-set) (let ((n (sym "sink_" name "_" b))) (ilist '!! (sym "lk_" (symbol->string n)) (append (sets (variables-of (block-of n))) (list m-set 'sh)))))

		# where the call is, in the memory N behind the writes to the frame
		(define (call-theorem o s)
			(define name (car o))
			(define frame (frame-name s))
			(define BL (cat "sink_" name "_" (back-of s)))
			(define bargs ((bargs-of s) "G" "R" (x-of s)))
			(define back (at BL bargs "n9"))
			(define puts (numbered (puts-of s)))
			(define (tag k i) (sym k (dec i)))
			(define (there m i) (cat "(yw_get " m " (pAdd A " (nr (stay-of s i)) "))"))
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
						(append (list '(Q wff) (cons 'N (classes-with s (if (and (take? s) (wide? o)) '(X1) '()))) (append '(bound) (append walk-bounds '(set)))) (append (row-hyps o) (append (own-hyps s) (append (at-block s)
							(append (list '(si "is_set N") '(mn "Q → yi_memory N") (list 'sn (cat "Q → yv_state N A" run-text)) (list 'sm (cat "Q → ya_same_but M N (union_class (ym_window (pAdd A blf_" frame ") " (nr (size-of s)) ") empty_class)")) (list 'wf (cat "Q → " (conj (cons word-hyp (map (λ (p) (cat "ya_word N (pAdd A " (nr (stay-of s (car p))) ") u8 " (cadr p))) puts))))))
								(append (map (λ (x) (list (list-ref x 3) (cat "Q → ¬ paLT " (list-ref x 2) " (pAdd " (f "N" (car x)) " " (nr (cadr x)) ")"))) (rooms-of s))
									(end-hyps name s)))))))
						(cat "Q → " walked " ∈ " goal)
						'(nb "Q → pNat A" (yz_nat b)) '(ar "Q → ya_area N A blc_size_arena" (lw_arena sn b)) (list 'al (cat "Q → " front) '(Lsyl (!! lc_ran_front c9 d9 p l k) rn)))
					(append
						(map (λ (k) (list (sym "y" (dec k)) (cat "Q → " (car (word-of k))) (list 'mEqTrd (list (sym "lc_later_" (dec k)) 'nb 'it 'al) (sym "e" (dec (quotient k 8)))))) (filter word-of '(8 24 32 40)))
						(append
							(list (list 'rN (cat "Q → " (ran "N" "G" "T" r)) (append '(!! lc_ran_frames p a t x k v g e f r j n i l u q y z o x1 x2 x3 x4 c d m b s dn do k0 li tn rn mn sm) (list (of (sym "lc_in_frames_" (proc-of s) (dec (size-of s))) 'nb))))
								(list 'rg (cat "Q → rl_regs N A " r) '(Lsyl (Lsyl (Lsyl anl anl) (!! lc_ran_is c9 d9)) rN)) (list 'rt (cat "Q → " word-hyp) (if (null? puts) 'wf '(Lsyl anl wf)))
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
										(if (given? s) (cons (list 're (cat freed " = " freed) 'mEqId) (if (wide? o) '() '((wa "pNat (natv NW) ∧ ¬ paLT #64 (natv NW) → paLT (natv NW) #256" lc_width_low) (wn "sx_isNat NW → pNat (natv NW)" natvNat) (ws "Q → pNat (natv NW) ∧ paLT (natv NW) u100" (by taut nm wn wa))))) '())
										(append
											(if (equal? (proc-of s) "narrow") (list '(wa "pNat (natv NW) ∧ ¬ paLT #64 (natv NW) → paLT (natv NW) #18446744073709551616" lc_width_word) '(wn "sx_isNat NW → pNat (natv NW)" natvNat) '(wl "Q → sx_isNat NW ∧ paLT (natv NW) u10000000000000000" (by taut nm wn wa))) '())
											(append
												(if (stays? s)
													(let ((r2 (ran "n9" ((code-of s) "G" "R" (x-of s)) "V" ((regs-of s) "R"))) (ran-there (path 'anl 'anl 'anr 'anr)))
														(define (word-steps p)
															(define i (car p)) (define w (cadr p)) (define at (cat "(pAdd A " (nr (stay-of s i)) ")")) (define by (list-ref p 3))
															(list (list (tag "pg" i) (cat "yi_memory N ∧ ya_area N " at " u8 → ya_word N " at " u8 " w " → " (there "N" i) " = " w) 'yp_get) (list (tag "par" i) (cat "Q → ya_area N " at " u8") (field-area (stay-of s i) 'ar 'nb))
																(list (tag "pw" i) (cat "Q → " (there "N" i) " = " w) (list 'by 'taut (tag "pg" i) (tag "par" i) 'mn 'wf)) (list (tag "pz" i) (cat "Q → " (there "N" i) " = " ((list-ref p 2) (x-of s) (w-of s))) (if by (list 'mEqTrd (tag "pw" i) by) (tag "pw" i)))))
														(define (stay-step p) (list 'mEqTrd (path (if (= (car p) 1) 'anl 'anr) 'anr 'anl 'anr 'anr) (list 'yz_lift (tag "pz" (car p)))))
														(append (foldr (λ (p r) (append (word-steps p) r)) '() puts)
															(list (list 'to2 (cat "Q ∧ (" (known "n9") " ∧ ((" r2 " ∧ " (conj (map (λ (i) (cat (there "n9" i) " = " (there "N" i))) '(1 2))) ") ∧ " back " ∈ All)) → " back " ∈ " goal)
																(of 'to (list 'iand 'anl (list 'iand (path 'anl 'anr) (list 'iand (if (null? puts) ran-there (list 'iand ran-there (iands (map stay-step puts)))) (path 'anr 'anr 'anr)))))))))
													'())
												(append
													(list (list 'ca (cat "Q → " called " ∈ " goal)
														(ilist '!! (sym "lc_calls_" (proc-of s))
															(append bounds (append (if operand '(z1 z2 z3 z4 z5 z6 c d) '()) (append '(x8 n9 c9 d9 mn b sn dn do k0 li tn has keeps links alone si sh) (append (own-of s) (list 'lk (if (stays? s) 'to2 'to) 'rN))))))))
													(if (null? eqs) '(ca)
														(list (list 'es (cat (conj (map car eqs)) " → " walked " = " called) (if (null? (cdr eqs)) '(by congr) (ilist 'by 'congr (projections (length eqs)))))
															(list 'eq (cat "Q → " called " ∈ " goal " → " walked " ∈ " goal) (of 'xElL (list 'opsSym (of 'es (iands (map cadr eqs)))))) '(by taut eq ca))))))))))))))

		# what the 1st block gets beside the arena, and what is so there
		(define (first-vars o) (if (wide? o) '(X1) '(X1 X3)))
		(define (first-known o m)
			(list 'kn (cat "Q → yi_memory " m " ∧ (yv_state " m " A" run-text " ∧ (yv_at_sink_" (car o) "_" (car (tags-of o)) " " m " A" run-text " ∧ (yb_bits u40 X1 ∧ " (if (wide? o) "yb_bits u40 A" "(yb_bits u40 A ∧ yb_bits u40 X3)") ")))")))
		# from the block to where its call returns to
		(define (block-theorem o s)
			(define name (car o)) (define tag (tag-of s))
			(define first? (take? s))
			(define refuses? (and first? (not (wide? o)))) # the width that isn't the one of the operands
			(define moves? (equal? (proc-of s) "move"))
			(define by (if refuses? '(Lsyl anl (Lsyl anl anl)) '(Lsyl anl anl)))
			(define count (length (parameters-of (block-of (sym (proc-of s))))))
			(define bits (if (= count 1) (list (path 'anr 'anr 'anr 'anr)) (map (λ (p) (path p 'anr 'anr 'anr 'anr)) (projections count))))
			(define here (at (cat "sink_" name "_" tag) (args-of s) "M"))
			(define hyps (append (row-hyps o) (append (own-hyps s) (at-block s))))
			(define (by-q h) (lift-by by h))
			(define (room x) (ilist (sym (list-ref x 4)) (path 'anl 'anr 'anl) (append bits (list (path 'anl 'anr) (path 'anl 'anr 'anr) (path 'anl 'anr 'anr 'anr)))))
			(define exit
				(ilist '!! (theorem-at name s "_call")
					(append walk-bounds
						(append (map by-q hyps)
							(append (list 'set_is_set (path 'anl 'anr 'anl) (path 'anl 'anr) (path 'anl 'anr 'anr 'anl) (path 'anr 'anr 'anr 'anl))
								(append (map room (rooms-of s)) (map by-q (end-hyps name s))))))))
			(define own (list (if first? (first-known o "M") (list 'inn (cat "Q → " here " ∈ All")))))
			(define layer (if first? '() (list (append (cons 'ky (known-at name tag (args-of s) "M")) (list (known-by name tag 'su))))))
			(apply lemma
				(append
					(list (theorem-at name s "") 'local (append (list '(Q wff) (classes-with s (if first? (first-vars o) '())) (append '(bound m9) (append walk-bounds '(set)))) (append hyps (append own (end-hyps name s)))) (cat "Q → " here " ∈ " goal))
					(append layer
						(append
							(if moves?
								(list '(xb "Q → yb_bits u40 (natv X)" (Lsyl lc_num_word xr)) (list 'kn (cat "Q → yi_memory M ∧ (yv_state M A" run-text " ∧ (yv_at_sink_" name "_" tag " M A" run-text " ∧ (yb_bits u40 A ∧ yb_bits u40 (natv X))))") '(by taut ky la inn xb)))
								'())
							(list
								(append (list '!! (sym "yu_sink_" name "_" tag) 'm9 'has 'keeps 'links '(La1i (iani su sh)) (if (or first? moves?) 'kn '(Lsyl (ax_mp la ky) inn)) exit)
									(if refuses? (list '(lw_refused has keeps (Lsyl links (Lsyl anl anl)) refuses (La1i (iani su sh)) (iand (Lsyl m (Lsyl anl anl)) anr))) '()))))))))
		(define (last-theorem o)
			(define name (car o)) (define tag (last-of (tags-of o)))
			(define here (at (cat "sink_" name "_" tag) one "M")) (define next (at "next" one "M"))
			(lemma (sym "lc_" name "_" tag) 'local
				(list '(Q wff) '(P L Exit All Ends Tr A In Stop C Z U J H End Source M class) '(bound m9 set) '(has "blb_has P") keeps-All '(links "Q → yw_links P L") '(sh "is_set Tr") (list 'la all-text) '(su "is_set M")
					(list 'inn (cat "Q → " here " ∈ All")) (list 'to (cat "Q ∧ " next " ∈ All → " next " ∈ " goal)))
				(cat "Q → " here " ∈ " goal)
				(append (cons 'ky (known-at name tag one "M")) (list (known-by name tag 'su)))
				(list 'n1 (cat "(Q ∧ (yv_state M A" run-text " ∧ yb_bits u40 A)) ∧ " next " ∈ All → " next " ∈ " goal) '(Lsyl to (iand (Lsyl anl anl) anr)))
				(list 'n2 (cat "Q ∧ (yv_state M A" run-text " ∧ yb_bits u40 A) → " next " ∈ " goal) '(Lsyl (ob_to_if ym_pair_set) (exp n1)))
				(list '!! (sym "yu_sink_" name "_" tag) 'm9 'has 'keeps 'links '(La1i (iani su sh)) '(Lsyl (ax_mp la ky) inn) 'n2)))

		# --The blocks 1 after the other
		(define memories '("m1" "m2" "m3" "m4" "m5"))
		(define (memories-of o) (let loop ((xs memories) (n (length (specs o)))) (if (= n 0) '() (cons (car xs) (loop (cdr xs) (- n 1))))))
		(define (tail-bounds o) (append (map sym (memories-of o)) (cons 'm9 walk-bounds)))
		# the bound of the code behind the walk: each call but the last one adds 1 piece
		(define (tail-most o) (nr (* 16 (- (length (specs o)) 1))))
		# the registers that the call K gets, from 1, and the code behind the first K calls
		(define (tail-regs ss k) (if (or (= k 1) (= k (length ss))) "R" freed))
		(define (tail-code ss k) (if (= k 0) "sx_Nil" ((code-of (list-ref ss (- k 1))) (tail-code ss (- k 1)) (tail-regs ss k) D0)))
		(define (tail-theorem o)
			(define name (car o)) (define ss (specs o)) (define n (length ss)) (define tags (tags-of o))
			(define (most k) (if (= k 0) "mz" (nr (* 16 (min k (- n 1))))))
			(define (context k) (if (= k 0) "Q" (cat "(" (goes-on name (list-ref ss (- k 1)) (list-ref memories (- k 1)) (context (- k 1)) (tail-code ss (- k 1)) (most k) (tail-regs ss k) D0 first-w) ")")))
			(define (up k) (if (= k 1) 'anl (of (up (- k 1)) 'anl)))
			(define last-memory (list-ref memories (- n 1)))
			(define first-args (if (wide? o) "(rl_2 X1 A)" "(rl_3 X1 A X3)"))
			# at the block behind K calls, in the context K
			(define (step k)
				(define s (list-ref ss k))
				(define first? (= k 0))
				(define before (if first? '() (puts-of (list-ref ss (- k 1)))))
				# the word I of the HELD ones, of those that the block before put
				(define (held i)
					(define offset (car (list-ref (held-of s) (- i 1))))
					(define from (list-ref ss (- k 1)))
					(define j (car (find (λ (p) (= offset (stay-of from (car p)))) (numbered before))))
					(path (list-ref (if (= (length before) 1) '(Lid) (projections (length before))) (- j 1)) 'anr 'anl 'anr 'anr))
				(define (said h)
					(case (car h)
						((tn) (list 'iani (bkM-nat (* 16 k)) (not-below 4096 (* 16 k)))) ((tv) (bkM-add (* 16 k) 16)) ((to) (sym "s" (dec (+ k 1))))
						(else
							(if first? (car h)
								(case (car h)
									((su) 'set_is_set) ((m) (path 'anl 'anl 'anr)) ((s) (path 'anr 'anl 'anr)) ((rn) (if (null? before) (path 'anl 'anr 'anr) (path 'anl 'anl 'anr 'anr))) ((kw1) (held 1)) ((kw2) (held 2)) ((inn) (path 'anr 'anr 'anr))
									((xr) (of 'xr (up k))) (else (lift-by (up k) h)))))))
				(define hyps (append (row-hyps o) (append (own-hyps s) (append (at-block s) (cons (if first? '(kn "") '(inn "")) (end-hyps name s))))))
				(define args (cond (first? first-args) ((= k 1) (cat "(rl_2 A (natv " D0 "))")) (else one)))
				(list (sym "s" (dec k)) (cat (context k) " → " (at (cat "sink_" name "_" (tag-of s)) args (if first? "D" (list-ref memories (- k 1)))) " ∈ " goal)
					(ilist '!! (theorem-at name s "") (append (cons 'm9 (map (λ (x) (if (eq? x 'n9) (sym (list-ref memories k)) x)) walk-bounds)) (map said hyps)))))
			(define next (at "next" one last-memory))
			(apply lemma
				(append
					(list (sym "lc_" name "_tail") 'local
						(append (list '(Q wff) (append ran-classes (append (first-vars o) '(R class))) (append '(bound) (append (tail-bounds o) '(set)))) (append (row-hyps o)
							(append (list '(su "is_set D") '(m "Q → yi_memory D") (list 's (cat "Q → yv_state D A" run-text)) (list 'rn (cat "Q → " (ran "D" "sx_Nil" "mz" "R"))) (list 'xr (cat "Q → abl_num " D0)) (first-known o "D"))
								(append (if (wide? o) (list (list 'wb (cat "Q → pNat " first-w " ∧ paLT " first-w " u100"))) '())
									(list (list 'to (cat "Q ∧ (" (known last-memory) " ∧ (" (ran last-memory (tail-code ss n) (tail-most o) "(bl_take R NY)") " ∧ " next " ∈ All)) → " next " ∈ " goal)))))))
						(cat "Q → " (at (cat "sink_" name "_" (car tags)) first-args "D") " ∈ " goal)
						(list (sym "s" (dec n)) (cat (context n) " → " (at (cat "sink_" name "_" (last-of tags)) one last-memory) " ∈ " goal)
							(list '!! (sym "lc_" name "_" (last-of tags)) 'm9 'has 'keeps (of 'links (up n)) 'sh 'la 'set_is_set (path 'anr 'anr 'anr)
								(of 'to (list 'iand (of (up n) 'anl) (list 'iand (path 'anl 'anr 'anl) (list 'iand (path 'anl 'anr 'anr 'anl) 'anr)))))))
					(append (map step (reverse (iota 1 1 n))) (list (caddr (step 0)))))))
		(define (row-of o)
			(append (append (map (λ (s) (call-theorem o s)) (specs o)) (map (λ (s) (block-theorem o s)) (specs o))) (list (last-theorem o) (tail-theorem o))))
		(define F
			(add-decls F
				(foldr append '()
					(map (λ (o) (define (returning s) (define B (cat "sink_" (car o) "_" (back-of s)))
								(if (take? s) (returns-as B "take_frame" "rl_returns_2" "(sxd_from1 (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) mz)))") (returns B (frame-name s))))
							(append (map returning (specs o)) (row-of o)))
						sums))))
		))
