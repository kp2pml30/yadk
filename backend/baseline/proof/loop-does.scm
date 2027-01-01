# The calls of a row, by the contracts of their procedures
#
#   lc_ran_WRITES              `lc_ran` behind the writes of a procedure
#   lc_calls_PROC              the call, from the memory in front of it to where it returns to
(define-library (backend baseline proof loop-does)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (model amd64 mem sem) bkM-nat bkM-add bkM-lt)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof regs-calls) field-at not-below)
		(only (backend baseline proof loop-gone) laid-text state-hyps run-text)
		(only (backend baseline proof loop-ran) f pos puts len gone front piece some-piece ran fit code frames nats base at-end start-hyps short-hyps part)
		(prefix (only (backend baseline proof loop-ran) F) backend/baseline/proof/loop-ran:)
		(prefix (only (backend amd64-baseline proof typed) F) backend/amd64-baseline/proof/typed:))
	(export F on-ran lift-by bounds program goes-on back behind-it stays)
	(begin
		(define F (unit "backend/baseline/proof/loop-does"))
		(import-unit F backend/baseline/proof/loop-ran:F)
		(import-unit F backend/amd64-baseline/proof/typed:F)
		(define cat string-append)
		(define (num n) (cat "#" (number->string n)))
		(define (sym . s) (string->symbol (apply cat s)))
		(define (starts? p s) (let loop ((p (string->list p)) (s (string->list s))) (or (null? p) (and (pair? s) (eqv? (car p) (car s)) (loop (cdr p) (cdr s))))))
		(define pM (pos "M"))

		# --Theorems about a row that has got to M
		# the hypothesis H below BY, a proof of Q
		(define (lift-by by h)
			(let ((n (car h)) (t (cadr h)))
				(cond ((starts? "Q → " t) (list 'Lsyl n by)) ((starts? "Q ∧ " t) (list 'Lsyl n (list 'iand (list 'Lsyl by 'anl) 'anr))) (else n))))
		(define (all-by by hs) (map (λ (h) (lift-by by h)) hs))
		(define row (append (state-hyps "M") (append start-hyps short-hyps)))
		(define reached (list (list 'h (cat "Q → " (piece "D" "M" "X0" "S" "G" "I" "E" "T"))) (list 'gl (cat "Q → " code "G")) '(rg "Q → rl_regs M A R")))
		(define bounds '(p a t x k v g e f r j n i l u q y z o x1 x2 x5 x6 x7))
		(define row-facts
			(list
				(list 'ff (cat "Q → (" (fit "M" "S") " ∧ ((" base ") ∧ (pNat " (f "D" "change") " ∧ pNat " (f "M" "change") "))) ∧ (" (at-end "M") ")") '(!! lc_ran_fit p l k m b s dn do k0 li tn h)) (list 'fi (cat "Q → " (fit "M" "S")) '(Lsyl (Lsyl anl anl) ff))
				(part 0) (part 2) (part 3) (part 4) (part 6)
				(list 'bs (cat "Q → " base) '(Lsyl (Lsyl (Lsyl anl anr) anl) ff)) '(nb "Q → pNat A" (Lsyl (Lsyl anl anl) bs)) '(nh "Q → pNat H" (Lsyl anr bs)) (list 'pe (cat "Q → " (at-end "M")) '(Lsyl anr ff))))
		# NAME_at with the label sites S and the end E, and NAME without them
		(define (binders own classes bs sets hyps last) # n9 among CLASSES is a set that Q may have
			(define left (filter (λ (x) (not (eq? x 'n9))) classes))
			(append (list '(Q wff) (append '(D M A In Stop C Z U J H End Source K B X0) (append own (append left '(class))))) (append (if (= (length left) (length classes)) '() '((n9 set)))
				(append (list (append '(bound) (append bs sets))) (append row (append hyps last))))))
		(define (without-sites classes bs hyps) (binders '(G I T R) classes bs '(c9 d9 set) hyps (list (list 'rn (cat "Q → " (ran "M" "G" "T" "R"))))))
		(define (on-ran name classes more hyps goal steps)
			(define bs (append bounds more))
			(list
				(apply lemma (append (list (sym name "_at") 'local (binders '(S G I E T R) classes bs '(set) hyps reached) goal) (append row-facts steps)))
				(lemma (sym name) 'local (without-sites classes bs hyps) goal
					(list 'ru (cat "Q → (rl_regs M A R ∧ " code "G) ∧ ∃ c9 ∃ d9 " (piece "D" "M" "X0" "c9" "G" "I" "d9" "T")) '(Lsyl (!! lc_ran_is c9 d9) rn))
					(list '!! 'lc_ran_open 'c9 'd9 'rn (ilist '!! (sym name "_at") (append bs (append (all-by 'anl (append row hyps)) '(anr (yz_lift (Lsyl (Lsyl anr anl) ru)) (yz_lift (Lsyl (Lsyl anl anl) ru))))))))))
		(define ran-at car)

		# the piece X of at most V1 octets behind G, from `pc`
		(define (grown n x v r)
			(list (list 'nv (cat "pNat " v) (bkM-nat (if (equal? v "mz") 0 16)))
				(list 'nc (cat "Q → (pNat " (f "D" "change") " ∧ pNat " (f "M" "change") ") ∧ pNat " (f n "change")) '(iand (Lsyl (Lsyl (Lsyl anr anr) anl) ff) ca))))
		(define grow '(!! lc_ran_on p l k x y z e v t a g q u x5 x6 o j bs nc (iani (ax_mp tn anl) nv) tv h pc (iand gl gx) rz))
		(define (same-octets x) (list 'sa (cat "Q ∧ ws_isSet l → " (puts x "l") " = " (puts x "sx_noLabel"))))
		(define (short-octets x) (list 'sh (cat "Q → ¬ paLT #16 " (len (puts x "sx_noLabel")))))
		(define (with h proof) (append h (list proof)))
		(define (code-of x) (list 'gx (cat "Q → " code x)))
		(define (counted n) (list 'ca (cat "Q → pNat " (f n "change"))))
		(define more-octets '(tv "pAdd T #16 = V"))
		(define (piece-16 n x) (some-piece "M" n "S" x "E" "#16"))
		(define (behind-it g) (cat "(list_append G " g ")"))

		# --Calls
		(define goal "lc_to P L All Exit Ends")
		(define (back args m) (cat "pair BL (pair " args " (pair " m " Tr))"))
		(define one "(yp_1 A)")
		(define program '((has "blb_has P") (keeps "yk_part P L All All yk_all") (links "Q → yw_links P L") (alone "Q → yw_alone L") (su "is_set M") (sh0 "is_set Tr")))
		# the call returns with ARGS, and there the code is G2 of at most T2 octets and the registers are R2. CALLED is the call
		(define call-classes '(P L Exit All Ends Tr BL V))
		# WORD is the offset of a word in the arena that stays, or 0
		(define (stays word) (cat "yw_get n9 (pAdd A " (num word) ") = yw_get M (pAdd A " (num word) ")"))
		(define (goes-on args g2 t2 r2 word)
			(define r (ran "n9" g2 t2 r2))
			(list (list 'lk (cat "Q ∧ " (back args "n9") " ∈ All → yi_memory n9 ∧ yv_state n9 A" run-text))
				(list 'to (cat "Q ∧ ((yi_memory n9 ∧ yv_state n9 A" run-text ") ∧ (" (if (= word 0) r (cat "(" r " ∧ " (stays word) ")")) " ∧ " (back args "n9") " ∈ All)) → " (back args "n9") " ∈ " goal))))
		(define (call name classes more hyps args g2 t2 r2 word called steps)
			(on-ran (cat "lc_calls_" name) (append (if (equal? t2 "V") call-classes (filter (λ (x) (not (eq? x 'V))) call-classes)) classes) (append more '(x8 n9)) (append program (append hyps (goes-on args g2 t2 r2 word))) (cat "Q → " called " ∈ " goal) steps))
		# from CF, what the contract says of n9, the contract's hypothesis `h` as `ah`. MORE gives steps from CF and the membership;
		# NAME is the theorem that gives `lc_ran` there, with more bound variables and its own hypotheses
		(define by '(Lsyl anl anl))
		# and with KEPT? MORE has the step `kp` for the word that stays
		(define (behind cf args g2 t2 r2 kept? more name sets own)
			(define qc (cat "(Q ∧ " cf ")"))
			(define qz (cat "(" qc " ∧ " (back args "n9") " ∈ All)"))
			(append
				(list (list 'ak (cat qz " → yi_memory n9 ∧ yv_state n9 A" run-text) (list 'Lsyl 'lk (list 'iand by 'anr)))
					(list 'al (cat qz " → " (laid-text "n9")) (list 'lc_laid_where '(Lsyl anl ak) (list 'Lsyl 'b by) '(Lsyl anr ak))) (list 'ac (cat qz " → pNat " (f "n9" "change")) '(by taut al)))
				(append (more qz)
					(list (list 'ar1 (cat qz " → " (ran "n9" g2 t2 r2)) (ilist '!! name (append bounds (append sets (append (all-by by row) (append own (all-by by reached)))))))
						(list 'at1 (cat qz " → " (back args "n9") " ∈ " goal) (list 'Lsyl 'to (list 'iand by (list 'iand 'ak (list 'iand (if kept? '(iand ar1 kp) 'ar1) 'anr)))))
						(list 'ah (cat qc " → " (back args "n9") " ∈ " goal) '(Lsyl (lc_to_if ym_pair_set) (exp at1)))))))
		(define (none qz) '())
		(define mem '(Lsyl anl ak))
		(define (by-q x) (list 'Lsyl x by))
		(define said '(Lsyl anr anl)) # CF below the membership
		(define sets-of '(La1i (iani su sh0)))
		(define no-labels '(sn "ws_isSet sx_noLabel" (ax_mp sx_isLabels_noLabel sx_indSet)))
		(define nil-code (list 'nl0 (cat code "sx_Nil") 'sx_isList_Nil))
		(define places-of
			(list '(pl "Q → rl_places M A (sx_arg1 R)" (by taut rg (rl_regs M A R))) '(sp "Q → sx_isPlaces (sx_arg1 R) ∧ paLT (yp_field M A blf_gen) u1000000000000" (rl_places_ok pl)) nil-code))
		(define (room-of n) (list 'room (cat "Q → ¬ paLT End (pAdd " pM " " (num n) ")")))
		(define (has-room n) (list (list 'nk (cat "pNat " (num n)) (bkM-nat n)) (list 'rm0 (cat "Q → rl_room M A " (num n)) '(lc_room_at fi nk room))))
		(define (returns field) (list 'ba (cat "Q → yp_returns P L M A " field " BL")))
		(define num-of '(xr "Q → abl_num X"))

		# `move` and `alu` write an operand, which may wait for a label. TYPED and BYTES are the types of the code and of its octets
		# WORD is the offset of what the row has in the frame behind the return address
		(define (operand name code-text args room frame ready ret field word classes hyps facts typed bytes gn same waits short)
			(define p "(bl_place (sx_arg1 R) Y)")
			(define lab (cat "sx_head " p " = sym_pLab"))
			(define arg (cat "(sx_arg1 " p ")"))
			(define window (cat "(ll_entry_window C " arg ")"))
			(define told (cat "(lc_told M A H B C (natv Z) S (natv " arg "))"))
			(define head (cat "(sx_arg1 (sx_arg1 " code-text "))"))
			(define kinds (cat "((sx_head " p " = sym_pReg ∨ sx_head " p " = sym_pCell) ∨ sx_head " p " = sym_pConst)"))
			(define (octets l) (puts code-text l))
			(define (split l) (cat (octets l) " = list_append " head " (rl_label_octets " l " " arg ")"))
			(define (cf v k t) (cat "((rl_added M n9 A (rl_called A " (num frame) " " v ") (rl_holes " k " n9) " (num room) " " (octets "sx_noLabel") " ∧ rl_regs n9 A R) ∧ (" lab " → n9 ∈ " t "))"))
			(define called (cat "yp_at bln_" name " " args " M Tr"))
			(define (from-cf s) (list 'Lsyl s (list 'Lsyl 'anl said)))
			(define sets '(z1 z2 z3 z4 z5 z6 c d))
			(define theorem-name (cat "lc_calls_" name))
			(define hyps-of
				(append (list (room-of room) num-of '(yn "Q → sx_isNat Y ∧ paLT (natv Y) #4096") (list 'lo (cat "Q ∧ " lab " → paLT (natv " arg ") (natv Z)")) (returns field) more-octets) hyps))
			(define (contract v u lab-by)
				(list 'lc_called 'keeps
					(append (list '!! (sym "rl_does_" name) 'x8 'n9 'has '(iand links alone) sets-of 'm 'rm0 'rg 'xr 'yn '(La1i sn) v u 'ba) (append gn (list lab-by 'ah)))))
			(define common
				(append places-of (append facts (append (has-room room)
					(list typed (with (code-of code-text) '(by taut ty sp xr yn xs nl0 (abl_num X))) no-labels
						(list 'pt (cat "sx_isPlaces (sx_arg1 R) → sx_isNat Y → sx_isPlace " p) 'bl_placeTy) (list 'pv (cat "sx_isPlace " p " → " kinds " ∨ (" lab " ∧ sx_isNat " arg ")") 'lc_place_kinds)
						(with (short-octets code-text) (list 'Lsyl short '(iand gx (La1i sx_isLabels_noLabel))))
						(list 'fw (cat "Q → rl_frames A " (num frame) " ⊆ " frames)
							(list 'rl_window_in (list 'iani (bkM-nat 712) (bkM-nat frame)) (bkM-add 0 frame) (not-below 712 frame) '(ya_off_here (Lsyl (lc_add_nat nf) nb)))))))))
			(define (in-case tag case steps) (call (cat name tag) (append '(X Y) classes) sets (append hyps-of (list case)) one (behind-it code-text) "V" "R" word called (append common steps)))
			# the procedure writes V and the frames, and V is out of the arena by OUT
			(define (word-stays v k out)
				(define o (octets "sx_noLabel"))
				(define there (cat "(rl_called A " (num frame) " " v ") (rl_holes " k " n9) " (num room) " "))
				(λ (qz) (list (list 'ua (cat "rl_added M n9 A " there o " → rl_adds M n9 A " there (len o) " " o) 'Lid)
					(list 'kp (cat qz " → " (stays word))
						(list 'rl_adds_field (list 'iani (bkM-nat room) (bkM-nat word)) (bkM-add word 8) (not-below 234752 (+ word 8)) (list 'mtbir (list 'ordLtCongR (bkM-add 12672 8)) (not-below word 12680)) (by-q 'm) (by-q 'rm0)
							(list 'rl_called_out (list 'iani (bkM-nat frame) (bkM-nat word)) (bkM-add 15688 frame) (not-below word (+ 15688 frame)) (bkM-add word 8) (not-below 234752 (+ word 8)) (by-q 'nb) out)
							(list 'Lsyl 'ua (from-cf 'anl)))))))
			(append
				(in-case "_plain" (list 'no (cat "Q → ¬ " lab))
					(append
						(list (list 'kd (cat "Q → " kinds) '(by taut pt pv sp yn no))
							(list 'sm (cat kinds " → " code code-text " ∧ (ws_isSet l ∧ ws_isSet sx_noLabel) → " (octets "l") " = " (octets "sx_noLabel")) (list same 'lc_same_nil)) (list 'sq (cat "Q ∧ ws_isSet l → " (octets "l") " = " (octets "sx_noLabel")) '(by taut kd gx sn sm)))
						(append (behind (cf "empty_class" "empty_class" "empty_class") one (behind-it code-text) "V" "R" #true (word-stays "empty_class" "empty_class" 'yz_into_none) 'lc_ran_added_at '()
								(list mem 'ac 'nk (from-cf 'anl) (list 'yz_into_and (by-q 'fw) 'yz_into_none) '(!! lc_no_holes a x7) '(Lsyl sq (iand (Lsyl (Lsyl anl anl) anl) anr)) (by-q 'sh) (by-q 'gx) (from-cf 'anr) 'tv))
							(list (contract 'yz_into_none 'ya_out_none '(lc_no_case no))))))
				(append
					(in-case "_waits" (list 'in (cat "Q → " lab))
						(append
							(list (list 'ln (cat "sx_isPlace " p " ∧ " lab " → sx_isNat " arg) 'lc_lab_nat) (list 'xl (cat "Q → sx_isNat " arg " ∧ paLT (natv " arg ") (natv Z)") '(by taut pt ln sp yn in lo))
								(list 'su0 "ll_state M A H B C (natv Z) S → (is_set S ∧ ll_ground M A H B C (natv Z)) ∧ (ll_near H (yp_field M A blf_pos) ∧ ll_inv M H (yp_field M A blf_pos) C (natv Z) S (natv Z))" 'Lid) '(g0 "Q → ya_area M A blc_size_arena ∧ ll_ground M A H B C (natv Z)" (by taut ar st su0)) (list 'sn1 (cat "Q → ll_near H " pM " → ll_state M A H B C (natv Z) S") '(by taut st))
								(list 'eo (cat "Q → " window " ⊆ rl_outer A ∧ ya_out " window " " pM " " (num room)) '(ll_entry_outer nk m g0 xl))
								(list 'lb (cat "(Q ∧ " lab ") ∧ rl_ready P L M x8 A " (num ready) " " (num frame) " " ret " → yp_at bln_emit_label (rl_3 A (natv " arg ") mz) x8 Tr ∈ yk_until P L rl_label_in Exit (rl_label_post A x8 Tr " window " (ll_last A) " told " sx_noLabel " arg " " ret ")")
									(append '(!! lc_lab z1 z2 z3 z4 z5 z6 x1 x2 x5 x6 x7 has)
										(list (by-q 'links) '(La1i (iani set_is_set sh0)) (by-q 'm) (list 'iani (bkM-nat frame) (bkM-nat ready)) (bkM-add 15688 frame) (not-below 234752 (+ 15688 frame)) (by-q 'g0) (by-q 'sn1) (by-q 'xl) '(La1i abs_lbNo) 'anr)))
								(list 'wa (cat lab " ∧ (" code code-text " ∧ ws_isSet l) → " (split "l")) waits) (list 'wn (cat lab " ∧ (" code code-text " ∧ ws_isSet sx_noLabel) → " (split "sx_noLabel")) waits) '(si "sx_isLabels l → ws_isSet l" sx_indSet)
								(list 'o1 (cat "Q ∧ sx_isLabels l → " (split "l")) '(by taut in wa gx si)) (list 'o2 (cat "Q → " (split "sx_noLabel")) '(by taut in wn gx sn))
								bytes '(nl1 "sx_isList abs_ins sx_Nil" sx_isList_Nil) (list 'ai (cat "Q → sx_isList abs_ins " code-text) '(by taut tb sp xr yn xs nl1 (abl_num X))) (list 'hb (cat lab " ∧ sx_isList abs_ins " code-text " → sx_isList abs_byte " head) (sym "lc_bytes_" name))
								(list 'dl (cat "Q → sx_isList abs_byte " head) '(by taut in hb ai)))
							(append (behind (cf window "(ll_last A)" told) one (behind-it code-text) "V" "R" #true (λ (qz) (cons (list 'bz (cat qz " → n9 ∈ " told) '(by taut in)) ((word-stays window "(ll_last A)" (by-q '(Lsyl anl eo))) qz))) 'lc_ran_told_at '(z1 z2 z3 z4 z5 z6 c d)
									(list mem 'ac 'nk (by-q 'xl) (from-cf 'anl) (by-q 'fw) 'bz (by-q 'o2) '(Lsyl o1 (iand (Lsyl (Lsyl anl anl) anl) anr)) (by-q 'dl) (by-q 'sh) (by-q 'gx) (from-cf 'anr) 'tv))
								(list (contract '(Lsyl anl eo) '(Lsyl anr eo) 'lb)))))
					# both
					(let* ((bs (append bounds (append sets '(x8 n9)))) (ends (goes-on one (behind-it code-text) "V" "R" word))
							(use (λ (tag) (ilist '!! (sym theorem-name tag) (append bs (append '(c9 d9) (append (all-by 'anl (append row (append program hyps-of))) (cons 'anr (append (all-by 'anl ends) '((yz_lift rn)))))))))))
						(list (lemma (sym theorem-name) 'local (without-sites (append call-classes (append '(X Y) classes)) bs (append program (append hyps-of ends))) (cat "Q → " called " ∈ " goal)
							(list 'n1 (cat "Q ∧ ¬ " lab " → " called " ∈ " goal) (use "_plain")) (list 'n2 (cat "Q ∧ " lab " → " called " ∈ " goal) (use "_waits")) '(by taut n1 n2)))))))

		(define two "(sx_Cons (sx_iRaw A) (sx_Cons (sx_iLab X) sx_Nil))")
		(define lab-of "sx_head (bl_place E Y) = sym_pLab")
		(define (bytes-lemma name vars x by)
			(lemma name 'local (list (append vars '(class))) (cat lab-of " ∧ sx_isList abs_ins " x " → sx_isList abs_byte (sx_arg1 (sx_arg1 " x "))") (list 'e (cat lab-of " → " x " = " (cadr by)) (car by)) '(Lsyl lc_head_bytes (iand (Lsyl e anl) anr))))
		(define (low t) (cat "((((pNat A ∧ pNat C) ∧ (pNat Y ∧ pNat U)) ∧ ((pNat J ∧ pNat X) ∧ (pNat H ∧ pNat P))) ∧ (pNat N ∧ pNat Y)) ∧ (((¬ paLT C (pAdd A N) ∧ ¬ paLT U (pAdd C Y)) ∧ (¬ paLT J U ∧ ¬ paLT X J)) ∧ (¬ paLT H X ∧ ¬ paLT P (pAdd H #64))) → ¬ paLT P " t))
		(define F
			(add-decls F
				(append
					(list
						(lemma 'lc_ran_open 'local (list '(Q P wff) '(D M A C U J Z K H B X0 G I T R class) '(bound c d set) (list 'rn (cat "Q → " (ran "M" "G" "T" "R"))) (list 'y (cat "Q ∧ " (piece "D" "M" "X0" "c" "G" "I" "d" "T") " → P")))
							"Q → P"
							(list 'ru (cat "Q → (rl_regs M A R ∧ " code "G) ∧ ∃ c ∃ d " (piece "D" "M" "X0" "c" "G" "I" "d" "T")) '(Lsyl (!! lc_ran_is c d) rn))
							(list 'rw (cat "Q → ∃ c ∃ d " (piece "D" "M" "X0" "c" "G" "I" "d" "T") " → P") '(!! opsElim c (!! opsElim d (exp y)))) '(by taut ru rw))
						(lemma 'lc_low_pos 'local '((A C Y U J X H P N class)) (low "C") '(by lia :cert ((1 1) (2 1) (3 1) (4 1) (5 1))))
						(lemma 'lc_low_arena 'local '((A C P N class)) "((pNat A ∧ pNat N) ∧ (pNat C ∧ pNat P)) ∧ (¬ paLT C (pAdd A N) ∧ ¬ paLT P C) → ¬ paLT P (pAdd A N)" '(by lia :cert ((0 1) (1 1))))
						(lemma 'lc_room_at 'local (list '(Q wff) '(M A In Stop C Z U J H End K B S V class) (list 'fi (cat "Q → " (fit "M" "S"))) '(nz "pNat V") (list 'z0 (cat "Q → ¬ paLT End (pAdd " pM " V)")))
							"Q → rl_room M A V"
							(part 0) (part 1) (part 2) (part 3) (part 6) '(pc "Q → yv_piece M C End" (Lsyl anr pp)) (list 'na "pNat blc_size_arena" (bkM-nat 234752)) (list 'n8 "pNat u8" (bkM-nat 8)) '(ny "pNat (natv Z) → pNat u8 → pNat (pMul (natv Z) u8)" pMulNat)
							(list 'gs (cat "Q → ((((pNat A ∧ pNat C) ∧ (pNat (pMul (natv Z) u8) ∧ pNat U)) ∧ ((pNat J ∧ pNat " (f "M" "change") ") ∧ (pNat H ∧ pNat " pM "))) ∧ (pNat blc_size_arena ∧ pNat (pMul (natv Z) u8))) ∧ (((¬ paLT C (pAdd A blc_size_arena) ∧ ¬ paLT U (pAdd C (pMul (natv Z) u8))) ∧ (¬ paLT J U ∧ ¬ paLT "
								(f "M" "change") " J)) ∧ (¬ paLT H " (f "M" "change") " ∧ ¬ paLT " pM " (pAdd H #64)))") '(by taut w na n8 ny))
							(list 'o1 (cat "Q → ¬ paLT " pM " C") '(Lsyl lc_low_pos gs)) (list 'g2 (cat "Q → ((pNat A ∧ pNat blc_size_arena) ∧ (pNat C ∧ pNat " pM ")) ∧ (¬ paLT C (pAdd A blc_size_arena) ∧ ¬ paLT " pM " C)") '(by taut gs o1)) (list 'o2 (cat "Q → ¬ paLT " pM " (pAdd A blc_size_arena)") '(Lsyl lc_low_arena g2))
							(list 'r1 (cat "Q → ya_area M " pM " V") '(yv_piece_in nz pc (by taut w) o1 z0)) (list 't1 (cat "Q → ya_apart " pM " V A blc_size_arena") '(Lsyl lc_apart_low (by taut w nz na o2)))
							(list 'y (cat "Q → ya_area M A blc_size_arena ∧ (ya_area M " pM " V ∧ ya_apart " pM " V A blc_size_arena)") '(iand ar (iand r1 t1))) '(z "Q → rl_room M A V" y) 'z)
						(lemma 'lc_called 'local '((Q wff) (P L All Exit Ends I B0 A0 M0 H0 class) (keeps "yk_part P L All All yk_all") (ca "Q → yp_at B0 A0 M0 H0 ∈ yk_until P L I Exit (lc_to P L All Exit Ends)")) "Q → yp_at B0 A0 M0 H0 ∈ lc_to P L All Exit Ends"
							'(su2 "yk_until P L I Exit (lc_to P L All Exit Ends) ⊆ lc_to P L All Exit Ends" (ax_mp keeps lc_to_call))
							'(sb "yk_until P L I Exit (lc_to P L All Exit Ends) ⊆ lc_to P L All Exit Ends → yp_at B0 A0 M0 H0 ∈ yk_until P L I Exit (lc_to P L All Exit Ends) → yp_at B0 A0 M0 H0 ∈ lc_to P L All Exit Ends" (yp_sub ym_pair_set))
							'(Lsyl (ax_mp su2 sb) ca))
						(lemma 'lc_no_case 'local '((Q P R S wff) (n "Q → ¬ P")) "(Q ∧ P) ∧ R → S" '(by taut n))
						(lemma 'lc_lab_nat 'local '((P class)) "sx_isPlace P ∧ sx_head P = sym_pLab → sx_isNat (sx_arg1 P)"
							'(v "sx_isPlace P → ((P = sx_pCell ∨ (sx_head P = sym_pReg ∧ sx_isNat (sx_arg1 P))) ∨ (sx_head P = sym_pConst ∧ sx_isNat (sx_arg1 P))) ∨ (sx_head P = sym_pLab ∧ sx_isNat (sx_arg1 P))" sx_isPlaceInv)
							'(c "P = sx_pCell → sx_head P = sx_head sx_pCell" (by congr)) '(h "P = sx_pCell → sx_head P = sym_pCell" (mEqTrd c (La1i sx_headNode))) '(d "sx_head P = sym_pCell → (sx_head P = sym_pLab ↔ sym_pCell = sym_pLab)" Teqeq1) (list 'n "¬ sym_pCell = sym_pLab" (sx-sym-ne 'pCell 'pLab)) '(by taut v h d n))
						(lemma 'lc_place_kinds 'local '((P class)) "sx_isPlace P → ((sx_head P = sym_pReg ∨ sx_head P = sym_pCell) ∨ sx_head P = sym_pConst) ∨ (sx_head P = sym_pLab ∧ sx_isNat (sx_arg1 P))"
							'(v "sx_isPlace P → ((P = sx_pCell ∨ (sx_head P = sym_pReg ∧ sx_isNat (sx_arg1 P))) ∨ (sx_head P = sym_pConst ∧ sx_isNat (sx_arg1 P))) ∨ (sx_head P = sym_pLab ∧ sx_isNat (sx_arg1 P))" sx_isPlaceInv)
							'(c "P = sx_pCell → sx_head P = sx_head sx_pCell" (by congr)) '(h "P = sx_pCell → sx_head P = sym_pCell" (mEqTrd c (La1i sx_headNode))) '(by taut v h))
						(lemma 'lc_head_bytes 'local '((G A X class)) (cat "G = " two " ∧ sx_isList abs_ins G → sx_isList abs_byte (sx_arg1 (sx_arg1 G))")
							(list 'c0 (cat "G = " two " → (sx_isList abs_ins G ↔ sx_isList abs_ins " two ")") 'sx_indCong) (list 'i1 (cat "sx_isList abs_ins " two " → sx_iRaw A ∈ abs_ins ∧ sx_isList abs_ins (sx_Cons (sx_iLab X) sx_Nil)") 'abl_listCons)
							'(i2 "sx_iRaw A ∈ abs_ins → sx_isIns (sx_iRaw A) ∧ (sx_head (sx_iRaw A) = sym_iRaw → sx_isList abs_byte (sx_arg1 (sx_iRaw A)))" abs_insE) '(hr "sx_head (sx_iRaw A) = sym_iRaw" sx_headNode)
							(list 'b1 (cat "G = " two " → sx_arg1 G = sx_arg1 " two) '(by congr)) (list 'a1 (cat "G = " two " → sx_arg1 G = sx_iRaw A") '(mEqTrd b1 (La1i sx_arg1Node)))
							'(b2 "sx_arg1 G = sx_iRaw A → sx_arg1 (sx_arg1 G) = sx_arg1 (sx_iRaw A)" (by congr)) '(b3 "sx_arg1 (sx_arg1 G) = sx_arg1 (sx_iRaw A) → (sx_isList abs_byte (sx_arg1 (sx_arg1 G)) ↔ sx_isList abs_byte (sx_arg1 (sx_iRaw A)))" sx_indCong)
							'(by taut c0 i1 i2 hr a1 b2 b3))
						(bytes-lemma 'lc_bytes_move '(E D Y) "(bl_mov E D Y sx_Nil)" '(rl_mov_pLab "bl_low D (sx_iLab (sx_arg1 (bl_place E Y))) sx_Nil"))
						(bytes-lemma 'lc_bytes_alu '(E O G D Y) "(bl_alu E O G D Y sx_Nil)" '(rl_alu_pLab "bl_ri G D (sx_iLab (sx_arg1 (bl_place E Y))) sx_Nil")))
					# --What was written
					(on-ran "lc_ran_took" '(N V) '()
						(list '(mn "Q → yi_memory N") (counted "N") (list 'rm (cat "Q → ¬ paLT H (pAdd " (f "M" "change") " #24)")) (room-of 8) more-octets '(ev "Q → rl_taken M N A") '(wr "Q → rl_wrote M N A (rl_take_spill R) sx_noLabel") '(rz "Q → rl_regs N A (rl_freed R)"))
						(cat "Q → " (ran "N" (behind-it "(rl_take_spill R)") "V" "(rl_freed R)"))
						(append places-of (append
							(list (list 'n8 "pNat #8 ∧ ¬ paLT #24 #8" (list 'iani (bkM-nat 8) (not-below 24 8))) (list 'nr (cat "Q → ll_near H (pAdd " pM " #8)") '(Lsyl anl (lc_near_behind nh pe (La1i n8))))
								(list 'gg (cat "Q → " (gone "M" "N" "S" "S") " ∧ " (front "M" "N")) '(!! lc_take p a t x k v g e f r j n i l y x1 x2 o fi rm rg ca room nr mn ev))
								'(hd "Q → rl_head_of R ∈ sxt_Slot ∧ rl_slot (rl_first M A) (rl_head_of R)" (rl_first_is (iand m ar) rg)) '(sl "rl_head_of R ∈ sxt_Slot → sx_isNat (sx_arg1 (rl_head_of R)) ∧ sx_isNat (sx_arg2 (rl_head_of R))" rl_slot_nat)
								(list 'ty (cat "sx_isPlaces (sx_arg1 R) → sx_isNat (sx_arg1 (rl_head_of R)) → sx_isNat (sx_arg2 (rl_head_of R)) → " code "sx_Nil → " code "(bl_spill (sx_arg1 R) (sx_arg1 (rl_head_of R)) (sx_arg2 (rl_head_of R)) sx_Nil)") 'bl_spillTy)
								(list 'g1 (cat "Q → " code "(bl_spill (sx_arg1 R) (sx_arg1 (rl_head_of R)) (sx_arg2 (rl_head_of R)) sx_Nil)") '(by taut hd sl ty nl0 sp)) (with (code-of "(rl_take_spill R)") 'g1) no-labels
								(with (same-octets "(rl_take_spill R)") '(Lsyl (lc_same_spill lc_same_nil) (iand (yz_lift g1) (iand anr (La1i sn))))) (with (short-octets "(rl_take_spill R)") '(Lsyl lc_short_spill (iand g1 (La1i sx_isLabels_noLabel))))
								(list 'pc (cat "Q → " (piece-16 "N" "(rl_take_spill R)")) '(!! lc_wrote_piece p l k e u q x t i x7 a o j fi pe (Lsyl anl gg) (Lsyl anr gg) wr sa sh)))
							(with (grown "N" "" "#16" "") grow))))
					(on-ran "lc_ran_added" '(N W Y L X V) '()
						(list '(mn "Q → yi_memory N") (counted "N") '(nl "pNat L") (list 'ad (cat "Q → rl_added M N A W Y L " (puts "X" "sx_noLabel"))) (list 'wf (cat "Q → W ⊆ " frames)) '(r0 "Q → Y ⊆ empty_class") (same-octets "X") (short-octets "X") (code-of "X") '(rz "Q → rl_regs N A R") more-octets)
						(cat "Q → " (ran "N" (behind-it "X") "V" "R"))
						(append (list (list 'pc (cat "Q → " (piece-16 "N" "X")) '(!! lc_added_piece p a t x k v g e f r j n i l u q x7 o fi pe nl ad wf r0 sa sh))) (with (grown "N" "" "#16" "") grow)))
					(list (ran-at (on-ran "lc_ran_told" '(Y X G0 W L V n9) '(z1 z2 z3 z4 z5 z6 c d)
						(list '(mn "Q → yi_memory n9") (counted "n9") '(nl "pNat L") '(xn "Q → sx_isNat X ∧ paLT (natv X) (natv Z)") (list 'ad (cat "Q → rl_added M n9 A (union_class W (ll_entry_window C X)) (rl_holes (ll_last A) n9) L " (puts "Y" "sx_noLabel"))) (list 'wf (cat "Q → W ⊆ " frames)) '(te "Q → n9 ∈ lc_told M A H B C (natv Z) S (natv X)")
							(list 'oe (cat "Q → " (puts "Y" "sx_noLabel") " = list_append G0 (rl_label_octets sx_noLabel X)")) (list 'sa (cat "Q ∧ sx_isLabels l → " (puts "Y" "l") " = list_append G0 (rl_label_octets l X)")) '(dl "Q → sx_isList abs_byte G0") (short-octets "Y") (code-of "Y") '(rz "Q → rl_regs n9 A R") more-octets)
						(cat "Q → " (ran "n9" (behind-it "Y") "V" "R"))
						(append (list (list 'pc (cat "Q → " (piece-16 "n9" "Y")) '(!! lc_told_piece p l k e u q x t i a v g f r j z1 z2 y z3 c d z4 z5 z6 o fi pe nl xn ad wf te oe sa dl sh))) (with (grown "n9" "" "#16" "") grow)))))
					(on-ran "lc_ran_gave" '(N X Y W) '()
						(list (counted "N") (list 'rm (cat "Q → ¬ paLT H (pAdd " (f "M" "change") " #24)")) '(xn "Q → sx_isNat X ∧ paLT (natv X) u1000") '(yn "Q → pNat Y ∧ paLT Y u100") '(ev "Q → rl_given_to M N A (natv X) Y") '(rz "Q → rl_regs N A W"))
						(cat "Q → " (ran "N" "G" "T" "W"))
						(append (list (list 'gg (cat "Q → (" (gone "M" "N" "S" "S") " ∧ " (front "M" "N") ") ∧ " (pos "N") " = " pM) '(!! lc_given p a t x k v g e f r j n i l x1 o fi rm rg ca xn yn ev)) '(ne "Q → pNat H ∧ pNat E" (iand nh (Lsyl (Lsyl (Lsyl anl anl) anl) pe)))
								(list 'pi (cat "Q → " (piece "M" "N" "S" "S" "sx_Nil" "E" "E" "mz")) '(!! lc_piece_none p l k e u q x t ne (Lsyl anr pe) (Lsyl (Lsyl anl anl) gg) (Lsyl (Lsyl anr anl) gg) (Lsyl anr gg))) (list 'pc (cat "Q → " (some-piece "M" "N" "S" "sx_Nil" "E" "mz")) '(!! lc_ended o j p l k u q pi))
								'(tz "pNat T → pAdd T mz = T" (by lia)) '(tv "pAdd T mz = T" (ax_mp (ax_mp tn anl) tz)) (list 'n0 (cat code "sx_Nil") 'sx_isList_Nil) (list 'gx (cat "Q → " code "sx_Nil") '(La1i n0)))
							(append (grown "N" "" "mz" "")
								(list (list 'rw (cat "Q → " (ran "N" "(list_append G sx_Nil)" "T" "W")) grow) (list 'ap (cat code "G → list_append G sx_Nil = G") '(ax_mp sxt_InsSized abs_appNilR)) '(mpbid (Lsyl lc_ran_cg (Lsyl ap gl)) rw)))))
					# --The calls
					(let* ((args "(rl_2 A (natv (sx_arg1 (rl_head_of R))))") (cf "((rl_taken M n9 A ∧ rl_wrote M n9 A (rl_take_spill R) sx_noLabel) ∧ rl_regs n9 A (rl_freed R))"))
						(call "take" '() '()
							(list (room-of 8) (list 'rm (cat "Q → ¬ paLT H (pAdd " (f "M" "change") " #24)")) '(ba "Q → rl_returns_2 P L M A blf_take_frame BL") more-octets)
							args (behind-it "(rl_take_spill R)") "V" "(rl_freed R)" 0 "yp_at bln_take (yp_1 A) M Tr"
							(append (list no-labels (list 'n8 "pNat #8" (bkM-nat 8)) '(cn "Q → rl_can M A #8 #24" (lc_can_wide w pp rm n8 room)))
								(append (behind cf args (behind-it "(rl_take_spill R)") "V" "(rl_freed R)" #false none 'lc_ran_took_at '()
										(list mem 'ac (by-q 'rm) (by-q 'room) 'tv (list 'Lsyl '(Lsyl anl anl) said) (list 'Lsyl '(Lsyl anr anl) said) (list 'Lsyl 'anr said)))
									(list (list 'lc_called 'keeps (list '!! 'rl_does_take 'x8 'n9 'x5 'x6 'x7 'x1 'has '(iand links alone) sets-of 'm 'cn 'rg '(La1i sn) 'ba 'ah)))))))
					(operand "move" "(bl_mov (sx_arg1 R) X Y sx_Nil)" "(rl_3 A (natv X) (natv Y))" 10 256 10 "bln_fetch_87" "blf_move_frame" 15952 '() '() (list (list 'nf "pNat blf_emit_label_frame" (bkM-nat 15688)) '(xs "Q → Q" Lid))
						(list 'ty (cat "sx_isPlaces (sx_arg1 R) → sx_isNat X → sx_isNat Y → " code "sx_Nil → " code "(bl_mov (sx_arg1 R) X Y sx_Nil)") 'bl_movTy)
						'(tb "sx_isPlaces (sx_arg1 R) → sx_isNat X → sx_isNat Y → sx_isList abs_ins sx_Nil → sx_isList abs_ins (bl_mov (sx_arg1 R) X Y sx_Nil)" abl_movIns)
						'() 'lc_same_mov 'lc_waits_mov 'lc_short_mov)
					(operand "alu" "(bl_alu (sx_arg1 R) O1 G1 X Y sx_Nil)" "(yp_4 A (natv X) (natv Y) (natv G1))" 18 192 8 "bln_alu_114" "blf_alu_frame" 16016 '(O1 G1) '((gn "Q → abl_num G1 ∧ (O1 ∈ abs_byte ∧ natv O1 = pAdd (pMul (natv G1) u8) (Tb1 u1))"))
						(list (list 'nf "pNat blf_emit_label_frame" (bkM-nat 15688)) '(be "O1 ∈ abs_byte → sx_isNat O1 ∧ paLT (natv O1) word_mod8" abs_byteE) '(xs "Q → (sx_isNat O1 ∧ O1 ∈ abs_byte) ∧ sx_isNat G1" (by taut gn be (abl_num G1))))
						(list 'ty (cat "sx_isPlaces (sx_arg1 R) → sx_isNat O1 → sx_isNat G1 → sx_isNat X → sx_isNat Y → " code "sx_Nil → " code "(bl_alu (sx_arg1 R) O1 G1 X Y sx_Nil)") 'bl_aluTy)
						'(tb "sx_isPlaces (sx_arg1 R) → sx_isNat O1 → sx_isNat G1 → sx_isNat X → sx_isNat Y → sx_isList abs_ins sx_Nil → O1 ∈ abs_byte → sx_isList abs_ins (bl_alu (sx_arg1 R) O1 G1 X Y sx_Nil)" abl_aluIns)
						'(gn) 'lc_same_alu 'lc_waits_alu 'lc_short_alu)
					(let* ((g "(bl_mask Y X sx_Nil)") (cf (cat "((rl_added M n9 A empty_class empty_class #12 " (puts g "sx_noLabel") " ∧ rl_wrote M n9 A " g " sx_noLabel) ∧ rl_regs n9 A R)")))
						(call "narrow" '(X Y) '() (list (room-of 12) num-of '(yn "Q → sx_isNat Y ∧ paLT (natv Y) u10000000000000000") (returns "blf_narrow_frame") more-octets)
							one (behind-it g) "V" "R" 0 "yp_at bln_narrow (rl_3 A (natv X) (natv Y)) M Tr"
							(append (has-room 12) (append
								(list nil-code no-labels (list 'ty (cat "sx_isNat Y → sx_isNat X → " code "sx_Nil → " code g) 'bl_maskTy) (with (code-of g) '(by taut ty xr yn nl0 (abl_num X)))
									(with (same-octets g) '(Lsyl (lc_same_mask lc_same_nil) (iand (yz_lift gx) (iand anr (La1i sn))))) (with (short-octets g) '(Lsyl lc_short_mask (iand gx (La1i sx_isLabels_noLabel)))))
								(append (behind cf one (behind-it g) "V" "R" #false none 'lc_ran_added_at '()
										(list mem 'ac 'nk (list 'Lsyl '(Lsyl anl anl) said) 'yz_into_none 'yz_into_none (list 'Lsyl 'sa (list 'iand (list 'Lsyl by 'anl) 'anr)) (by-q 'sh) (by-q 'gx) (list 'Lsyl 'anr said) 'tv))
									(list (list 'lc_called 'keeps (list '!! 'rl_does_narrow 'x8 'n9 'has 'links sets-of 'm 'rm0 'rg '(iand xr yn) '(La1i sn) 'ba 'ah))))))))
					(let ((cf "(rl_given_to M n9 A (natv X) Y ∧ rl_regs n9 A (bl_take R0 X))"))
						(call "given" '(X Y R0) '() (list (list 'rm (cat "Q → ¬ paLT H (pAdd " (f "M" "change") " #24)")) '(xn "Q → sx_isNat X ∧ paLT (natv X) u1000") '(yn "Q → pNat Y ∧ paLT Y u100") (returns "blf_given_frame") '(re "rl_freed R0 = R"))
							one "G" "T" "(bl_take R0 X)" 0 "yp_at bln_given (rl_3 A (natv X) Y) M Tr"
							(append (list '(cn "Q → rl_can M A mz #24" (lc_can_at w pp rm)) '(rc "rl_freed R0 = R → (rl_regs M A (rl_freed R0) ↔ rl_regs M A R)" (by congr)) '(rb "Q → rl_regs M A (rl_freed R0)" (by taut re rc rg)))
								(append (behind cf one "G" "T" "(bl_take R0 X)" #false none 'lc_ran_gave_at '() (list 'ac (by-q 'rm) (by-q 'xn) (by-q 'yn) (list 'Lsyl 'anl said) (list 'Lsyl 'anr said)))
									(list (list 'lc_called 'keeps (list '!! 'rl_does_given 'x8 'n9 'x5 'x6 'x7 'x1 'has '(iand links alone) sets-of 'm 'cn 'rb 'xn 'yn 'ba 'ah)))))))
				)))
		))
