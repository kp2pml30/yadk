# The walk from `first-arm` to `next` for a branch that isn't fused, with what it leaves in the record and in the output: M is the memory in front of it
#
#   lc_arm_low, lc_arm_room    the record is behind the entries and in front of the changes
#   lc_arm_walk                by `first-arm`, the loop `save` and its end to `next`, where `lc_opened` holds
(define-library (backend baseline proof loop-arm-walk)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (backend baseline proof number-proofs) num)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof safe) fact-theorem)
		(only (backend baseline proof states) parameters-of)
		(only (backend baseline proof closed) block-of)
		(only (backend baseline proof regs-calls) not-below in-arena field-at apart)
		(only (backend baseline proof loop-inside) keeps-All)
		(only (backend baseline proof loop-gone) laid-text run-text)
		(only (backend baseline proof loop-sum) goal at hidden)
		(only (backend baseline proof loop-jump) jump-word)
		(only (backend baseline proof loop-opened) cross)
		(prefix (only (backend baseline proof loop-opened) F) backend/baseline/proof/loop-opened:))
	(export F walk-sets next-at opened)
	(begin
		(define F (unit "backend/baseline/proof/loop-arm-walk"))
		(import-unit F backend/baseline/proof/loop-opened:F)
		(define cat string-append)
		(define (f m x) (cat "(yp_field " m " A blf_" x ")"))
		(define (of s p) (list 'Lsyl s p))
		(define (path . ps) (let loop ((ps ps)) (if (null? (cdr ps)) (car ps) (of (car ps) (loop (cdr ps))))))
		(define (state m) (cat "yv_state " m " A" run-text))
		(define T (f "M" "open"))
		(define pM (f "M" "pos"))
		(define ends "(pAdd C (pMul (natv Z) #8))")
		(define walk-sets '(n o q r w e l u v t i b a x j k))
		(define opened "lc_opened M q A H B C Z S (yp_field M A blf_open) G I")
		(define (next-at m) (at "next" "(yp_1 A)" m))

		# --Where the run is: E1 behind `first-arm`, C12 behind the loop, and F1 behind the writes of its end
		(define (save-bits i m) (cat "(" (state m) " ∧ (yv_at_save " m " A" run-text " " i " A mz " T " ∧ (yb_bits u40 " i " ∧ (yb_bits u40 A ∧ (yb_bits u40 mz ∧ yb_bits u40 " T ")))))"))
		(define (save-at i m) (at "save" (cat "(yp_4 " i " A mz " T ")") m))
		(define stored
			(list (cat "ya_word n " pM " u8 " jump-word) (cat "ya_word n (pAdd A blf_pos) u8 (pAdd " pM " u2)") (cat "ya_word n " T " u8 " (f "M" "change")) (cat "ya_word n (pAdd " T " u8) u8 " (f "M" "gen")) (cat "ya_word n (pAdd " T " #16) u8 " (f "M" "scope")) (cat "ya_word n (pAdd " T " #24) u8 " (f "M" "wide"))
				(cat "ya_word n (pAdd " T " #32) u8 mz") (cat "ya_word n (pAdd " T " #40) u8 #37") (cat "ya_word n (pAdd A blf_open) u8 (yw_add u40 " T " #160)") (cat "ya_word n (pAdd " T " #48) u8 (pAdd " pM " u2)") (cat "ya_word n (pAdd " T " #56) u8 mz")))
		(define words (let loop ((ws stored)) (if (null? (cdr ws)) (car ws) (cat "(" (car ws) " ∧ " (loop (cdr ws)) ")"))))
		(define first-writes (cat "(union_class (ym_window (pAdd A blf_open) u8) (union_class (ym_window " T " u40) (union_class (ym_window (pAdd A blf_pos) u8) (union_class (ym_window " pM " u8) empty_class))))"))
		(define E1 (cat "(((Q ∧ ¬ paLT " (f "M" "opens_end") " (yw_add u40 " T " #160)) ∧ (yi_memory n ∧ (ya_same_but M n " first-writes " ∧ " words "))) ∧ " (save-bits "mz" "n") ")"))
		(define C12 (cat "((" E1 " ∧ (yi_memory o ∧ (ya_same_but n o (ym_window (pAdd " T " #64) #96) ∧ lc_saved o A " T " #12))) ∧ " (save-bits "#12" "o") ")"))
		(define last-writes (cat "(union_class (ym_window (pAdd A blf_pos) u8) (union_class (ym_window " (f "o" "pos") " u8) empty_class))"))
		(define F1 (cat "((((" C12 " ∧ ¬ paLT #12 #12) ∧ mz = mz) ∧ (yi_memory q ∧ (ya_same_but o q " last-writes " ∧ (ya_word q " (f "o" "pos") " u8 mz ∧ ya_word q (pAdd A blf_pos) u8 (pAdd " (f "o" "pos") " u4))))) ∧ (" (state "q") " ∧ yb_bits u40 A))"))
		# the word K of `first-arm`, from E1
		(define (word-of k) (let loop ((k k) (p (path 'anr 'anr 'anr 'anl))) (if (= k 0) (of 'anl p) (loop (- k 1) (of 'anr p)))))
		(define last-word (let loop ((k 10) (p (path 'anr 'anr 'anr 'anl))) (if (= k 0) p (loop (- k 1) (of 'anr p)))))
		(define by1 (path 'anl 'anl 'anl)) # Q from E1
		(define to-C12 (path 'anl 'anl 'anl 'anl)) # from F1
		(define to-inv (of 'anl to-C12))
		(define to-E1 (of 'anl to-inv))

		(define F
			(add-decls F
				(list
					(hidden (fact-theorem 'lc_arm_low 'save (parameters-of (block-of 'save)) '() (list '(pNat X4) '(wn (paLT X4 Opens)) (list 'wn (list 'paLT 'Opens_end (list 'pAdd 'X4 (num 160)))))))
					(lemma 'lc_arm_room 'local '((C X U J G H End T class))
						"(((pNat C ∧ pNat X) ∧ (pNat U ∧ pNat J)) ∧ ((pNat G ∧ pNat H) ∧ (pNat End ∧ pNat T))) ∧ (((¬ paLT U (pAdd C X) ∧ ¬ paLT T U) ∧ (¬ paLT J (pAdd T #160) ∧ ¬ paLT G J)) ∧ (¬ paLT H G ∧ ¬ paLT End (pAdd H #64))) → (¬ paLT T C ∧ ¬ paLT T (pAdd C X)) ∧ (¬ paLT H (pAdd T #160) ∧ ¬ paLT End (pAdd T #160))"
						'(iand (iand (by lia :cert ((0 1) (1 1))) (by lia :cert ((0 1) (1 1)))) (iand (by lia :cert ((2 1) (3 1) (4 1))) (by lia :cert ((2 1) (3 1) (4 1) (5 1))))))
					(lemma 'lc_arm_walk 'local
						(append (list '(Q wff) '(P L Exit All Ends Tr A In Stop C Z U J H End Source M K B S R G I class) (append '(bound) (append walk-sets '(set))))
							(list '(has "blb_has P") keeps-All '(links "Q → yw_links P L") '(refuses "lc_refuses Exit") '(sh "is_set Tr") '(su "is_set M")
								(list 'kn (cat "Q → yi_memory M ∧ (" (state "M") " ∧ (yv_at_first_arm M A" run-text " A #132 mz ∧ (yb_bits u40 A ∧ (yb_bits u40 #132 ∧ yb_bits u40 mz))))"))
								'(fi "Q → lc_fit M A In Stop C Z U J H End K B S") (list 'pe (cat "Q → ((pNat I ∧ ¬ paLT I #168) ∧ paLT I #2143297536) ∧ " pM " = pAdd H I")) '(rg "Q → rl_regs M A R") '(gx "Q → pNat G ∧ ¬ paLT G (natv Z)")
								(list 'to (cat "Q ∧ ((yi_memory q ∧ " (state "q") ") ∧ " opened ") → " (next-at "q") " ∈ " goal))))
						(cat "Q → " (at "first_arm" "(rl_3 A #132 mz)" "M") " ∈ " goal)
						# at the start
						'(m "Q → yi_memory M" (Lsyl anl kn)) (list 's (cat "Q → " (state "M")) (path 'anl 'anr 'kn)) (list 'ba "Q → yb_bits u40 A" (path 'anl 'anr 'anr 'anr 'kn)) '(nb "Q → pNat A" (yz_nat ba))
						'(am "Q → ya_area M A #234752" (lw_arena s ba)) '(ce "¬ paLT C (pAdd A blc_size_arena) → ¬ paLT C (pAdd A #234752)" Lid) (list 'pc "Q → yv_piece M A (pAdd A blc_size_arena) ∧ yv_piece M C End" '(Lsyl lc_pieces s)) (list 'ws (cat "Q → " (laid-text "M")) '(lc_laid_where m ba s))
						(list 'st "Q → ll_state M A H B C (natv Z) S" (list 'by 'taut 'fi '(lc_fit M A In Stop C Z U J H End K B S)))
						(list 'n8 "pNat #8" (bkM-nat 8)) '(zm "pNat (natv Z) → pNat #8 → pNat (pMul (natv Z) #8)" pMulNat) '(cz "Q → (pNat A ∧ pNat C) ∧ (pNat (natv Z) ∧ pNat H)" (by taut ws)) '(hl "Q → paLT (yw_get M (pAdd A #12832)) #12" (Lsyl rl_head_low rg))
						# behind `first-arm`
						(list 'mn (cat E1 " → yi_memory n") (path 'anl 'anr 'anl)) (list 's1 (cat E1 " → ya_same_but M n " first-writes) (path 'anl 'anr 'anr 'anl))
						(list 'lw (cat E1 " → pNat " T " ∧ (¬ paLT " T " U ∧ ¬ paLT J (pAdd " T " #160))")
							(list 'lc_arm_low 'mn (path 'anl 'anr 'anr 'anr) (path 'anl 'anr 'anr 'anr 'anr) (path 'anl 'anr 'anr 'anr 'anr 'anr) (path 'anr 'anr 'anr 'anr 'anr 'anr) (path 'anl 'anr) (path 'anl 'anr 'anr)))
						(list 'rm (cat "(((pNat C ∧ pNat (pMul (natv Z) #8)) ∧ (pNat U ∧ pNat J)) ∧ ((pNat " (f "M" "change") " ∧ pNat H) ∧ (pNat End ∧ pNat " T "))) ∧ (((¬ paLT U " ends " ∧ ¬ paLT " T " U) ∧ (¬ paLT J (pAdd " T " #160) ∧ ¬ paLT " (f "M" "change") " J)) ∧ (¬ paLT H " (f "M" "change") " ∧ ¬ paLT End (pAdd H #64))) → (¬ paLT " T " C ∧ ¬ paLT " T " " ends ") ∧ (¬ paLT H (pAdd " T " #160) ∧ ¬ paLT End (pAdd " T " #160))") 'lc_arm_room)
						(list 'w1 (cat E1 " → " (laid-text "M")) (of 'ws by1)) (list 'rr (cat E1 " → (¬ paLT " T " C ∧ ¬ paLT " T " " ends ") ∧ (¬ paLT H (pAdd " T " #160) ∧ ¬ paLT End (pAdd " T " #160))") '(by taut w1 lw n8 zm rm))
						(list 'at (cat E1 " → ya_area M " T " #160") (list 'yv_piece_by (list 'La1i (bkM-nat 160)) (path 'anr 'pc by1) '(Lsyl anl lw) '(Lsyl (Lsyl anl anl) rr) '(Lsyl (Lsyl anr anr) rr)))
						(list 'lo (cat E1 " → (¬ paLT C (pAdd A #234752) ∧ ¬ paLT " T " " ends ") ∧ ¬ paLT H (pAdd " T " #160)") '(by taut w1 rr ce))
						(list 'pl (cat E1 " → (((pNat A ∧ pNat " T ") ∧ (pNat H ∧ pNat " pM ")) ∧ (pNat (pAdd C (pMul (natv Z) u8)) ∧ pNat I)) ∧ ((ya_apart " T " #160 A #234752 ∧ (ya_apart A #234752 " pM " #16 ∧ ya_apart " T " #160 " pM " #16)) ∧ (yw_add u40 " T " #160 = pAdd " T " #160 ∧ (ll_near H (pAdd " pM " u2) ∧ ll_near H (pAdd (pAdd " pM " u2) u4))))")
							(list 'lc_opened_places (of 'm by1) (of 'am by1) (of 'st by1) 'at (of 'cz by1) 'lo (of 'pe by1) (of 'gx by1)))
						(list 'na (cat E1 " → pNat A") (of 'nb by1)) (list 'nt (cat E1 " → pNat " T) '(Lsyl anl lw)) (list 'np (cat E1 " → pNat " pM) '(by taut pl)) (list 'ap (cat E1 " → ya_apart " T " #160 A #234752") '(by taut pl)) (list 'pa (cat E1 " → ya_apart A #234752 " pM " #16") '(by taut pl))
						(list 'an (cat E1 " → ya_area n A #234752") (list 'ya_area_same 's1 (of 'am by1))) (list 'tn (cat E1 " → ya_area n " T " #160") '(ya_area_same s1 at))
						(let* ((t (field-at 'head 'na)) (out (λ (a r) (list 'ya_out_and a r))))
							(list 'hn (cat E1 " → yw_get n (pAdd A #12832) = yw_get M (pAdd A #12832)")
								(list 'rl_get_same (list 'iand (of 'm by1) 'mn) (in-arena t (of 'am by1)) 's1
									(out (apart (field-at 'open 'na) t) (out (cross (list 0 0 64 '(ya_off_here nt)) 160 t 234752 'ap) (out (apart (field-at 'pos 'na) t) (out (cross (list 0 0 8 '(ya_off_here np)) 16 t 234752 '(ya_apart_swap pa)) 'ya_out_none)))))))
						'(hc "yw_get n (pAdd A #12832) = yw_get M (pAdd A #12832) → (paLT (yw_get n (pAdd A #12832)) #12 ↔ paLT (yw_get M (pAdd A #12832)) #12)" (by congr)) (list 'hh (cat E1 " → paLT (yw_get n (pAdd A #12832)) #12") (list 'by 'taut 'hn 'hc 'hl))
						# behind the end of `save`
						(let ((i1 (λ (h) (of h (of by1 to-E1)))) (e1 (λ (h) (of h to-E1))))
							(list 'op (cat F1 " → " opened)
								(append '(!! lc_opened_of e l u v t i b a x j k)
									(append (map i1 '(m am st)) (append (list (e1 'at) (i1 'cz) (e1 'lo) (i1 'pe) (i1 'gx))
										(append (map e1 (list (word-of 0) (word-of 1) (word-of 2) (word-of 3) (word-of 8) (word-of 9) last-word 'mn 's1))
											(list (path 'anl 'anr to-inv) (path 'anl 'anr 'anr to-inv) (path 'anr 'anr 'anr to-inv) (path 'anl 'anr 'anl) (path 'anl 'anr 'anr 'anl) (path 'anl 'anr 'anr 'anr 'anl) (path 'anr 'anr 'anr 'anr 'anl))))))))
						(list 'nx (cat F1 " ∧ (" (state "q") " ∧ yb_bits u40 A) → " (next-at "q") " ∈ " goal) (of 'to (list 'iand (of by1 (of to-E1 'anl)) (list 'iand (list 'iand (path 'anl 'anr 'anl 'anl) (path 'anl 'anr)) '(Lsyl op anl)))))
						(list 'e100 (cat F1 " → " (at "first_arm_100" "(yp_1 A)" "q") " ∈ " goal) (list '!! 'yu_first_arm_100 'w 'has 'keeps (of 'links (of by1 to-E1)) '(La1i (iani set_is_set sh)) (list 'iand (path 'anl 'anr 'anl) 'anr) 'nx))
						(list 'n12 (cat C12 " → ¬ paLT #12 #12") (list 'La1i (not-below 12 12))) '(zz "mz = mz" mEqId) (list 'nz (cat C12 " ∧ ¬ paLT #12 #12 → ¬ ¬ mz = mz") '(by taut zz))
						(list 's12 (cat C12 " → " (save-at "#12" "o") " ∈ " goal)
							(list '!! 'yu_save 'q 'has 'keeps (of 'links (of by1 '(Lsyl anl anl))) '(La1i (iani set_is_set sh)) '(iand (Lsyl (Lsyl anl anr) anl) anr) '(Lsyl (lc_no_case n12) anl) '(Lsyl (lc_no_case n12) anl) 'e100 '(Lsyl (lc_no_case nz) anl)))
						(list 's0 (cat E1 " → " (save-at "mz" "n") " ∈ " goal)
							(list 'Lsyl (list '!! 'lc_save 'r 'o 'i 'j 'k 'has 'keeps (of 'links by1) 'sh 'an 'tn 'ap 'hh 'mn 'set_is_set 's12) '(iand (iand Lid (iand mn (iand rl_same_self (!! lc_saved_none i j)))) anr)))
						(list '!! 'yu_first_arm 'n 'has 'keeps 'links '(La1i (iani su sh)) 'kn
							(list 'lw_refused 'has 'keeps (of 'links by1) 'refuses '(La1i (iani set_is_set sh)) (list 'iand (path 'anl 'anr 'anl) 'anr))
							's0)))))
		))
