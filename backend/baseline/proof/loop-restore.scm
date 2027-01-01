# The loop `restore`: the 12 slots of the record T go to the ring. B is the memory at its start
#
#   lc_restored_step               1 slot more
#   lc_restore_round, lc_restore   a round, and all 12: the run is at `restore` with the index 12
(define-library (backend baseline proof loop-restore)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-add bkM-mul)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof regs-calls) not-below)
		(only (backend baseline proof loop-inside) keeps-All)
		(only (backend baseline proof loop-gone) run-text)
		(only (backend baseline proof loop-sum) goal at)
		(prefix (only (backend baseline proof loop-save) F) backend/baseline/proof/loop-save:)
		(prefix (only (backend baseline proof loop-arm-steps) F) backend/baseline/proof/loop-arm-steps:))
	(export F restore-at restore-facts inv-text ring-window)
	(begin
		(define F (unit "backend/baseline/proof/loop-restore"))
		(import-unit F backend/baseline/proof/loop-save:F)
		(import-unit F backend/baseline/proof/loop-arm-steps:F)
		(define cat string-append)
		(define dec number->string)
		(define (sym . s) (string->symbol (apply cat s)))
		(define (of s p) (list 'Lsyl s p))
		(define (path . ps) (let loop ((ps ps)) (if (null? (cdr ps)) (car ps) (of (car ps) (loop (cdr ps))))))
		(define (slot-at i) (cat "(pAdd (pAdd T #64) (pMul " i " #8))"))
		(define (ring-at i) (cat "(pAdd (pAdd A #12840) (pMul " i " #8))"))
		(define (slot-of m i) (cat "(yw_get " m " " (slot-at i) ")"))
		(define (ring-of m i) (cat "(yw_get " m " " (ring-at i) ")"))
		(define (written x) (cat "(union_class (ym_window " x " #8) empty_class)"))
		(define ring-window "(ym_window (pAdd A #12840) #96)")
		(define word64 "#18446744073709551616")
		(define (one-slot n i) (cat (ring-of n i) " = " (slot-of "B" i)))
		(define (all-slots n k) (cat "∀ i (pNat i ∧ paLT i " k " → " (one-slot n "i") ")"))
		(define (fused-of m) (cat "(yw_get " m " (pAdd T #56))"))
		# what the contract of the slots and of `place!` wants of the record
		(define (small-slot m i) (cat "¬ paLT #65535 " (slot-of m i)))
		(define guards (list (list 'sg (cat "Q → ∀ i (pNat i ∧ paLT i #12 → " (small-slot "B" "i") ")")) (list 'fg (cat "Q → ¬ paLT u1000 " (fused-of "B")))))
		(define (size-of a n) (cat "(pNat " a " ∧ pNat " n ") ∧ paLT (pAdd " a " " n ") " word64))
		(define places (list '(aa "Q → ya_area B A #234752") '(ar "Q → ya_area B T #160") '(ap "Q → ya_apart T #160 A #234752")))
		(define record-nat (list (list 'nz (cat "Q → " (size-of "T" "#160")) '(Lsyl ya_area_size ar)) '(nt "Q → pNat T" (Lsyl (Lsyl anl anl) nz))))
		(define arena-nat (list (list 'az (cat "Q → " (size-of "A" "#234752")) '(Lsyl ya_area_size aa)) '(na "Q → pNat A" (Lsyl (Lsyl anl anl) az))))
		(define (times range) (list 'ya_range_mul (bkM-nat 8) (bkM-mul 0 8) (bkM-mul 11 8) range))
		(define (offsets lo base range) (list 'ya_off_add (bkM-add lo 0) (bkM-add lo 88) (list 'ya_off_add (bkM-add 0 lo) (bkM-add 0 lo) (list 'ya_off_here base) (list 'ya_range_num (bkM-nat lo))) (times range)))
		(define (off-of n base) (list 'ya_off_add (bkM-add 0 n) (bkM-add 0 n) (list 'ya_off_here base) (list 'ya_range_num (bkM-nat n))))
		(define i0 '(i0 "Q → pNat I ∧ paLT I #12"))
		(define (rows-apart p i j) (cat "ya_apart (pAdd " p " (pMul " i " #8)) #8 (pAdd " p " (pMul " j " #8)) #8"))

		(def F lc_restored ((N M A T I class) (dummy i set)) wff
			"∀ i (pNat i ∧ paLT i I → yw_get N (pAdd (pAdd A blf_ring) (pMul i u8)) = yw_get M (pAdd (pAdd T blf_branch_ring) (pMul i u8)))")
		(define F
			(add-decls F
				(list
					(lemma 'lc_eights_low 'local '((P I J class)) "((pNat P ∧ pNat I) ∧ pNat J) ∧ paLT J I → ¬ paLT (pAdd P (pMul I #8)) (pAdd (pAdd P (pMul J #8)) #8)" '(by lia :cert ((0 8))))
					(lemma 'lc_eights_nat 'local '((P I class)) "pNat P ∧ pNat I → pNat (pAdd P (pMul I #8))" '(by lia))
					(lemma 'lc_eights_apart 'local '((P I J class)) (cat "((pNat P ∧ pNat I) ∧ pNat J) ∧ paLT J I → " (rows-apart "P" "I" "J"))
						'(a "((pNat P ∧ pNat I) ∧ pNat J) ∧ paLT J I → ¬ paLT (pAdd P (pMul I #8)) (pAdd (pAdd P (pMul J #8)) #8)" lc_eights_low) '(n1 "pNat P ∧ pNat I → pNat (pAdd P (pMul I #8))" lc_eights_nat) '(n2 "pNat P ∧ pNat J → pNat (pAdd P (pMul J #8))" lc_eights_nat) (list 'n8 "pNat #8" (bkM-nat 8))
						'(z "((pNat P ∧ pNat I) ∧ pNat J) ∧ paLT J I → ((pNat (pAdd P (pMul I #8)) ∧ pNat #8) ∧ (pNat (pAdd P (pMul J #8)) ∧ pNat #8)) ∧ (¬ paLT (pAdd P (pMul J #8)) (pAdd (pAdd P (pMul I #8)) #8) ∨ ¬ paLT (pAdd P (pMul I #8)) (pAdd (pAdd P (pMul J #8)) #8))" (by taut a n1 n2 n8))
						(list 'y (cat "((pNat P ∧ pNat I) ∧ pNat J) ∧ paLT J I → " (rows-apart "P" "I" "J")) 'z) 'y)
					(lemma 'lc_restored_none 'local '((Q wff) (M B A T class) (bound i set)) "Q → lc_restored M B A T mz" '(a "pNat i → ¬ paLT i mz" (by lia)) (list 'b (cat "Q → (pNat i ∧ paLT i mz → " (one-slot "M" "i") ")") '(by taut a))
						(list 'z (cat "Q → " (all-slots "M" "mz")) '(!! iald i b)) '(y "Q → lc_restored M B A T mz" z) 'y)
					# a word of the record stays when the ring is written
					(lemma 'lc_slot_stays 'local
						(append '((Q wff) (B M A T I class)) (append places (list '(mm "Q → yi_memory B ∧ yi_memory M") (list 's (cat "Q → ya_same_but B M " ring-window)) i0)))
						(cat "Q → " (slot-of "M" "I") " = " (slot-of "B" "I"))
						(car record-nat) (cadr record-nat) (car arena-nat) (cadr arena-nat) (list 'sw (cat "Q → ya_same_but B M (union_class " ring-window " empty_class)") '(ya_same_wider (yz_always yp_left) s))
						(list 'xo (cat "Q → ya_off " (slot-at "I") " T #64 #152") (offsets 64 'nt '(Lsyl lc_below_12 i0)))
						(list 'rl_get_same 'mm (list 'ya_area_in (bkM-nat 8) (bkM-add 152 8) (not-below 160 160) 'ar 'xo) 'sw
							(list 'ya_out_and (list 'ya_apart_in (list 'iani (bkM-nat 96) (bkM-nat 8)) (bkM-add 12840 96) (bkM-add 152 8) (not-below 234752 12936) (not-below 160 160) '(ya_apart_swap ap) (off-of 12840 'na) 'xo) 'ya_out_none)))
					(lemma 'lc_fused_stays 'local
						(append '((Q wff) (B M A T class)) (append places (list '(mm "Q → yi_memory B ∧ yi_memory M") (list 's (cat "Q → ya_same_but B M " ring-window)))))
						(cat "Q → " (fused-of "M") " = " (fused-of "B"))
						(car record-nat) (cadr record-nat) (car arena-nat) (cadr arena-nat) (list 'sw (cat "Q → ya_same_but B M (union_class " ring-window " empty_class)") '(ya_same_wider (yz_always yp_left) s))
						(list 'rl_get_same 'mm (list 'ya_area_in (bkM-nat 8) (bkM-add 56 8) (not-below 160 64) 'ar (off-of 56 'nt)) 'sw
							(list 'ya_out_and (list 'ya_apart_in (list 'iani (bkM-nat 96) (bkM-nat 8)) (bkM-add 12840 96) (bkM-add 56 8) (not-below 234752 12936) (not-below 160 64) '(ya_apart_swap ap) (off-of 12840 'na) (off-of 56 'nt)) 'ya_out_none)))
					(let ((low "(Q ∧ (pNat i ∧ paLT i I))"))
						(lemma 'lc_restored_step 'local
							(list '(Q wff) '(N M B A T I K class) '(bound i set) '(na "Q → pNat A") i0 '(ik "Q → pAdd I u1 = K") '(mm "Q → yi_memory M ∧ yi_memory N") '(am "Q → ya_area M A #234752") (list 's (cat "Q → ya_same_but M N " (written (ring-at "I"))))
								(list 'w (cat "Q → " (one-slot "N" "I"))) '(h "Q → lc_restored M B A T I"))
							"Q → lc_restored N B A T K"
							(list 'un (cat "lc_restored M B A T I → " (all-slots "M" "I")) 'Lid) (list 'at (cat "Q → (pNat i ∧ paLT i I → " (one-slot "M" "i") ")") '(Lsyl (!! eal i) (Lsyl un h)))
							'(u "((pNat I ∧ pNat i) ∧ paLT I #12) ∧ paLT i I → paLT i #12" lc_index_12) (list 'i1 (cat low " → pNat i ∧ paLT i #12") '(by taut i0 u)) (list 'np "pNat A → pNat (pAdd A #12840)" '(by lia))
							(list 'p (cat low " → ((pNat (pAdd A #12840) ∧ pNat I) ∧ pNat i) ∧ paLT i I") '(by taut na np i0))
							(list 'st (cat low " → " (ring-of "N" "i") " = " (ring-of "M" "i"))
								(list 'rl_get_same '(yz_lift mm) (list 'ya_area_in (bkM-nat 8) (bkM-add 12928 8) (not-below 234752 12936) '(yz_lift am) (offsets 12840 '(yz_lift na) '(Lsyl lc_below_12 i1))) '(yz_lift s) '(ya_out_and (Lsyl lc_eights_apart p) ya_out_none)))
							(list 'lo (cat low " → " (one-slot "N" "i")) '(mEqTrd st (imp at)))
							(list 'c (cat "i = I → (" (one-slot "N" "i") " ↔ " (one-slot "N" "I") ")") '(by congr)) '(up "((pNat I ∧ pNat i) ∧ pAdd I u1 = K) ∧ paLT i K → ¬ paLT i I → i = I" lc_index_up)
							(list 'al (cat "Q → (pNat i ∧ paLT i K → " (one-slot "N" "i") ")") '(by taut lo c w up i0 ik)) (list 'z (cat "Q → " (all-slots "N" "K")) '(!! iald i al)) '(y "Q → lc_restored N B A T K" z) 'y)))))

		# --The rounds
		(define (state m) (cat "yv_state " m " A" run-text))
		(define (restore-at i m) (at "restore" (cat "(rl_3 " i " A T)") m))
		(define (restore-facts i m) (cat "(" (state m) " ∧ (yv_at_restore " m " A" run-text " " i " A T ∧ (yb_bits u40 " i " ∧ (yb_bits u40 A ∧ yb_bits u40 T))))"))
		(define (inv-text i m) (cat "(yi_memory " m " ∧ (ya_same_but B " m " " ring-window " ∧ lc_restored " m " B A T " i "))"))
		(define (context i m) (cat "((Q ∧ " (inv-text i m) ") ∧ " (restore-facts i m) ")"))
		(define program (list '(has "blb_has P") keeps-All '(links "Q → yw_links P L") '(sh "is_set Tr")))
		(define classes '(P L Exit All Ends Tr A In Stop C Z U J H End Source B T))
		(define C (context "I" "M"))
		(define raw-ring "(pAdd (pAdd A blf_ring) (pMul I u8))")
		(define E (cat "(((" C " ∧ paLT I #12) ∧ (yi_memory n ∧ (ya_same_but M n (union_class (ym_window " raw-ring " u8) empty_class) ∧ ya_word n " raw-ring " u8 " (slot-of "M" "I") "))) ∧ " (restore-facts "(pAdd I u1)" "n") ")"))
		(define F
			(add-decls F
				(list
					(let* ((q '(Lsyl anl anl)) (to-q (path 'anl 'anl 'anl 'anl 'anl)) (in (λ (h) (of h (path 'anl 'anl 'anl)))) (by-q (λ (h) (of h to-q))))
						(apply lemma
							(append
								(list 'lc_restore_round 'local
									(append (list '(Q wff) (append classes '(M I K class)) '(bound n i set)) (append program (append places (append guards (list '(mb "Q → yi_memory B") i0 '(ik "Q → pAdd I u1 = K") '(su "is_set M") (list 'to (cat (context "K" "n") " → " (restore-at "K" "n") " ∈ " goal)))))))
									(cat C " → " (restore-at "I" "M") " ∈ " goal))
								(append arena-nat
									(list
										(list 'am (cat C " → ya_area M A #234752") (list 'ya_area_same (path 'anl 'anr 'anr 'anl) (of 'aa q)))
										(list 'ss (cat C " → " (slot-of "M" "I") " = " (slot-of "B" "I"))
											(list 'lc_slot_stays (of 'aa q) (of 'ar q) (of 'ap q) (list 'iand (of 'mb q) (path 'anl 'anr 'anl)) (path 'anl 'anr 'anr 'anl) (of 'i0 q)))
										(list 'mn (cat E " → yi_memory M ∧ yi_memory n") (list 'iand (in (path 'anl 'anr 'anl)) (path 'anl 'anr 'anl)))
										(list 's0 (cat E " → ya_same_but M n (union_class (ym_window " raw-ring " u8) empty_class)") (path 'anl 'anr 'anr 'anl)) (list 's1 (cat E " → ya_same_but M n " (written (ring-at "I"))) 's0)
										(list 'w0 (cat E " → ya_word n " raw-ring " u8 " (slot-of "M" "I")) (path 'anr 'anr 'anr 'anl)) (list 'w1 (cat E " → ya_word n " (ring-at "I") " #8 " (slot-of "M" "I")) 'w0)
										(list 'ro (cat E " → ya_off " (ring-at "I") " A #12840 #12928") (offsets 12840 (by-q 'na) (list 'Lsyl 'lc_below_12 (by-q 'i0))))
										(list 'an (cat E " → ya_area n " (ring-at "I") " #8") (list 'ya_area_same 's1 (list 'ya_area_in (bkM-nat 8) (bkM-add 12928 8) (not-below 234752 12936) (in 'am) 'ro)))
										(list 'pg (cat "yi_memory n ∧ ya_area n " (ring-at "I") " #8 → ya_word n " (ring-at "I") " #8 " (slot-of "M" "I") " → " (ring-of "n" "I") " = " (slot-of "M" "I")) 'yp_get)
										(list 'gn (cat E " → " (ring-of "n" "I") " = " (slot-of "M" "I")) '(by taut mn an pg w1))
										(list 'w (cat E " → " (one-slot "n" "I")) (list 'mEqTrd 'gn (in 'ss)))
										(list 'rs (cat E " → lc_restored n B A T K") (list '!! 'lc_restored_step 'i (by-q 'na) (by-q 'i0) (by-q 'ik) 'mn (in 'am) 's1 'w (in (path 'anr 'anr 'anr 'anl))))
										(list 'np (cat E " → pNat (pAdd A #12840)") (of (list 'lc_add_nat (bkM-nat 12840)) (by-q 'na)))
										(list 'wi (cat E " → " (written (ring-at "I")) " ⊆ " ring-window)
											(list 'yz_into_and (list 'rl_window_in (list 'iani (bkM-nat 96) (bkM-nat 8)) (bkM-add 88 8) (not-below 96 96) (list 'ya_off_add (bkM-add 0 0) (bkM-add 0 88) '(ya_off_here np) (times (list 'Lsyl 'lc_below_12 (by-q 'i0))))) 'yz_into_none))
										(list 'sB (cat E " → ya_same_but B n " ring-window) (list 'ya_same_wider '(yz_into_and wi rl_refl) (list 'ya_same_then (in (path 'anl 'anr 'anr 'anl)) 's1)))
										(list 'iv (cat E " → Q ∧ " (inv-text "K" "n")) (list 'iand to-q '(iand (Lsyl anr mn) (iand sB rs)))) (list 'eu (cat E " → pAdd I u1 = K") (by-q 'ik))
										(list 'cf (cat "pAdd I u1 = K → (" (restore-facts "(pAdd I u1)" "n") " ↔ " (restore-facts "K" "n") ")") '(by congr)) (list 'ce (cat "pAdd I u1 = K → " (restore-at "(pAdd I u1)" "n") " = " (restore-at "K" "n")) '(by congr))
										(list 't1 (cat E " → " (restore-at "K" "n") " ∈ " goal) '(Lsyl to (iand iv (by taut eu cf))))
										(list 'eq (cat E " → " (restore-at "K" "n") " ∈ " goal " → " (restore-at "(pAdd I u1)" "n") " ∈ " goal) '(Lsyl xElL (opsSym (Lsyl ce eu))))
										(list 't2 (cat E " → " (restore-at "(pAdd I u1)" "n") " ∈ " goal) '(by taut t1 eq))
										(list 'nn (cat C " → ¬ ¬ paLT I #12") '(by taut i0))
										(list 'sf (cat C " → " (fused-of "M") " = " (fused-of "B")) (list 'lc_fused_stays (of 'aa q) (of 'ar q) (of 'ap q) (list 'iand (of 'mb q) (path 'anl 'anr 'anl)) (path 'anl 'anr 'anr 'anl)))
										(list 'g1 (cat "∀ i (pNat i ∧ paLT i #12 → " (small-slot "B" "i") ") → (pNat i ∧ paLT i #12 → " (small-slot "B" "i") ")") '(!! eal i))
										(list 'g2 (cat "i = I → (pNat i ∧ paLT i #12 → " (small-slot "B" "i") " ↔ pNat I ∧ paLT I #12 → " (small-slot "B" "I") ")") '(by congr))
										(list 'g3 (cat "Q ∧ (finiteNat i ∧ i = I) → " (small-slot "B" "I")) '(by taut sg g1 g2 i0)) (list 'g4 (cat "Q → " (small-slot "B" "I")) '(!! opsUseNat i (Lsyl anl i0) g3))
										(list 'g5 (cat (slot-of "M" "I") " = " (slot-of "B" "I") " → (" (small-slot "M" "I") " ↔ " (small-slot "B" "I") ")") '(by congr)) (list 'g6 (cat (fused-of "M") " = " (fused-of "B") " → (paLT u1000 " (fused-of "M") " ↔ paLT u1000 " (fused-of "B") ")") '(by congr))
										(list 'gd (cat C " → (paLT I #12 → " (small-slot "M" "I") ") ∧ ¬ paLT u1000 " (fused-of "M")) '(by taut g4 g5 g6 fg ss sf))
										(list '!! 'yu_restore 'n 'has 'keeps (of 'links q) '(La1i (iani su sh)) '(iand (Lsyl (Lsyl anl anr) anl) anr) 'gd 't2 '(Lsyl (lc_no_case nn) (Lsyl anl anl)) '(Lsyl (lc_no_case nn) (Lsyl anl anl))))))))
					# all 12: the rounds go from the memory `n` to `o` and back
					(let* ((index (λ (k) (if (= k 0) "mz" (cat "#" (dec k))))) (memory (λ (k) (cond ((= k 0) "M") ((= (band k 1) 1) "n") (else "o"))))
							(said (λ (k) (cat (context (index k) (memory k)) " → " (restore-at (index k) (memory k)) " ∈ " goal)))
							(round (λ (k) (list '!! 'lc_restore_round (if (= (band k 1) 0) 'n 'o) 'i 'has 'keeps 'links 'sh 'aa 'ar 'ap 'sg 'fg 'mb (list 'La1i (list 'iani (bkM-nat k) (bkM-lt k 12))) (list 'La1i (bkM-add k 1)) (if (= k 0) 'su 'set_is_set) (sym "s" (dec (+ k 1)))))))
						(apply lemma
							(append
								(list 'lc_restore 'local
									(append (list '(Q wff) (append classes '(M class)) '(bound n o i set)) (append program (append places (append guards (list '(mb "Q → yi_memory B") '(su "is_set M") (list 's12 (said 12)))))))
									(said 0))
								(append (map (λ (k) (list (sym "s" (dec k)) (said k) (round k))) (reverse (iota 1 1 12))) (list (round 0)))))))))
		))
