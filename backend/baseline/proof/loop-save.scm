# The loop `save`: the 12 slots of the ring go to the record of the branch, the first one from the head. B is the memory at its start, and T the record
#
#   lc_record_out              a word of the arena stays when one of the record is written
#   lc_saved_step              1 slot more
#   lc_save_82                 what the block that copies a slot does
#   lc_save_round, lc_save     a round, and all 12: the run is at `save` with the index 12
(define-library (backend baseline proof loop-save)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-add bkM-mul)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof regs-calls) not-below in-arena field-at field-area)
		(only (backend baseline proof loop-inside) keeps-All)
		(only (backend baseline proof loop-gone) run-text)
		(only (backend baseline proof loop-sum) goal at)
		(prefix (only (backend baseline proof loop-branch-walk) F) backend/baseline/proof/loop-branch-walk:)
		(prefix (only (backend baseline proof regs-each) F) backend/baseline/proof/regs-each:))
	(export F slot-of ring-of inv-text save-facts save-at places program classes ring-window)
	(begin
		(define F (unit "backend/baseline/proof/loop-save"))
		(import-unit F backend/baseline/proof/loop-branch-walk:F)
		(import-unit F backend/baseline/proof/regs-each:F)
		(define cat string-append)
		(define dec number->string)
		(define (sym . s) (string->symbol (apply cat s)))
		(define (of s p) (list 'Lsyl s p))
		(define (path . ps) (let loop ((ps ps)) (if (null? (cdr ps)) (car ps) (of (car ps) (loop (cdr ps))))))
		(define (slot-at i) (cat "(pAdd (pAdd T #64) (pMul " i " #8))"))
		(define (ring-at j) (cat "(pAdd (pAdd A #12840) (pMul " j " #8))"))
		(define (slot-of m i) (cat "(yw_get " m " " (slot-at i) ")"))
		(define (ring-of m j) (cat "(yw_get " m " " (ring-at j) ")"))
		(define (head m) (cat "(yw_get " m " (pAdd A #12832))"))
		(define (one-slot m i) (cat "∃ j ((pNat j ∧ rl_turn " (head m) " " i " j) ∧ " (slot-of m i) " = " (ring-of m "j") ")"))
		(define (written x) (cat "(union_class (ym_window " x " #8) empty_class)"))
		(define ring-window "(ym_window (pAdd T #64) #96)")
		(define word64 "#18446744073709551616")
		# what is so of the record and of the arena, in M
		(define (places m) (list (list 'aa (cat "Q → ya_area " m " A #234752")) (list 'ar (cat "Q → ya_area " m " T #160")) '(ap "Q → ya_apart T #160 A #234752")))
		(define (size-of a n) (cat "(pNat " a " ∧ pNat " n ") ∧ paLT (pAdd " a " " n ") " word64))
		(define record-nat (list (list 'nz (cat "Q → " (size-of "T" "#160")) '(Lsyl ya_area_size ar)) '(nt "Q → pNat T" (Lsyl (Lsyl anl anl) nz))))
		(define arena-nat (list (list 'az (cat "Q → " (size-of "A" "#234752")) '(Lsyl ya_area_size aa)) '(na "Q → pNat A" (Lsyl (Lsyl anl anl) az))))
		# the offsets of a slot, from a proof of its range
		(define (times range) (list 'ya_range_mul (bkM-nat 8) (bkM-mul 0 8) (bkM-mul 11 8) range))
		(define (offsets lo base range) (list 'ya_off_add (bkM-add lo 0) (bkM-add lo 88) (list 'ya_off_add (bkM-add 0 lo) (bkM-add 0 lo) (list 'ya_off_here base) (list 'ya_range_num (bkM-nat lo))) (times range)))
		(define (off-of n) (list 'ya_off_add (bkM-add 0 n) (bkM-add 0 n) '(ya_off_here nt) (list 'ya_range_num (bkM-nat n))))
		(define in-record (list 'xo(cat "Q → ya_off " (slot-at "I") " T #64 #152") (offsets 64 'nt '(Lsyl lc_below_12 i0))))
		(define i0 '(i0 "Q → pNat I ∧ paLT I #12"))
		(define stores (list 's (cat "Q → ya_same_but M N " (written (slot-at "I")))))
		(define memories '(mm "Q → yi_memory M ∧ yi_memory N"))
		# a word of the arena at offsets up to V, by the proof OFF
		(define (out-of v off) (list 'lc_record_out (bkM-nat v) (bkM-add v 8) (not-below 234752 (+ v 8)) 'mm 'aa 'ar 'ap 's 'xo off))

		(def F lc_saved ((M A T I class) (dummy i j set)) wff
			(cat "∀ i (pNat i ∧ paLT i I → ∃ j ((pNat j ∧ rl_turn (yp_field M A blf_head) i j) ∧ yw_get M (pAdd (pAdd T blf_branch_ring) (pMul i u8)) = yw_get M (pAdd (pAdd A blf_ring) (pMul j u8))))"))
		(define F
			(add-decls F
				(list
					(lemma 'lc_below_12 'local '((I class)) "pNat I ∧ paLT I #12 → ya_range I mz #11" '(z0 "pNat mz" pZeroNat) (list 'n11 "pNat #11" (bkM-nat 11)) '(a "pNat I → ¬ paLT I mz" (by lia)) '(b "pNat I ∧ paLT I #12 → ¬ paLT #11 I" (by lia :cert ((0 1))))
						'(z "pNat I ∧ paLT I #12 → (pNat I ∧ (pNat mz ∧ pNat #11)) ∧ (¬ paLT I mz ∧ ¬ paLT #11 I)" (by taut z0 n11 a b)) '(y "pNat I ∧ paLT I #12 → ya_range I mz #11" z) 'y)
					(lemma 'lc_record_out 'local
						(append (list '(Q wff) '(M N A T X P L V E class) '(nv "pNat V") '(e "pAdd V #8 = E") '(l "¬ paLT #234752 E") memories) (append (places "M") (list (list 's (cat "Q → ya_same_but M N " (written "X"))) '(x "Q → ya_off X T #64 #152") '(p "Q → ya_off P A L V"))))
						"Q → yw_get N P = yw_get M P"
						(list 'rl_get_same 'mm (list 'ya_area_in (bkM-nat 8) 'e 'l 'aa 'p) 's (list 'ya_out_and (list 'ya_apart_in (list 'iani (bkM-nat 8) (bkM-nat 8)) (bkM-add 152 8) 'e (not-below 160 160) 'l 'ap 'x 'p) 'ya_out_none)))
					# and when all its slots are
					(lemma 'lc_ring_out 'local
						(append (list '(Q wff) '(M N A T P L V E class) '(nv "pNat V") '(e "pAdd V #8 = E") '(l "¬ paLT #234752 E") memories) (append (places "M") (list (list 's (cat "Q → ya_same_but M N " ring-window)) '(p "Q → ya_off P A L V"))))
						"Q → yw_get N P = yw_get M P"
						(car record-nat) (cadr record-nat) (list 'sw (cat "Q → ya_same_but M N (union_class " ring-window " empty_class)") '(ya_same_wider (yz_always yp_left) s))
						(list 'rl_get_same 'mm (list 'ya_area_in (bkM-nat 8) 'e 'l 'aa 'p) 'sw (list 'ya_out_and (list 'ya_apart_in (list 'iani (bkM-nat 96) (bkM-nat 8)) (bkM-add 64 96) 'e (not-below 160 160) 'l 'ap (off-of 64) 'p) 'ya_out_none)))
					(apply lemma (append (list 'lc_head_out 'local (append (list '(Q wff) '(M N A T class) memories) (append (places "M") (list (list 's (cat "Q → ya_same_but M N " ring-window))))) (cat "Q → " (head "N") " = " (head "M")))
						(append arena-nat (list (list 'lc_ring_out (bkM-nat 12832) (bkM-add 12832 8) (not-below 234752 12840) 'mm 'aa 'ar 'ap 's (list-ref (field-at 'head 'na) 3))))))
					(lemma 'lc_turn_below 'local '((H I J class)) "rl_turn H I J → paLT J #12" '(by taut (rl_turn H I J)))
					# 2 slots of the record
					(lemma 'lc_slots_apart_1 'local '((T I J class)) "((pNat T ∧ pNat I) ∧ pNat J) ∧ paLT J I → ¬ paLT (pAdd (pAdd T #64) (pMul I #8)) (pAdd (pAdd (pAdd T #64) (pMul J #8)) #8)" '(by lia :cert ((0 8))))
					(lemma 'lc_slot_nat 'local '((T I class)) "pNat T ∧ pNat I → pNat (pAdd (pAdd T #64) (pMul I #8))" '(by lia))
					(lemma 'lc_slots_apart 'local '((T I J class)) (cat "((pNat T ∧ pNat I) ∧ pNat J) ∧ paLT J I → ya_apart " (slot-at "I") " #8 " (slot-at "J") " #8")
						(list 'a (cat "((pNat T ∧ pNat I) ∧ pNat J) ∧ paLT J I → ¬ paLT " (slot-at "I") " (pAdd " (slot-at "J") " #8)") 'lc_slots_apart_1) (list 'n1 (cat "pNat T ∧ pNat I → pNat " (slot-at "I")) 'lc_slot_nat) (list 'n2 (cat "pNat T ∧ pNat J → pNat " (slot-at "J")) 'lc_slot_nat) (list 'n8 "pNat #8" (bkM-nat 8))
						(list 'z (cat "((pNat T ∧ pNat I) ∧ pNat J) ∧ paLT J I → ((pNat " (slot-at "I") " ∧ pNat #8) ∧ (pNat " (slot-at "J") " ∧ pNat #8)) ∧ (¬ paLT " (slot-at "J") " (pAdd " (slot-at "I") " #8) ∨ ¬ paLT " (slot-at "I") " (pAdd " (slot-at "J") " #8))") '(by taut a n1 n2 n8))
						(list 'y (cat "((pNat T ∧ pNat I) ∧ pNat J) ∧ paLT J I → ya_apart " (slot-at "I") " #8 " (slot-at "J") " #8") 'z) 'y)
					(lemma 'lc_saved_none 'local '((Q wff) (M A T class) (bound i j set)) "Q → lc_saved M A T mz" '(a "pNat i → ¬ paLT i mz" (by lia)) (list 'b (cat "Q → (pNat i ∧ paLT i mz → " (one-slot "M" "i") ")") '(by taut a))
						(list 'z (cat "Q → ∀ i (pNat i ∧ paLT i mz → " (one-slot "M" "i") ")") '(!! iald i b)) '(y "Q → lc_saved M A T mz" z) 'y)
					(lemma 'lc_index_up 'local '((I K X class)) "((pNat I ∧ pNat X) ∧ pAdd I u1 = K) ∧ paLT X K → ¬ paLT X I → X = I" '(a "((pNat I ∧ pNat X) ∧ pAdd I u1 = K) ∧ paLT X K → ¬ paLT I X" (by lia :cert ((1 1) (0 -1)))) '(s"(pNat X ∧ pNat I) ∧ (¬ paLT X I ∧ ¬ paLT I X) → X = I" ll_same_number) '(by taut a s))
					(lemma 'lc_index_12 'local '((I X class)) "((pNat I ∧ pNat X) ∧ paLT I #12) ∧ paLT X I → paLT X #12" '(by lia :cert ((0 1) (1 1))))
					# what stays when the slot I is written
					(apply lemma (append (list 'lc_saved_ring 'local (append (list '(Q wff) '(M N A T I J class) memories) (append (places "M") (list stores i0 '(j0 "Q → pNat J ∧ paLT J #12")))) (cat "Q → " (ring-of "N" "J") " = " (ring-of "M" "J")))
						(append record-nat (append arena-nat (list in-record (out-of 12928 (offsets 12840 'na '(Lsyl lc_below_12 j0))))))))
					(apply lemma (append (list 'lc_saved_head 'local (append (list '(Q wff) '(M N A T I class) memories) (append (places "M") (list stores i0))) (cat "Q → " (head "N") " = " (head "M")))
						(append record-nat (append arena-nat (list in-record (out-of 12832 (list-ref (field-at 'head 'na) 3)))))))
					(apply lemma (append (list 'lc_saved_slot 'local (list '(Q wff) '(M N T I J class) memories (cadr (places "M")) stores i0 '(j0 "Q → pNat J ∧ paLT J I")) (cat "Q → " (slot-of "N" "J") " = " (slot-of "M" "J")))
						(append record-nat
							(list '(u "((pNat I ∧ pNat J) ∧ paLT I #12) ∧ paLT J I → paLT J #12" lc_index_12) '(j1 "Q → pNat J ∧ paLT J #12" (by taut i0 j0 u)) '(p "Q → ((pNat T ∧ pNat I) ∧ pNat J) ∧ paLT J I" (by taut nt i0 j0))
								(list 'rl_get_same 'mm (list 'ya_area_in (bkM-nat 8) (bkM-add 152 8) (not-below 160 160) 'ar (offsets 64 'nt '(Lsyl lc_below_12 j1))) 's '(ya_out_and (Lsyl lc_slots_apart p) ya_out_none))))))
					(let* ((low "(Q ∧ (pNat i ∧ paLT i I))") (with-j (cat "(" low " ∧ ((pNat j ∧ rl_turn " (head "M") " i j) ∧ " (slot-of "M" "i") " = " (ring-of "M" "j") "))"))
							(new (λ (i j) (cat "((pNat " j " ∧ rl_turn " (head "N") " " i " " j ") ∧ " (slot-of "N" i) " = " (ring-of "N" j) ")"))) (there (cat "∃ k " (new "i" "k"))) (up2 (λ (h) (list 'yz_lift (list 'yz_lift h)))))
						(lemma 'lc_saved_step 'local
							(append (list '(Q wff) '(M N A T I K J class) '(bound i j k set)) (append (places "M")
								(list i0 '(ik "Q → pAdd I u1 = K") memories stores (list 'w (cat "Q → " (slot-of "N" "I") " = " (ring-of "M" "J"))) (list 'j0 (cat "Q → pNat J ∧ rl_turn " (head "M") " I J")) '(h "Q → lc_saved M A T I"))))
							"Q → lc_saved N A T K"
							(list 'hh (cat "Q → " (head "N") " = " (head "M")) '(lc_saved_head mm aa ar ap s i0))
							(list 'tl (cat "rl_turn " (head "M") " i j → paLT j #12") 'lc_turn_below) (list 'tL (cat "rl_turn " (head "M") " I J → paLT J #12") 'lc_turn_below)
							# the slots that were there
							(list 'rj (cat with-j " → " (ring-of "N" "j") " = " (ring-of "M" "j")) (list 'lc_saved_ring (up2 'mm) (up2 'aa) (up2 'ar) (up2 'ap) (up2 's) (up2 'i0) '(iand (Lsyl (Lsyl anl anl) anr) (Lsyl tl (Lsyl (Lsyl anr anl) anr)))))
							(list 'si (cat with-j " → " (slot-of "N" "i") " = " (slot-of "M" "i")) (list 'lc_saved_slot (up2 'mm) (up2 'ar) (up2 's) (up2 'i0) '(Lsyl anr anl)))
							(list 'ct (cat (head "N") " = " (head "M") " → (rl_turn " (head "N") " i j ↔ rl_turn " (head "M") " i j)") '(by congr))
							(list 'te (cat with-j " → pNat j ∧ rl_turn " (head "N") " i j") '(by taut hh ct)) (list 'ee (cat with-j " → " (slot-of "N" "i") " = " (ring-of "N" "j")) '(mEqTrd si (mEqTrd (Lsyl anr anr) (opsSym rj))))
							(list 'xo (cat with-j " → " (new "i" "j")) '(iand te ee)) (list 'xj (cat with-j " → " there) '(by exi xo j))
							(list 'un (cat "lc_saved M A T I → ∀ i (pNat i ∧ paLT i I → " (one-slot "M" "i") ")") 'Lid) (list 'at (cat "Q → (pNat i ∧ paLT i I → " (one-slot "M" "i") ")") '(Lsyl (!! eal i) (Lsyl un h)))
							(list 'oj (cat low " → " (one-slot "M" "i") " → " there) '(!! opsElim j (exp xj)))
							# and the new one
							(list 'rJ (cat "Q → " (ring-of "N" "J") " = " (ring-of "M" "J")) '(lc_saved_ring mm aa ar ap s i0 (iand (Lsyl anl j0) (Lsyl tL (Lsyl anr j0)))))
							(list 'cT (cat (head "N") " = " (head "M") " → (rl_turn " (head "N") " I J ↔ rl_turn " (head "M") " I J)") '(by congr)) (list 'tE (cat "Q → pNat J ∧ rl_turn " (head "N") " I J") '(by taut hh cT j0))
							(list 'nI (cat "Q → " (new "I" "J")) '(iand tE (mEqTrd w (opsSym rJ)))) (list 'cI (cat "i = I ∧ k = J → (" (new "i" "k") " ↔ " (new "I" "J") ")") '(by congr anl anr))
							(list 'nj (cat "(Q ∧ i = I) ∧ k = J → " (new "i" "k")) '(by taut nI cI))
							(list 'nx (cat "Q ∧ i = I → " there) '(!! yg_put k Lid(Lsyl yn_number (Lsyl (Lsyl anl j0) anl)) nj))
							'(up "((pNat I ∧ pNat i) ∧ pAdd I u1 = K) ∧ paLT i K → ¬ paLT i I → i = I" lc_index_up)
							(list 'al (cat "Q → (pNat i ∧ paLT i K → " there ")") '(by taut at oj nx up i0 ik))
							(list 'z (cat "Q → ∀ i (pNat i ∧ paLT i K → " there ")") '(!! iald i al)) '(y "Q → lc_saved N A T K" z) 'y)))))

		# --The numbers that the blocks compute
		(define small "((pNat H ∧ paLT H #12) ∧ (pNat I ∧ paLT I #12))")
		(define sum "(yw_add u40 H I)")
		(define (turned x y) (cat x " = " y " ∧ (pNat " y " ∧ rl_turn H I " y ")"))
		(define less "(yw_sub u40 (pAdd H I) #12)")
		(define F
			(add-decls F
				(list
					(lemma 'lc_turn_sum 'local '((H I class)) (cat small " → " sum " = pAdd H I ∧ pNat (pAdd H I)") (list 'm (cat small " → paLT (pAdd H I) " word64) 'rl_small_sum) '(h "H = H" mEqId) '(i "I = I" mEqId)
						(list 's (cat "(H = H ∧ I = I) ∧ ((pNat H ∧ pNat I) ∧ paLT (pAdd H I) " word64 ") → " sum " = pAdd H I ∧ pNat (pAdd H I)") 'rl_sum) '(by taut m h i s))
					(lemma 'lc_turn_low 'local '((H I class)) (cat small " ∧ paLT " sum " #12 → " (turned sum "(pAdd H I)")) (list 's (cat small " → " sum " = pAdd H I ∧ pNat (pAdd H I)") 'lc_turn_sum) (list 'c (cat sum " = pAdd H I → (paLT " sum " #12 ↔ paLT (pAdd H I) #12)") '(by congr)) '(e "pAdd H I = pAdd H I" mEqId)
						'(by taut s c e (rl_turn H I (pAdd H I))))
					(lemma 'lc_turn_high 'local '((H I class) (bound k set)) (cat small " ∧ ¬ paLT " sum " #12 → " (turned (cat "(yw_sub u40 " sum " #12)") less)) (list 's (cat small " → " sum " = pAdd H I ∧ pNat (pAdd H I)") 'lc_turn_sum) (list 'c (cat sum " = pAdd H I → (paLT " sum " #12 ↔ paLT (pAdd H I) #12)") '(by congr))
						(list 'd (cat sum " = pAdd H I → (yw_sub u40 " sum " #12) = " less) '(by congr)) (list 'r (cat small " ∧ ¬ paLT (pAdd H I) #12 → pNat " less " ∧ rl_turn H I " less) '(!! rl_round k)) '(by taut s c d r))
					(lemma 'lc_next_1 'local '((I class)) (cat "pNat I ∧ paLT I #12 → paLT (pAdd I u1) " word64) '(by lia :cert ((0 1))))
					(lemma 'lc_next_index 'local '((I K class)) "(pNat I ∧ paLT I #12) ∧ pAdd I u1 = K → yw_add u40 I u1 = K" (list 'm (cat "pNat I ∧ paLT I #12 → paLT (pAdd I u1) " word64) 'lc_next_1) '(i "I = I" mEqId) '(o "u1 = u1" mEqId) (list 'n "pNat u1" (bkM-nat 1))
						(list 's (cat "(I = I ∧ u1 = u1) ∧ ((pNat I ∧ pNat u1) ∧ paLT (pAdd I u1) " word64 ") → yw_add u40 I u1 = pAdd I u1 ∧ pNat (pAdd I u1)") 'rl_sum) '(c "pAdd I u1 = K → (yw_add u40 I u1 = pAdd I u1 ↔ yw_add u40 I u1 = K)" (by congr)) '(by taut m i o n s c))
					# the address of a slot of the record, and that of one of the ring
					(lemma 'lc_slot_low 'local '((T I class)) (cat "(pNat T ∧ paLT (pAdd T #160) " word64 ") ∧ (pNat I ∧ paLT I #12) → paLT (pAdd T #64) " word64 " ∧ paLT " (slot-at "I") " " word64) '(iand (by lia :cert ((0 1))) (by lia :cert ((0 1) (1 8)))))
					(lemma 'lc_slot_word 'local '((T I class)) (cat "(pNat T ∧ paLT (pAdd T #160) " word64 ") ∧ (pNat I ∧ paLT I #12) → (yw_add u40 (yw_add u40 T #64) (pMul I #8)) = " (slot-at "I"))
						(list 'l (cat "(pNat T ∧ paLT (pAdd T #160) " word64 ") ∧ (pNat I ∧ paLT I #12) → paLT (pAdd T #64) " word64 " ∧ paLT " (slot-at "I") " " word64) 'lc_slot_low) '(t "T = T" mEqId) '(k "#64 = #64" mEqId) '(e "pMul I #8 = pMul I #8" mEqId)
						(list 'n "pNat #64" (bkM-nat 64)) '(ni "pNat I → pNat (pMul I #8)" (by lia)) (list 's1 (cat "(T = T ∧ #64 = #64) ∧ ((pNat T ∧ pNat #64) ∧ paLT (pAdd T #64) " word64 ") → yw_add u40 T #64 = pAdd T #64 ∧ pNat (pAdd T #64)") 'rl_sum)
						(list 's2 (cat "(yw_add u40 T #64 = pAdd T #64 ∧ pMul I #8 = pMul I #8) ∧ ((pNat (pAdd T #64) ∧ pNat (pMul I #8)) ∧ paLT " (slot-at "I") " " word64 ") → yw_add u40 (yw_add u40 T #64) (pMul I #8) = " (slot-at "I") " ∧ pNat " (slot-at "I")) 'rl_sum)
						'(by taut l t k e n ni s1 s2))
					(lemma 'lc_ring_low 'local '((A class)) (cat "pNat A ∧ paLT (pAdd A #234752) " word64 " → pNat (pAdd A #12840) ∧ paLT (pAdd (pAdd A #12840) (pMul #12 #8)) " word64) '(iand (by lia) (by lia :cert ((0 1)))))
					(lemma 'lc_ring_word 'local '((A X J class)) (cat "((pNat A ∧ paLT (pAdd A #234752) " word64 ") ∧ (pNat J ∧ paLT J #12)) ∧ X = J → yw_add u40 (pAdd A #12840) (yw_shl u40 (Tb1 u1) X) = " (ring-at "J"))
						(list 'l (cat "pNat A ∧ paLT (pAdd A #234752) " word64 " → pNat (pAdd A #12840) ∧ paLT (pAdd (pAdd A #12840) (pMul #12 #8)) " word64) 'lc_ring_low) (list 'n "pNat #12" (bkM-nat 12))
						(list 'e (cat "((pNat (pAdd A #12840) ∧ pNat #12) ∧ pNat J) ∧ (paLT J #12 ∧ paLT (pAdd (pAdd A #12840) (pMul #12 #8)) " word64 ") → yw_add u40 (pAdd A #12840) (yw_shl u40 (Tb1 u1) J) = " (ring-at "J")) 'll_entry_at)
						(list 'e1 (cat "((pNat A ∧ paLT (pAdd A #234752) " word64 ") ∧ (pNat J ∧ paLT J #12)) ∧ X = J → yw_add u40 (pAdd A #12840) (yw_shl u40 (Tb1 u1) J) = " (ring-at "J")) '(by taut l n e))
						'(c "X = J → yw_add u40 (pAdd A #12840) (yw_shl u40 (Tb1 u1) X) = yw_add u40 (pAdd A #12840) (yw_shl u40 (Tb1 u1) J)" (by congr)) '(mEqTrd (Lsyl c anr) e1)))))

		# --The blocks
		(define (state m) (cat "yv_state " m " A" run-text))
		(define (save-at i m) (at "save" (cat "(yp_4 " i " A Y T)") m))
		(define (save-facts i m) (cat "(" (state m) " ∧ (yv_at_save " m " A" run-text " " i " A Y T ∧ (yb_bits u40 " i " ∧ (yb_bits u40 A ∧ (yb_bits u40 Y ∧ yb_bits u40 T)))))"))
		(define (inv-text i m) (cat "(yi_memory " m " ∧ (ya_same_but B " m " " ring-window " ∧ lc_saved " m " A T " i "))"))
		(define (context i m) (cat "((Q ∧ " (inv-text i m) ") ∧ " (save-facts i m) ")"))
		(define there "(yw_add u40 (yw_add u40 T #64) (pMul I #8))")
		(define (copy-facts x m) (cat "(" (state m) " ∧ (yv_at_first_arm_82 " m " A" run-text " " x " A Y T I " there " (pAdd A #12840) ∧ (yb_bits u40 " x " ∧ (yb_bits u40 A ∧ (yb_bits u40 Y ∧ (yb_bits u40 T ∧ (yb_bits u40 I ∧ (yb_bits u40 " there " ∧ yb_bits u40 (pAdd A #12840)))))))))"))
		(define program (list '(has "blb_has P") keeps-All '(links "Q → yw_links P L") '(sh "is_set Tr")))
		(define classes '(P L Exit All Ends Tr A In Stop C Z U J H End Source B T Y))
		(define seven (list "A" "Y" "T" "I" there "(pAdd A #12840)"))
		(define (seven-at x m) (at "first_arm_82" (cat "(sxd_from1 " (foldr (λ (a r) (cat "(sxd_cons (pr (yb_bv u40) " a ") " r ")")) "mz" (cons x seven)) ")") m))
		(define next-hyp (list 'to (cat (context "K" "n") " → " (save-at "K" "n") " ∈ " goal)))
		(define up "(yw_add u40 I u1)")
		(define from "(yw_add u40 (pAdd A #12840) (yw_shl u40 (Tb1 u1) X))")
		(define E (cat "(Q ∧ (yi_memory n ∧ (ya_same_but M n " (written there) " ∧ ya_word n " there " u8 (yw_get M " from "))))"))
		(define F
			(add-decls F
				(list
					(apply lemma
						(append
							(list 'lc_save_82 'local
								(append (list '(Q wff) (append classes '(M I K X G class)) '(bound n i j set)) (append program (append (places "M")
									(list '(su "is_set M") i0 '(ik "Q → pAdd I u1 = K") '(m "Q → yi_memory M") (list 'f (cat "Q → " (copy-facts "X" "M"))) (list 'sb (cat "Q → ya_same_but B M " ring-window)) '(h "Q → lc_saved M A T I")
										(list 'j0 (cat "Q → X = G ∧ (pNat G ∧ rl_turn " (head "M") " I G)")) next-hyp))))
								(cat "Q → " (seven-at "X" "M") " ∈ " goal))
							(append record-nat (append arena-nat
								(list in-record (list 'n64 "pNat #64" (bkM-nat 64)) (list 'tl (cat "rl_turn " (head "M") " I G → paLT G #12") 'lc_turn_below)
									(list 'xt (cat "Q → " there " = " (slot-at "I")) '(Lsyl lc_slot_word (iand (by taut nz) i0))) (list 'xr (cat "Q → " from " = " (ring-at "G")) '(Lsyl lc_ring_word (by taut az j0 tl)))
									(list 'mn (cat E " → yi_memory M ∧ yi_memory n") '(iand (yz_lift m) (Lsyl anl anr)))
									(list 'c1 (cat there " = " (slot-at "I") " → (ya_same_but M n " (written there) " ↔ ya_same_but M n " (written (slot-at "I")) ")") '(by congr)) (list 'sn (cat E " → ya_same_but M n " (written (slot-at "I"))) '(by taut xt c1))
									(list 'an (cat E " → ya_area n " (slot-at "I") " #8") (list 'ya_area_same 'sn (list 'yz_lift (list 'ya_area_in (bkM-nat 8) (bkM-add 152 8) (not-below 160 160) 'ar 'xo))))
									(list 'c2 (cat there " = " (slot-at "I") " → (ya_word n " there " u8 (yw_get M " from ") ↔ ya_word n " (slot-at "I") " u8 (yw_get M " from "))") '(by congr))
									(list 'pg (cat "yi_memory n ∧ ya_area n " (slot-at "I") " #8 → ya_word n " (slot-at "I") " u8 (yw_get M " from ") → " (slot-of "n" "I") " = (yw_get M " from ")") 'yp_get) (list 'gn (cat E " → " (slot-of "n" "I") " = (yw_get M " from ")") '(by taut xt c2 pg an))
									(list 'c3 (cat from " = " (ring-at "G") " → (yw_get M " from ") = " (ring-of "M" "G")) '(by congr)) (list 'w (cat E " → " (slot-of "n" "I") " = " (ring-of "M" "G")) '(mEqTrd gn (yz_lift (Lsyl c3 xr))))
									(list 'sv (cat E " → lc_saved n A T K") '(!! lc_saved_step i j k (yz_lift aa) (yz_lift ar) (yz_lift ap) (yz_lift i0) (yz_lift ik) mn sn w (yz_lift (Lsyl anr j0)) (yz_lift h)))
									(list 'in (cat E " → " (written (slot-at "I")) " ⊆ " ring-window)
										(list 'yz_into_and (list 'rl_window_in (list 'iani (bkM-nat 96) (bkM-nat 8)) (bkM-add 88 8) (not-below 96 96) (list 'ya_off_add (bkM-add 0 0) (bkM-add 0 88) '(ya_off_here (yz_lift (Lsyl (lc_add_nat n64) nt))) (times '(yz_lift (Lsyl lc_below_12 i0))))) 'yz_into_none))
									(list 'sB (cat E " → ya_same_but B n " ring-window) '(ya_same_wider (yz_into_and in rl_refl) (ya_same_then (yz_lift sb) sn)))
									(list 'iv (cat E " → Q ∧ " (inv-text "K" "n")) '(iand anl (iand (Lsyl anl anr) (iand sB sv))))
									(list 'eu (cat "Q → " up " = K") '(Lsyl lc_next_index (iand i0 ik)))
									(list 'cf (cat up " = K → (" (save-facts up "n") " ↔ " (save-facts "K" "n") ")") '(by congr)) (list 'ce (cat up " = K → " (save-at up "n") " = " (save-at "K" "n")) '(by congr))
									(list 't1 (cat E " ∧ " (save-facts up "n") " → " (save-at "K" "n") " ∈ " goal) '(Lsyl to (iand (Lsyl iv anl) (by taut eu cf))))
									(list 'eq (cat E " ∧ " (save-facts up "n") " → " (save-at "K" "n") " ∈ " goal " → " (save-at up "n") " ∈ " goal) '(Lsyl xElL (opsSym (Lsyl ce (Lsyl eu (Lsyl anl anl))))))
									(list 't2 (cat E " ∧ " (save-facts up "n") " → " (save-at up "n") " ∈ " goal) '(by taut t1 eq))
									'(!! yu_first_arm_82 n has keeps links (La1i (iani su sh)) (iand m f) t2))))))
					(let* ((C (context "I" "M")) (hd (head "M")) (q '(Lsyl anl anl)) (inv '(Lsyl anr anl)) (sum (cat "(yw_add u40 " hd " I)"))
							(copies (λ (x g over? turn)
								(define e (cat "(((" C " ∧ paLT I #12) ∧ " (if over? "¬ " "") "paLT " sum " #12) ∧ " (copy-facts x "M") ")"))
								(define in '(Lsyl anl (Lsyl anl anl)))
								(list (list (if over? 'e11 'e10) (cat e " → " (seven-at x "M") " ∈ " goal)
									(append '(!! lc_save_82 n i j has keeps) (list (of 'links (of q in)) 'sh (of 'am in) (of 'rm in) (of (of 'ap q) in) 'su (of (of 'i0 q) in) (of (of 'ik q) in) (of (path 'anl 'anr 'anl) in) 'anr (of (path 'anl 'anr 'anr 'anl) in) (of (path 'anr 'anr 'anr 'anl) in)
										(of turn (list 'iand (of '(iand hn (Lsyl i0 (Lsyl anl anl))) in) '(Lsyl anr anl))) (list 'Lsyl 'to (list 'iand (list 'iand (of (of q in) '(Lsyl anl anl)) '(Lsyl anr anl)) 'anr)))))))))
						(apply lemma
							(append
								(list 'lc_save_round 'local
									(append (list '(Q wff) (append classes '(M I K class)) '(bound n i j k set)) (append program (append (places "B") (list (list 'hd (cat "Q → paLT " (head "B") " #12")) '(mb "Q → yi_memory B") i0 '(ik "Q → pAdd I u1 = K") '(su "is_set M") next-hyp))))
									(cat C " → " (save-at "I" "M") " ∈ " goal)
									(list 'am (cat C " → ya_area M A #234752") (list 'ya_area_same (path 'anl 'anr 'anr 'anl) (of 'aa q))) (list 'rm (cat C " → ya_area M T #160") (list 'ya_area_same (path 'anl 'anr 'anr 'anl) (of 'ar q))))
								(append record-nat (append arena-nat
									(list (list 'n64 "pNat #64" (bkM-nat 64))
										(list 'hs (cat C " → " hd " = " (head "B")) (list 'lc_head_out (list 'iand (of 'mb q) (path 'anl 'anr 'anl)) (of 'aa q) (of 'ar q) (of 'ap q) (path 'anl 'anr 'anr 'anl)))
										(list 'ch (cat hd " = " (head "B") " → (paLT " hd " #12 ↔ paLT " (head "B") " #12)") '(by congr)) (list 'hb (cat C " → yb_bits u40 " hd) (list 'yz_word_bits (list 'yz_get (path 'anl 'anr 'anl) (field-area 'head 'am (of 'na q)))))
										(list 'hw (cat "yb_bits u40 " hd " → pNat " hd " ∧ paLT " hd " " word64) 'rl_word_lt) (list 'hn (cat C " → pNat " hd " ∧ paLT " hd " #12") '(by taut hs ch hb hw hd)))
									(append (copies sum (cat "(pAdd " hd " I)") #false 'lc_turn_low)
										(append (copies (cat "(yw_sub u40 " sum " #12)") (cat "(yw_sub u40 (pAdd " hd " I) #12)") #true '(!! lc_turn_high k))
											(list (list 'nn (cat C " → ¬ ¬ paLT I #12") '(by taut i0))
												(list '!! 'yu_save 'n 'has 'keeps (of 'links q) '(La1i (iani su sh)) '(iand (Lsyl (Lsyl anl anr) anl) anr) 'e10 'e11 '(Lsyl (lc_no_case nn) (Lsyl anl anl)) '(Lsyl (lc_no_case nn) (Lsyl anl anl)))))))))))
					# all 12: the rounds go from the memory `n` to `o` and back
					(let* ((index (λ (k) (if (= k 0) "mz" (cat "#" (dec k))))) (memory (λ (k) (cond ((= k 0) "M") ((= (band k 1) 1) "n") (else "o"))))
							(said (λ (k) (cat (context (index k) (memory k)) " → " (save-at (index k) (memory k)) " ∈ " goal)))
							(round (λ (k) (list '!! 'lc_save_round (if (= (band k 1) 0) 'n 'o) 'i 'j 'k 'has 'keeps 'links 'sh 'aa 'ar 'ap 'hd 'mb (list 'La1i (list 'iani (bkM-nat k) (bkM-lt k 12))) (list 'La1i (bkM-add k 1)) (if (= k 0) 'su 'set_is_set) (sym "s" (dec (+ k 1)))))))
						(apply lemma
							(append
								(list 'lc_save 'local
									(append (list '(Q wff) (append classes '(M class)) '(bound n o i j k set)) (append program (append (places "B") (list (list 'hd (cat "Q → paLT " (head "B") " #12")) '(mb "Q → yi_memory B") '(su "is_set M") (list 's12 (said 12))))))
									(said 0))
								(append (map (λ (k) (list (sym "s" (dec k)) (said k) (round k))) (reverse (iota 1 1 12))) (list (round 0)))))))))
		))
