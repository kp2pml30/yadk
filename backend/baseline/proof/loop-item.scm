# The item that `next_record` makes of a record, from what the blocks on its way write
(define-library (backend baseline proof loop-item)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-add)
		(only (backend baseline proof number-proofs) num)
		(only (backend baseline proof walk) term->text)
		(only (backend baseline proof regs-calls) not-below field-at field-area in-arena outs)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(prefix (only (backend baseline proof regs-labels) F) backend/baseline/proof/regs-labels:)
		(prefix (only (backend baseline proof loop-path) F) backend/baseline/proof/loop-path:))
	(export F item-words item-hyps way)
	(begin
		(define F (unit "backend/baseline/proof/loop-item"))
		(import-unit F backend/baseline/proof/regs-labels:F)
		(import-unit F backend/baseline/proof/loop-path:F)
		(define cat string-append)
		(define dec number->string)
		(define (sym s n) (string->symbol (cat s (dec n))))
		(define (field n) (cat "(pAdd A #" (dec n) ")"))
		# the words of the item at these offsets in the arena: those of the record, `front` and `list`
		(define item-words '((24 . "I") (32 . "N") (40 . "E") (48 . "X") (56 . "Y") (64 . "C") (72 . "D") (80 . "V") (88 . "mz") (120 . "T")))
		(define way "(ym_window (pAdd A u8) #152)")

		(def F pub lc_item ((M A I N E X Y C D V T class)) wff
			(let ((at (λ (n) (term->text (list 'yw_get 'M (list 'pAdd 'A (num n)))))))
				(cat "(((" (at 24) " = I ∧ " (at 32) " = N) ∧ (" (at 40) " = E ∧ " (at 48) " = X)) ∧ ((" (at 56) " = Y ∧ " (at 64) " = C) ∧ (" (at 72) " = D ∧ " (at 80) " = V))) ∧ (("
					(at 88) " = mz ∧ " (at 120) " = T) ∧ (" (at 128) " = mz ∧ " (at 16) " = " (term->text (list 'pAdd 'A (num 24))) "))")))
		(def F pub lc_way ((M N A class)) wff (cat "yi_memory N ∧ " (term->text (list 'ya_same_but 'M 'N (list 'ym_window '(pAdd A (u8)) (num 152))))))

		# the windows on the way are in 1 window of the arena
		(define (inside lo size) # of a window at LO behind the arena
			`(rl_window_in (iani ,(bkM-nat 152) ,(bkM-nat size)) ,(bkM-add (- lo 8) size) ,(not-below 152 (+ (- lo 8) size))
				(ya_off_base (iani ,(bkM-nat 8) (iani ,(bkM-nat (- lo 8)) ,(bkM-nat (- lo 8)))) ,(bkM-add 8 (- lo 8)) ,(bkM-add 8 (- lo 8)) ,(list-ref (field-at lo 'b) 3))))
		# (pAdd A 24) + 104, as the code has the address of `shift`
		(define shift-off `(ya_off_add ,(bkM-add 24 104) ,(bkM-add 24 104) ,(list-ref (field-at 24 'b) 3) (ya_range_num ,(bkM-nat 104))))
		(define shift-at (list 128 128 8 shift-off))
		(define (window lo size) (list lo lo size (list-ref (field-at lo 'b) 3)))
		(define copy-writes "(union_class (ym_window (pAdd A #120) u8) (union_class (ym_window (pAdd A #24) #72) empty_class))")
		(define last-writes "(union_class (ym_window (pAdd A u8) u10) (union_class (ym_window (pAdd (pAdd A #24) #104) u8) empty_class))")
		(define last-windows (list (window 8 16) shift-at))

		(define F (add-decls F (list
			(apply lemma `(lw_field_shift local ((Q wff) (A class) (b "Q → pNat A")) "Q → pAdd (pAdd A #24) #104 = pAdd A #128"
				(e ,(cat "pNat A ∧ (pNat #24 ∧ pNat #104) → pAdd (pAdd A #24) #104 = pAdd A (pAdd #24 #104)") (by lia))
				(s "pAdd #24 #104 = #128" ,(bkM-add 24 104))
				(c "pAdd #24 #104 = #128 → pAdd A (pAdd #24 #104) = pAdd A #128" (by congr))
				(n1 "pNat #24" ,(bkM-nat 24)) (n2 "pNat #104" ,(bkM-nat 104))
				(f "Q → pAdd (pAdd A #24) #104 = pAdd A (pAdd #24 #104)" (by taut b n1 n2 e))
				(mEqTrd f (yz_always (ax_mp s c))))))))

		# the premises on the 3 memories: before the copy, behind it, and with the next place. O is the last one
		(define item-hyps
			`((mm "Q → (yi_memory M ∧ yi_memory N) ∧ yi_memory O") (a "Q → ya_area M A blc_size_arena")
				(s1 ,(cat "Q → ya_same_but M N " copy-writes)) (s2 ,(cat "Q → ya_same_but N O " last-writes))
				,@(map (λ (w) (list (sym "w" (car w)) (cat "Q → ya_word N " (field (car w)) " u8 " (if (equal? (cdr w) "N") "W" (cdr w))))) item-words)
				(z "Q → ya_word O (pAdd (pAdd A #24) #104) u8 mz") (i "Q → ya_word O (pAdd A u10) u8 (pAdd A #24)") (x "Q → ya_word O (pAdd A u8) u8 K")))
		(define F (add-decls F (list
			(apply lemma `(lw_item local ((Q wff) (M N O A I W E X Y C D V T K class) ,@item-hyps)
				"Q → (lc_way M O A ∧ yw_get O (pAdd A u8) = K) ∧ lc_item O A I W E X Y C D V T"
				(b "Q → pNat A" (Lsyl yp_base a))
				(m1 "Q → yi_memory M ∧ yi_memory N" (yz_left mm)) (m2 "Q → yi_memory N ∧ yi_memory O" (by taut mm))
				(an "Q → ya_area N A blc_size_arena" (ya_area_same s1 a)) (ao "Q → ya_area O A blc_size_arena" (ya_area_same s2 an))
				,@(foldr
					(λ (w r)
						(define n (car w))
						(define v (if (equal? (cdr w) "N") "W" (cdr w)))
						(ilist
							(list (sym "g" n) (cat "Q → yw_get N " (field n) " = " v) (list 'yv_get_word '(yz_right m1) (field-area n 'an 'b) (sym "w" n)))
							(list (sym "h" n) (cat "Q → yw_get O " (field n) " = yw_get N " (field n)) (list 'rl_get_same 'm2 (field-area n 'an 'b) 's2 (outs (field-at n 'b) last-windows 'none)))
							(list (sym "r" n) (cat "Q → yw_get O " (field n) " = " v) (list 'mEqTrd (sym "h" n) (sym "g" n)))
							r))
					'() item-words)
				(z0 "Q → yw_get O (pAdd (pAdd A #24) #104) = mz" (yv_get_word (yz_right m2) ,(in-arena shift-at 'ao) z))
				(z1 "Q → pAdd (pAdd A #24) #104 = pAdd A #128" (lw_field_shift b))
				(z2 "Q → yw_get O (pAdd (pAdd A #24) #104) = yw_get O (pAdd A #128)" (yx_get_at z1))
				(z3 "Q → yw_get O (pAdd A #128) = mz" (mEqTrd (opsSym z2) z0))
				(i0 "Q → yw_get O (pAdd A u10) = pAdd A #24" (yv_get_word (yz_right m2) ,(field-area 16 'ao 'b) i))
				(x0 "Q → yw_get O (pAdd A u8) = K" (yv_get_word (yz_right m2) ,(field-area 8 'ao 'b) x))
				(u1 ,(cat "Q → " copy-writes " ⊆ " way) (yz_into_and ,(inside 120 8) (yz_into_and ,(inside 24 72) yz_into_none)))
				(u2 ,(cat "Q → " last-writes " ⊆ " way) (yz_into_and ,(inside 8 16) (yz_into_and
					(rl_window_in (iani ,(bkM-nat 152) ,(bkM-nat 8)) ,(bkM-add 120 8) ,(not-below 152 128)
						(ya_off_base (iani ,(bkM-nat 8) (iani ,(bkM-nat 120) ,(bkM-nat 120))) ,(bkM-add 8 120) ,(bkM-add 8 120) ,shift-off)) yz_into_none)))
				(s ,(cat "Q → ya_same_but M O " way) (yz_same_into s1 s2 u1 u2))
				(f "Q → lc_way M O A" (iand (yz_right m2) s))
				(t1 "Q → ((yw_get O (pAdd A #24) = I ∧ yw_get O (pAdd A #32) = W) ∧ (yw_get O (pAdd A #40) = E ∧ yw_get O (pAdd A #48) = X))" (iand (iand r24 r32) (iand r40 r48)))
				(t2 "Q → ((yw_get O (pAdd A #56) = Y ∧ yw_get O (pAdd A #64) = C) ∧ (yw_get O (pAdd A #72) = D ∧ yw_get O (pAdd A #80) = V))" (iand (iand r56 r64) (iand r72 r80)))
				(t3 "Q → ((yw_get O (pAdd A #88) = mz ∧ yw_get O (pAdd A #120) = T) ∧ (yw_get O (pAdd A #128) = mz ∧ yw_get O (pAdd A u10) = pAdd A #24))" (iand (iand r88 r120) (iand z3 i0)))
				(t "Q → lc_item O A I W E X Y C D V T" (iand (iand t1 t2) t3))
				(iand (iand f x0) t))))))
		))
