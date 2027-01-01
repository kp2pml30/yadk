# What the blocks from `first-arm` to `next` leave as it was: M is the memory in front of them and N that behind, which has written the windows of `lc_opens`
#
#   lc_stay_RANGE              the records below that of the branch, the entries, the changes and the places
#   lc_opened_order            where all of it is, from both states
#   lc_opened_FIELD            the fields of the arena
#   lc_opened_past, lc_opened_regs  earlier times, and the registers
(define-library (backend baseline proof loop-stays)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof regs) free-in)
		(only (backend baseline proof regs-calls) not-below in-arena field-at apart)
		(only (backend baseline proof loop-gone) laid-text state-hyps)
		(only (backend baseline proof loop-loose) le)
		(only (backend baseline proof loop-opened) cross)
		(prefix (only (backend baseline proof loop-opened) F) backend/baseline/proof/loop-opened:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-stays"))
		(import-unit F backend/baseline/proof/loop-opened:F)
		(define cat string-append)
		(define dec number->string)
		(define (sym . s) (string->symbol (apply cat s)))
		(define (f m x) (cat "(yp_field " m " A blf_" x ")"))
		(define (a-at v) (cat "(pAdd A #" (dec v) ")"))

		# --Where all of it is, by the letters: the entries end at E, the record of the branch is at T, the changes end at G, and the output is written at P
		(define letters "(A C E U T J G H P class)")
		(define (order e t g p)
			(cat "(((pNat A ∧ pNat C) ∧ (pNat " e " ∧ pNat U)) ∧ ((pNat " t " ∧ pNat J) ∧ ((pNat " g " ∧ pNat H) ∧ pNat " p "))) ∧ (((¬ paLT C (pAdd A #234752) ∧ ¬ paLT " e " C) ∧ (¬ paLT U " e " ∧ ¬ paLT " t " U)) ∧ ((¬ paLT J (pAdd " t " #160) ∧ ¬ paLT " g " J) ∧ (¬ paLT H " g " ∧ ¬ paLT " p " H)))"))
		(define O (order "E" "T" "G" "P"))
		(define (windows t p) (cat "(union_class (ym_window (pAdd A #12632) #8) (union_class (ym_window " t " #160) (union_class (ym_window (pAdd A #12672) #8) (union_class (ym_window " p " #16) empty_class))))"))
		(define (by-lia used) (if (null? used) '(by lia) (list 'by 'lia ':cert (map (λ (i) (list i 1)) used))))
		(define nat-of # of a letter, from the order `or`
			(let ((left (λ (p) (list 'Lsyl (list 'Lsyl p 'anl) 'or))))
				(list (cons "A" (left '(Lsyl anl (Lsyl anl anl)))) (cons "C" (left '(Lsyl anr (Lsyl anl anl)))) (cons "E" (left '(Lsyl anl (Lsyl anr anl)))) (cons "U" (left '(Lsyl anr (Lsyl anr anl))))
					(cons "T" (left '(Lsyl anl (Lsyl anl anr)))) (cons "J" (left '(Lsyl anr (Lsyl anl anr)))) (cons "G" (left '(Lsyl anl (Lsyl anl (Lsyl anr anr))))) (cons "P" (left '(Lsyl anr (Lsyl anr anr)))))))
		(define (nat x) (if (number? x) (list 'Lsyl (list 'lc_add_nat (bkM-nat x)) (cdr (assoc "A" nat-of))) (cdr (assoc x nat-of))))
		(define (text x) (if (number? x) (a-at x) x))
		(define sizes (list (list 12632 8) (list "T" 160) (list 12672 8) (list "P" 16)))
		# the range from LO to HI in the piece X to Y; each window is `below` or `above` it, by these inequalities of the order
		(define (stay name lo hi x y from-x to-y sides)
			(define (not-lt a b) (cat "¬ paLT " a " " b))
			(define (rest i) (foldr (λ (w r) (cat "(union_class (ym_window " (text (car w)) " #" (dec (cadr w)) ") " r ")")) "empty_class" (let loop ((ws sizes) (i i)) (if (= i 0) ws (loop (cdr ws) (- i 1))))))
			(define steps
				(let loop ((i 3) (done '()))
					(if (< i 0) done
						(let* ((w (list-ref sizes i)) (side (list-ref sides i)) (below? (eq? (car side) 'below)) (l (sym "l" (dec i))) (next (if (= i 3) 'yv_clear_none (sym "c" (dec (+ i 1))))))
							(loop (- i 1)
								(append done
									(list
										(list l (cat O " → " (if below? (not-lt (text lo) (cat "(pAdd " (text (car w)) " #" (dec (cadr w)) ")")) (not-lt (text (car w)) (text hi)))) (by-lia (cdr side)))
										(list (sym "c" (dec i)) (cat "Q → yv_clear " (rest i) " " (text lo) " " (text hi))
											(list (if below? 'yv_clear_below 'yv_clear_above) (bkM-nat (cadr w)) (list 'iand (nat (car w)) (nat (if below? lo hi))) (list 'Lsyl l 'or) next)))))))))
			(apply lemma
				(append
					(list (sym "lc_stay_" name) 'local
						(list '(Q wff) '(M N A C E U T J G H P class) '(mm "Q → yi_memory M") '(mn "Q → yi_memory N") (list 's (cat "Q → ya_same_but M N " (windows "T" "P"))) (list 'pc (cat "Q → yv_piece M " (text x) " " (text y))) (list 'or (cat "Q → " O)))
						(cat "Q → yv_alike M N " (text lo) " " (text hi))
						(list 'x0 (cat O " → " (not-lt (text lo) (text x))) (by-lia from-x)) (list 'y0 (cat O " → " (not-lt (text y) (text hi))) (by-lia to-y)))
					(append steps
						(list (list 'yv_alike_of 'mm 'mn 's 'pc (list 'iand (list 'iand (nat x) (nat y)) (list 'iand (nat lo) (nat hi))) '(Lsyl x0 or) '(Lsyl y0 or) 'c0))))))

		# --The fields and the registers
		(define T (f "M" "open"))
		(define P (f "M" "pos"))
		(define opened-windows (windows T P))
		(define field-hyps
			(list '(mm "Q → yi_memory M") '(mn "Q → yi_memory N") (list 's (cat "Q → ya_same_but M N " opened-windows)) '(am "Q → ya_area M A #234752") '(nb "Q → pNat A") (list 'nt (cat "Q → pNat " T)) (list 'np (cat "Q → pNat " P))
				(list 'ap (cat "Q → ya_apart " T " #160 A #234752")) (list 'pa (cat "Q → ya_apart A #234752 " P " #16"))))
		(define (out a r) (list 'ya_out_and a r))
		(define (field-lemma name offset)
			(define t (field-at offset 'nb))
			(lemma (sym "lc_opened_" name) 'local (append '((Q wff) (M N A class)) field-hyps) (cat "Q → " (f "N" name) " = " (f "M" name))
				(list 'z (cat "Q → yw_get N " (a-at offset) " = yw_get M " (a-at offset))
					(list 'rl_get_same '(iand mm mn) (in-arena t 'am) 's
						(out (apart (field-at 'open 'nb) t) (out (cross (list 0 0 160 '(ya_off_here nt)) 160 t 234752 'ap) (out (apart (field-at 'pos 'nb) t) (out (cross (list 0 0 16 '(ya_off_here np)) 16 t 234752 '(ya_apart_swap pa)) 'ya_out_none))))))
				'z))
		(define fields '(("next" . 8) ("blocks" . 12488) ("body" . 12584) ("last_block" . 12592) ("gen" . 12600) ("opens" . 12624) ("change" . 12648) ("longest" . 12696) ("held" . 12704) ("entry_count" . 217704)))

		(define ends "(pAdd C (pMul (natv Z) #8))")
		(define both-states (append (state-hyps "M") (map (λ (h) (case (car h) ((m) (cons 'mn (cdr h))) (else (cons 'sn (cdr h))))) (filter (λ (h) (memq (car h) '(m s))) (state-hyps "N")))))
		(define at-run "(M N A In Stop C Z U J H End Source K class)")
		(define here (order ends T (f "M" "change") P))
		(define F
			(add-decls F
				(append
					(list
						(stay "records" "U" "T" "C" "G" '(1 2) '(4 5) '((below 0 1 2) (above) (below 0 1 2) (above 4 5 6 7)))
						(stay "entries" "C" "E" "C" "G" '() '(2 3 4 5) '((below 0) (above 2 3) (below 0) (above 2 3 4 5 6 7)))
						(stay "changes" "J" "G" "C" "G" '(1 2 3 4) '() '((below 0 1 2 3 4) (below 4) (below 0 1 2 3 4) (above 6 7)))
						(stay "places" 82504 148040 "A" 234752'() '() '((below) (above 0 1 2 3) (below) (above 0 1 2 3 4 5 6 7))))
					(append (map (λ (x) (field-lemma (car x) (cdr x))) fields)
						(list
							(lemma 'lc_opened_regs 'local (append '((Q wff) (M N A S class) (bound a i x1 x2 set)) (append field-hyps '((r "Q → rl_regs M A S")))) "Q → rl_regs N A S"
								(list 'i2 (cat "Q → ym_window " T " #160 ⊆ rl_free A") '(rl_sub_then (!! rl_outer_in a i ap) (rl_free_outer nb))) (list 'i4 (cat "Q → ym_window " P " #16 ⊆ rl_free A") '(rl_sub_then (!! rl_outer_in a i (ya_apart_swap pa)) (rl_free_outer nb)))
								(list 'fr (cat "Q → " opened-windows " ⊆ rl_free A") (list 'yz_into_and (free-in (field-at 'open 'nb)) (list 'yz_into_and 'i2 (list 'yz_into_and (free-in (field-at 'pos 'nb)) '(yz_into_and i4 yz_into_none)))))
								'(rl_regs_same (iand mm mn) am r (ya_same_wider fr s)))
							(lemma 'lc_above_64 'local '((P H class)) "(pNat P ∧ pNat H) ∧ ¬ paLT P (pAdd H #64) → ¬ paLT P H" '(by lia :cert ((0 1))))
							(lemma 'lc_opened_order 'local
								(append '((Q wff) (M N A In Stop C Z U J H End Source K class) (bound k n set))
									(append both-states (list (list 'oe (cat "Q → " T " = lc_record_at U K")) '(k0 "Q → pNat K") (list 'on (cat "Q → " (f "N" "open") " = pAdd " T " blc_size_branch")))))
								(cat "Q → " here)
								(list 'w (cat "Q → " (laid-text "M")) '(lc_laid_where m b s)) (list 'w2 (cat "Q → " (laid-text "N")) '(lc_laid_where mn b sn)) '(ly "Q → lc_lay M A C U J Z K" (!! lc_laid k n m b s oe k0))
								(list 'n8 "pNat #8" (bkM-nat 8)) '(zm "pNat (natv Z) → pNat #8 → pNat (pMul (natv Z) #8)" pMulNat) (list 'cm (cat "pNat C → pNat (pMul (natv Z) #8) → pNat " ends) 'pAddNat) (list 'cu (cat "pNat C ∧ pNat (pMul (natv Z) #8) → ¬ paLT " ends " C") 'lc_add_up)
								'(ce "¬ paLT C (pAdd A blc_size_arena) → ¬ paLT C (pAdd A #234752)" Lid) (list 'hp (cat "(pNat " P " ∧ pNat H) ∧ ¬ paLT " P " (pAdd H #64) → ¬ paLT " P " H") 'lc_above_64)
								(list 'lo "lc_lay M A C U J Z K → ((pNat (pAdd A blc_size_arena) ∧ pNat (pAdd C (pMul (natv Z) u8))) ∧ pNat (lc_record_at U K)) ∧ ((¬ paLT (pAdd C (pMul (natv Z) u8)) C ∧ ¬ paLT (lc_record_at U K) U) ∧ ((¬ paLT U C ∧ ¬ paLT U (pAdd A blc_size_arena)) ∧ ((¬ paLT J (pAdd A blc_size_arena) ∧ ¬ paLT J C) ∧ ((¬ paLT (yp_field M A blf_change) (pAdd C (pMul (natv Z) u8)) ∧ ¬ paLT (yp_field M A blf_change) (lc_record_at U K)) ∧ (¬ paLT (yp_field M A blf_change) (pAdd A blc_size_arena) ∧ ¬ paLT (yp_field M A blf_change) C)))))" 'lc_lay_order)
								(list 'c1 (cat T " = lc_record_at U K → (pNat " T " ↔ pNat (lc_record_at U K))") '(by congr)) (list 'c2 (cat T " = lc_record_at U K → (paLT " T " U ↔ paLT (lc_record_at U K) U)") '(by congr))
								(list 'o1 (cat "Q → " (f "N" "open") " = pAdd " T " #160") 'on) (list 'c3 (cat (f "N" "open") " = pAdd " T " #160 → (paLT J " (f "N" "open") " ↔ paLT J (pAdd " T " #160))") '(by congr))
								(list 'z1 (cat "Q → (pNat " T " ∧ ¬ paLT " T " U) ∧ ¬ paLT J (pAdd " T " #160)") '(by taut ly lo oe c1 c2 o1 c3 w2))
								(list 'z2 (cat "Q → ((pNat " ends " ∧ ¬ paLT " ends " C) ∧ ¬ paLT C (pAdd A #234752)) ∧ ¬ paLT " P " H") '(by taut w n8 zm cm cu ce hp))
								'(by taut w z1 z2))
							(lemma 'lc_opened_apart 'local (list '(Q wff) '(A C E U T J G H P class) (list 'or (cat "Q → " O))) "Q → ya_apart T #160 A #234752 ∧ ya_apart A #234752 P #16"
								(list 'l1 (cat O " → ¬ paLT T (pAdd A #234752)") (by-lia '(0 1 2 3))) (list 'l2 (cat O " → ¬ paLT P (pAdd A #234752)") (by-lia '(0 1 2 3 4 5 6 7)))
								(list 'iand (list 'ya_apart_swap (list 'yv_apart_below (bkM-nat 234752) (bkM-nat 160) (nat "A") (nat "T") '(Lsyl l1 or))) (list 'yv_apart_below (bkM-nat 234752) (bkM-nat 16) (nat "A") (nat "P") '(Lsyl l2 or)))))))))

		# --All of it, from what holds behind the blocks
		(define opened (cat "lc_opened M N A H B C Z S " T " G I"))
		(define all-hyps (append both-states (list (list 'oe (cat "Q → " T " = lc_record_at U K")) '(k0 "Q → pNat K") (list 'od (cat "Q → " opened)))))
		(define ready-steps
			(list
				(list 'op (cat "Q → (ya_same_but M N (lc_opens M A " T ") ∧ " (f "N" "open") " = pAdd " T " blc_size_branch) ∧ " (f "N" "pos") " = pAdd H (pAdd I (Tb0 (Tb1 u1)))") (list 'by 'taut 'od (list 'lc_opened 'M 'N 'A 'H 'B 'C 'Z 'S (list 'yp_field 'M 'A 'blf_open) 'G 'I)))
				(list 'sw (cat "Q → ya_same_but M N " opened-windows) '(Lsyl (Lsyl anl anl) op)) (list 'ok (cat "Q → " here) '(!! lc_opened_order k n m b s mn sn oe k0 (Lsyl (Lsyl anr anl) op)))
				'(ar "Q → ya_area M A #234752" (lw_arena s b)) '(nb "Q → pNat A" (yz_nat b)) (list 'nt (cat "Q → pNat " T) '(by taut ok)) (list 'np (cat "Q → pNat " P) '(by taut ok))
				(list 'aa (cat "Q → ya_apart " T " #160 A #234752 ∧ ya_apart A #234752 " P " #16") '(lc_opened_apart ok)) (list 'ap (cat "Q → ya_apart " T " #160 A #234752") '(Lsyl anl aa)) (list 'pa (cat "Q → ya_apart A #234752 " P " #16") '(Lsyl anr aa))))
		(define ready '(m mn sw ar nb nt np ap pa))
		(define (kept x) (cat (f "N" x) " = " (f "M" x)))
		(define kept-text (let loop ((xs (map car fields))) (if (null? (cdr xs)) (kept (car xs)) (cat "(" (kept (car xs)) " ∧ " (loop (cdr xs)) ")"))))
		(define F
			(add-decls F
				(list
					(apply lemma
						(append
							(list 'lc_opened_keeps_regs 'local (append '((Q wff) (M N A In Stop C Z U J H End Source B S G I K R class) (bound k n a i x1 x2 set)) (append all-hyps '((r "Q → rl_regs M A R")))) "Q → rl_regs N A R")
							(append ready-steps (list (ilist '!! 'lc_opened_regs 'a 'i 'x1 'x2 (append ready '(r)))))))
					(apply lemma
						(append
							(list 'lc_opened_stays 'local (append '((Q wff) (M N A In Stop C Z U J H End Source B S G I K class) (bound k n t x v g e f r set)) all-hyps)
								(cat "Q → ((yv_alike M N U (lc_record_at U K) ∧ yv_alike M N C (pAdd C (pMul (natv Z) u8))) ∧ lc_past M N A J) ∧ " kept-text))
							(append ready-steps
								(list
									'(ly "Q → lc_lay M A C U J Z K" (!! lc_laid k n m b s oe k0)) '(pc "Q → yv_piece M C (yp_field M A blf_change)" (by taut ly (lc_lay M A C U J Z K))) '(p0 "Q → yv_piece M A (pAdd A blc_size_arena)" (by taut ly (lc_lay M A C U J Z K))) '(pg "Q → yv_piece M A (pAdd A #234752)" p0)
									(list 'a1 (cat "Q → yv_alike M N U " T) '(lc_stay_records m mn sw pc ok)) (list 'c1 (cat T " = lc_record_at U K → (yv_alike M N U " T " ↔ yv_alike M N U (lc_record_at U K))") '(by congr)) '(a2 "Q → yv_alike M N U (lc_record_at U K)" (by taut a1 oe c1))
									(list 'a3 (cat "Q → yv_alike M N C " ends) '(lc_stay_entries m mn sw pc ok)) '(a4 "Q → yv_alike M N J (yp_field M A blf_change)" (lc_stay_changes m mn sw pc ok))
									'(a5 "Q → yv_alike M N (pAdd A #82504) (pAdd A #148040)" (lc_stay_places m mn sw pg ok)) '(a6 "Q → yv_alike M N (pAdd A blf_places) (pAdd A blf_known)" a5)
									(list 'w (cat "Q → " (laid-text "M")) '(lc_laid_where m b s)) '(dv "yl_div blc_size_change J (yp_field M A blf_change) → yl_div #24 J (yp_field M A blf_change)" Lid)
									'(ng "Q → (pNat A ∧ pNat J) ∧ (pNat (yp_field M A blf_change) ∧ (yl_div #24 J (yp_field M A blf_change) ∧ ¬ paLT (yp_field M A blf_change) J))" (by taut w dv))
									(list 'pa0 "Q → lc_past M N A J" (list '!! 'lc_past_alike 't 'x 'k 'v 'g 'e 'f 'r 'ng 'a4 'a6 (cons 'lc_opened_change ready)))
									(list 'iand '(iand (iand a2 a3) pa0) (let loop ((xs (map car fields))) (let ((p (cons (sym "lc_opened_" (car xs)) ready))) (if (null? (cdr xs)) p (list 'iand p (loop (cdr xs))))))))))))))
		))
