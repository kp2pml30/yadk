# The writes of a row, 1 by 1: windows of the arena that no part of the state is in, and what `assign` writes
#
#   lc_laid                    the order of the tables from layer 1
#   lc_idle_WINDOW, lc_free_WINDOW, lc_spare_WINDOW    it is in `lc_idle`, leaves the registers, and leaves the labels
#   lc_assigned_FIELD          a field that `assign` leaves; lc_assigned_labels: the labels stay
(define-library (backend baseline proof loop-writes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-add)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof regs) free-in)
		(only (backend baseline proof regs-calls) field-at field-area outs place-at)
		(only (backend baseline proof labels-still) spared-field)
		(only (backend baseline proof loop-loose) le lt)
		(only (backend baseline proof loop-calm) change lay-parts)
		(only (backend baseline proof loop-facts) run)
		(prefix (only (backend baseline proof loop-facts) F) backend/baseline/proof/loop-facts:))
	(export F idle-windows idle-theorems)
	(begin
		(define F (unit "backend/baseline/proof/loop-writes"))
		(import-unit F backend/baseline/proof/loop-facts:F)
		(define cat string-append)
		(define dec number->string)
		(define (sym . s) (string->symbol (apply cat s)))
		(define (off f) (cat "(pAdd A #" (dec f) ")"))
		(define G (change "M"))
		(define run-of " In Stop C (natv Z) U J H End Source")
		(define where-is # of lc_where, with the places of a run
			(let ((w (λ (f) (cat "(yp_field M A blf_" f ")"))))
				(cat "(pNat A ∧ (pNat In ∧ (pNat Stop ∧ (pNat C ∧ pNat (natv Z))))) ∧ ((pNat U ∧ (pNat J ∧ (pNat H ∧ (pNat End ∧ (pNat " G " ∧ pNat " (w "pos") "))))) ∧ ((¬ paLT C (pAdd A blc_size_arena) ∧ ¬ paLT U (pAdd C (pMul (natv Z) #8))) ∧ ((¬ paLT " G " J ∧ ¬ paLT H " G
					") ∧ ((¬ paLT J " (w "open") " ∧ ¬ paLT End (pAdd H #64)) ∧ ((¬ paLT " (w "pos") " (pAdd H #64) ∧ ¬ paLT End " (w "pos") ") ∧ ((" (w "opens") " = U ∧ (" (w "out") " = H ∧ " (w "blocks") " = C)) ∧ (yl_div blc_size_change J " G " ∧ (pNat " (w "last_block") " ∧ ¬ paLT J U))))))))")))
		(define pieces "yv_piece M A (pAdd A blc_size_arena) ∧ yv_piece M C End")
		(define at-run (list '(m "Q → yi_memory M") '(b "Q → yb_bits u40 A") (list 's (cat "Q → yv_state M A" run-of))))

		# --Windows of the arena that are none of the state's: name, start, size
		(define idle-windows '(("way" 8 152) ("assign_frame" 15816 8) ("move_frame" 15952 8)))
		(define (window w) (cat "(ym_window " (off (cadr w)) " #" (dec (caddr w)) ")"))
		(define (idle-theorems w)
			(define lo (cadr w)) (define size (caddr w)) (define end (cat "(pAdd " (off lo) " #" (dec size) ")"))
			(list
				(lemma (sym "lc_idle_" (car w)) 'local '((Q wff) (A G class) (bound a set) (n "Q → pNat A ∧ pNat G")) (cat "Q → " (window w) " ⊆ lc_idle A G")
					(list 'nl (cat "pNat #" (dec lo)) (bkM-nat lo)) (list 'ns (cat "pNat #" (dec size)) (bkM-nat size)) (list 'na (cat "pNat A → pNat #" (dec lo) " → pNat " (off lo)) 'pAddNat)
					(list 'n1 (cat "Q → (pNat A ∧ pNat G) ∧ (pNat " (off lo) " ∧ pNat #" (dec size) ")") '(by taut n nl ns na))
					(if (< lo 12488) (list 'x (cat "pNat A → ¬ paLT " (off 12488) " " end) '(by lia)) (list 'x (cat "pNat A → ¬ paLT " (off lo) " " (off 12736) " ∧ ¬ paLT " (off 82504) " " end) '(iand (by lia) (by lia))))
					(list 'h (cat "Q → ¬ paLT " (off 12488) " " end " ∨ ((¬ paLT " (off lo) " " (off 12672) " ∧ ¬ paLT " (off 12680) " " end ") ∨ ((¬ paLT " (off lo) " " (off 12736) " ∧ ¬ paLT " (off 82504) " " end ") ∨ ¬ paLT " (off lo) " G))") '(by taut n x))
					'(!! lc_idle_in a n1 h))
				(lemma (sym "lc_free_" (car w)) 'local '((Q wff) (A class) (bound x1 x2 set) (b "Q → pNat A")) (cat "Q → " (window w) " ⊆ rl_free A") (free-in (list lo lo size (list-ref (field-at lo 'b) 3))))
				(lemma (sym "lc_spare_" (car w)) 'local '((Q wff) (A C Z O P R class) (bound a i j set) (b "Q → pNat A") (ly "Q → ll_lay A C Z O R") (np "Q → pNat P")) (cat "Q → ll_spared A C Z O P " (window w))
					(spared-field lo size 'b 'ly 'np))))

		# --The place of a name
		(define label-fields '(12664 12688 12488))
		(define (field-steps f)
			(define (s x) (sym x (dec f)))
			(define end (cat "(pAdd " (off f) " u8)"))
			(list
				(list (s "w") (cat "a ∈ ym_window " (off f) " u8 → pNat " (off f) " ∧ pNat u8 → (pNat a ∧ pNat " end ") ∧ (¬ paLT a " (off f) " ∧ paLT a " end ")") 'lc_window)
				(list (s "e") (cat "pNat A → ¬ paLT " (off 82504) " " end) '(by lia)) (list (s "n") (cat "pNat A → pNat " (off f)) (list 'lc_add_nat (bkM-nat f)))
				(list (s "t") (lt "a" end (off 82504)) 'lc_lt_le)
				(list (s "z") (cat "Q ∧ a ∈ ym_window X K → ¬ a ∈ ym_window " (off f) " u8") (list 'by 'taut 'pk (s "w") (s "e") (s "n") (s "t") 'n8 'np0 'tx))))
		(define same-pos "yp_field N A blf_pos = yp_field M A blf_pos")
		(define ends "(pAdd C (pMul (natv Z) u8))")
		(define F
			(add-decls F
				(append
					(foldr (λ (w r) (append (idle-theorems w) r)) '() idle-windows)
					(list
						(lemma 'lc_piece_cut 'local '((Q wff) (M X Y T class) (bound k n set) (h "Q → yv_piece M X Y") (n0 "Q → pNat X ∧ pNat T") (l "Q → ¬ paLT T X ∧ ¬ paLT Y T")) "Q → yv_piece M X T"
							'(w "(pNat T ∧ pNat X) ∧ ¬ paLT T X → ∃ k (finiteNat k ∧ pAdd X k = T)" (!! ya_behind k)) '(ir "pNat X → ¬ paLT X X" ordIrrefl)
							'(c "pAdd X k = T → (paLT Y (pAdd X k) ↔ paLT Y T)" (by congr))
							'(ar "Q ∧ (finiteNat k ∧ pAdd X k = T) → ya_area M X k" (yv_piece_by (Lsyl indNatCv (Lsyl anl anr)) (yz_lift h) (by taut n0) (by taut n0 ir) (by taut l c)))
							'(k0 "Q ∧ (finiteNat k ∧ pAdd X k = T) → ya_area M X k ∧ pAdd X k = T" (iand ar (Lsyl anr anr)))
							'(k1 "Q ∧ (finiteNat k ∧ pAdd X k = T) → ∃ n (ya_area M X n ∧ pAdd X n = T)" (by exi k0 k))
							'(k2 "Q → (∃ k (finiteNat k ∧ pAdd X k = T)) → ∃ n (ya_area M X n ∧ pAdd X n = T)" (!! opsElim k (exp k1)))
							'(k3 "Q → ∃ n (ya_area M X n ∧ pAdd X n = T)" (by taut k2 w n0 l)) '(k4 "Q → yv_piece M X T" k3) 'k4)
						(lemma 'lc_laid_where 'local (append '((Q wff) (M A In Stop C Z U J H End Source class)) at-run) (cat "Q → " where-is) '(lc_where m b s))
						(lemma 'lc_pieces 'local '((M A In Stop C Z U J H End Source class)) (cat "yv_state M A" run-of " → " pieces)
							(list 'p (cat "yv_state M A" run-of " → yv_piece M A (pAdd A #234752) ∧ yv_piece M C End") (list 'by 'taut (list 'yv_state 'M 'A 'In 'Stop 'C '(natv Z) 'U 'J 'H 'End 'Source) (list 'yv_parts 'M 'A 'In 'Stop 'C '(natv Z) 'U 'J 'H 'End))) 'p)
						(lemma 'lc_laid_at 'local (list '(Q wff) '(M A In Stop C Z U J H End K class) '(bound k n set) (list 'w (cat "Q → " where-is)) (list 'pp (cat "Q → " pieces)) '(o "Q → yp_field M A blf_open = lc_record_at U K") '(k0 "Q → pNat K")) "Q → lc_lay M A C U J Z K"
							'(c "yp_field M A blf_open = lc_record_at U K → (paLT J (yp_field M A blf_open) ↔ paLT J (lc_record_at U K))" (by congr))
							(list 't1 (le ends "U" "J") 'lc_le) (list 't2 (le ends "J" G) 'lc_le) (list 't3 (le "C" ends G) 'lc_le)
							'(t4 "pNat C ∧ pNat (pMul (natv Z) u8) → ¬ paLT (pAdd C (pMul (natv Z) u8)) C" lc_add_up) (list 'n8 "pNat u8" (bkM-nat 8)) '(n9 "pNat (natv Z) → pNat u8 → pNat (pMul (natv Z) u8)" pMulNat) '(n10 "pNat C → pNat (pMul (natv Z) u8) → pNat (pAdd C (pMul (natv Z) u8))" pAddNat)
							(list 't5 (le G "H" "(pAdd H #64)") 'lc_le) (list 't6 (le G "(pAdd H #64)" "End") 'lc_le) (list 'n64 "pNat #64" (bkM-nat 64)) '(t7 "pNat H ∧ pNat #64 → ¬ paLT (pAdd H #64) H" lc_add_up) '(n11 "pNat H → pNat #64 → pNat (pAdd H #64)" pAddNat)
							'(a1 "Q → ¬ paLT (yp_field M A blf_change) C" (by taut w n8 n9 n10 t4 t1 t2 t3)) '(a2 "Q → ¬ paLT End (yp_field M A blf_change)" (by taut w n64 n11 t7 t5 t6))
							(list 'pc (cat "Q → yv_piece M C " G) '(!! lc_piece_cut k n (Lsyl anr pp) (by taut w) (by taut a1 a2)))
							'(x1 "Q → (pNat A ∧ pNat C) ∧ (pNat U ∧ pNat J)" (by taut w)) (list 'x2 (cat "Q → pNat (natv Z) ∧ (pNat K ∧ pNat " G ")") '(by taut w k0))
							'(x3 "Q → ¬ paLT C (pAdd A blc_size_arena) ∧ ¬ paLT U (pAdd C (pMul (natv Z) u8))" (by taut w)) (list 'x4 (cat "Q → ¬ paLT J (lc_record_at U K) ∧ ¬ paLT " G " J") '(by taut w o c))
							(list 'x5 (cat "Q → yl_div blc_size_change J " G) '(by taut w))
							(list 'z (cat "Q → " lay-parts) '(iand (iand x1 x2) (iand (iand x3 x4) (iand x5 (iand (Lsyl anl pp) pc)))))
							'(y "Q → lc_lay M A C U J Z K" z) 'y)
						(lemma 'lc_laid 'local (append '((Q wff) (M A In Stop C Z U J H End Source K class) (bound k n set)) (append at-run '((o "Q → yp_field M A blf_open = lc_record_at U K") (k0 "Q → pNat K")))) "Q → lc_lay M A C U J Z K"
							'(!! lc_laid_at k n (lc_where m b s) (Lsyl lc_pieces s) o k0))
						(apply lemma
							(append
								(list 'lc_spared_in 'local '((Q wff) (A C Z O P R X K class) (bound a set) (nk "pNat K") (ly "Q → ll_lay A C Z O R") (np "Q → pNat P") (nx "Q → pNat X") (l "Q → ¬ paLT X (pAdd A #82504)") (u "Q → ¬ paLT (pAdd A #234752) (pAdd X K)"))
									"Q → ll_spared A C Z O P (ym_window X K)"
									(list 'lo "ll_lay A C Z O R → (((pNat A ∧ pNat C) ∧ (pNat Z ∧ pNat O)) ∧ pNat R) ∧ ((¬ paLT C (pAdd A #234752) ∧ ¬ paLT O (pAdd C (pMul Z u8))) ∧ paLT O R)" 'Lid) (list 'n8 "pNat u8" (bkM-nat 8))
									'(wi "a ∈ ym_window X K → pNat X ∧ pNat K → (pNat a ∧ pNat (pAdd X K)) ∧ (¬ paLT a X ∧ paLT a (pAdd X K))" lc_window)
									'(pk "Q ∧ a ∈ ym_window X K → (pNat A ∧ pNat X) ∧ ((pNat a ∧ pNat (pAdd X K)) ∧ (¬ paLT a X ∧ paLT a (pAdd X K)))" (by taut ly lo nx nk wi))
									(list 'np0 (cat "pNat A → pNat " (off 82504)) (list 'lc_add_nat (bkM-nat 82504))) (list 'tx0 (lt "a" (off 82504) "X") 'lc_lt_le)
									(list 'tx (cat "Q ∧ a ∈ ym_window X K → ¬ paLT a " (off 82504)) '(by taut pk l np0 tx0)))
								(append (foldr (λ (f r) (append (field-steps f) r)) '() label-fields)
									(list
										(list 'ns (cat "pNat A → pNat " (off 234752)) (list 'lc_add_nat (bkM-nat 234752))) (list 't1 (lt "a" "(pAdd X K)" (off 234752)) 'lc_lt_le) (list 't2 (lt "a" (off 234752) "C") 'lc_lt_le)
										'(ac "Q ∧ a ∈ ym_window X K → paLT a C" (by taut pk ly lo u ns t1 t2))
										'(n9 "pNat Z → pNat u8 → pNat (pMul Z u8)" pMulNat) '(n10 "pNat C → pNat (pMul Z u8) → pNat (pAdd C (pMul Z u8))" pAddNat) '(ad "pNat C ∧ pNat (pMul Z u8) → ¬ paLT (pAdd C (pMul Z u8)) C" lc_add_up)
										(list 't3 (lt "a" "C" "(pAdd C (pMul Z u8))") 'lc_lt_le) (list 't4 (lt "a" "(pAdd C (pMul Z u8))" "O") 'lc_lt_le)
										'(ao "Q ∧ a ∈ ym_window X K → paLT a O" (by taut pk ly lo ac n8 n9 n10 ad t3 t4))
										(list 'kp (cat "a ∈ ll_keep A C Z O P ↔ (a ∈ ym_window " (off 12664) " u8 ∨ (a ∈ ym_window " (off 12688) " u8 ∨ a ∈ ym_window " (off 12488) " u8)) ∨ ((¬ paLT a C ∧ paLT a (pAdd C (pMul Z u8))) ∨ (¬ paLT a O ∧ paLT a P))") 'll_keep_at)
										'(k "Q → a ∈ ym_window X K → ¬ a ∈ ll_keep A C Z O P" (exp (by taut kp z12664 z12688 z12488 ac ao)))
										'(!! ll_spared_of a k)))))
						(lemma 'lc_place_in_1 'local '((A X class)) "pNat A ∧ pNat X → ¬ paLT (pAdd (pAdd A #82504) (pMul X #16)) (pAdd A #82504)" '(by lia))
						(lemma 'lc_place_in_2 'local '((A X class)) "(pNat A ∧ pNat X) ∧ paLT X #4096 → ¬ paLT (pAdd A #234752) (pAdd (pAdd (pAdd A #82504) (pMul X #16)) #16)" '(by lia :cert ((0 16))))
						(lemma 'lc_place_spared 'local '((Q wff) (A C Z O P R X class) (bound a set) (ly "Q → ll_lay A C Z O R") (np "Q → pNat P") (x "Q → pNat X ∧ paLT X u1000")) "Q → ll_spared A C Z O P (ym_window (yp_place_of A X) u10)"
							'(lo "ll_lay A C Z O R → (((pNat A ∧ pNat C) ∧ (pNat Z ∧ pNat O)) ∧ pNat R) ∧ ((¬ paLT C (pAdd A #234752) ∧ ¬ paLT O (pAdd C (pMul Z u8))) ∧ paLT O R)" Lid) '(na "Q → (pNat A ∧ pNat X) ∧ paLT X #4096" (by taut ly lo x))
							(list 'n1 "pNat #82504" (bkM-nat 82504)) (list 'n2 "pNat #16" (bkM-nat 16)) '(n3 "pNat A → pNat #82504 → pNat (pAdd A #82504)" pAddNat) '(n4 "pNat X → pNat #16 → pNat (pMul X #16)" pMulNat) '(n5 "pNat (pAdd A #82504) → pNat (pMul X #16) → pNat (pAdd (pAdd A #82504) (pMul X #16))" pAddNat)
							'(n6 "Q → pNat (pAdd (pAdd A #82504) (pMul X #16))" (by taut na n1 n2 n3 n4 n5))
							'(!! lc_spared_in a n2 ly np n6 (Lsyl lc_place_in_1 (Lsyl anl na)) (Lsyl lc_place_in_2 na)))

						# --`assign`
						(let ((fields '(next pos)))
							(define (kept f) (let ((n (if (eq? f 'next) 8 12672))) (list 'rl_get_same '(iand mm (yz_left k)) (field-area n 'ar 'b) '(yz_right k) (outs (field-at n 'b) (list (place-at 'pl) (field-at 'change 'b)) 'outer))))
							(lemma 'lc_assigned_fields 'local '((Q wff) (M N A X W V class) (bound x1 x2 set) (mm "Q → yi_memory M") (ar "Q → ya_area M A blc_size_arena") (x "Q → sx_isNat X ∧ paLT (natv X) u1000") (asg "Q → yp_assigned M N A (yp_place_of A (natv X)) W V")
									(o "Q → yp_open M A → ya_apart (yp_field M A blf_change) #24 A blc_size_arena"))
								(cat "Q → yp_field N A blf_next = yp_field M A blf_next ∧ " same-pos)
								'(b "Q → pNat A" (Lsyl yp_base ar)) '(pl "Q → yp_place A (yp_place_of A (natv X))" (Lsyl rl_at_place (iand b x)))
								'(k "Q → yi_memory N ∧ ya_same_but M N (rl_assign_writes A (yp_place_of A (natv X)))" (!! rl_assigned_in x1 x2 asg o))
								(list 'iand (kept 'next) (kept 'pos))))
						(lemma 'lc_assigned_labels 'local '((Q wff) (M N A H B C Z S X W V class) (bound a i j set) (mm "Q → yi_memory M") (ar "Q → ya_area M A blc_size_arena") (x "Q → pNat X ∧ paLT X u1000") (asg "Q → yp_assigned M N A (yp_place_of A X) W V")
								(st "Q → ll_state M A H B C (natv Z) S") (ps "Q → yp_field N A blf_pos = yp_field M A blf_pos") (gn "Q → pNat (yp_field M A blf_change)") (ge "Q → ¬ paLT (yp_field M A blf_change) (pAdd C (pMul (natv Z) u8))") (gh "Q → ¬ paLT H (pAdd (yp_field M A blf_change) #24)"))
							"Q → ll_state N A H B C (natv Z) S ∧ ll_less N (yp_field N A blf_pos) S M (yp_field M A blf_pos) S H B C (natv Z)"
							'(su "ll_state M A H B C (natv Z) S → (is_set S ∧ ll_ground M A H B C (natv Z)) ∧ (ll_near H (yp_field M A blf_pos) ∧ ll_inv M H (yp_field M A blf_pos) C (natv Z) S (natv Z))" Lid)
							'(g0 "Q → ya_area M A blc_size_arena ∧ ll_ground M A H B C (natv Z)" (by taut ar st su))
							'(ft "yi_memory M ∧ (ya_area M A blc_size_arena ∧ ll_ground M A H B C (natv Z)) → (yb_bits u40 (yp_field M A blf_pos) ∧ yb_bits u40 H) ∧ ((pNat (yp_field M A blf_pos) ∧ pNat H) ∧ ll_lay A C (natv Z) H (yp_field M A blf_pos))" ll_facts)
							'(ly "Q → ll_lay A C (natv Z) H (yp_field M A blf_pos)" (by taut mm g0 ft)) '(np "Q → pNat (yp_field M A blf_pos)" (by taut mm g0 ft)) '(b "Q → pNat A" (Lsyl yp_base ar))
							'(mu "yp_assigned M N A (yp_place_of A X) W V → yi_memory N" (Lsyl anl (Lsyl anl Lid)))
							(list 's "Q → ya_same_but M N (union_class (ym_window (yp_place_of A X) u10) (union_class (ym_window (pAdd A blf_change) u8) (union_class (ym_window (yp_field M A blf_change) #24) empty_class)))" '(Lsyl (!! lc_assigned_but a) asg))
							(list 'w1 "Q → ll_spared A C (natv Z) H (yp_field M A blf_pos) (ym_window (pAdd A #12648) #8)" (spared-field 12648 8 'b 'ly 'np))
							(list 'w2 "Q → ll_spared A C (natv Z) H (yp_field M A blf_pos) (ym_window (yp_field M A blf_change) #24)" (list 'll_spared_between (bkM-nat 24) 'ly 'np 'gn 'ge 'gh))
							'(w "Q → ll_spared A C (natv Z) H (yp_field M A blf_pos) (union_class (ym_window (yp_place_of A X) u10) (union_class (ym_window (pAdd A blf_change) u8) (union_class (ym_window (yp_field M A blf_change) #24) empty_class)))"
								(ll_spared_and (!! lc_place_spared a ly np x) (ll_spared_and w1 (ll_spared_and w2 ll_spared_none))))
							'(c1 "yp_field N A blf_pos = yp_field M A blf_pos → (pNat (yp_field N A blf_pos) ↔ pNat (yp_field M A blf_pos))" (by congr)) '(c2 "yp_field N A blf_pos = yp_field M A blf_pos → (paLT (yp_field N A blf_pos) (yp_field M A blf_pos) ↔ paLT (yp_field M A blf_pos) (yp_field M A blf_pos))" (by congr))
							'(c3 "yp_field N A blf_pos = yp_field M A blf_pos → (ll_near H (yp_field N A blf_pos) ↔ ll_near H (yp_field M A blf_pos))" (by congr)) '(ir "pNat (yp_field M A blf_pos) → ¬ paLT (yp_field M A blf_pos) (yp_field M A blf_pos)" ordIrrefl)
							'(ll_still (iand mm (Lsyl mu asg)) g0 s w (by taut np ps c1) (by taut np ps c2 ir) st (by taut st su ps c3)))))))
		))
