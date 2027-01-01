# The cells of the tables `reads`, `moves` and `late`, and what the loops of `arguments` have in them. For each of these tables T
#
#   ag_T_here ag_T_other   a store to the cell J: what is there, and that another one stays
#   ag_T_kept              a cell stays where nothing of the table is written
#   ag_T_into              the cell J is in `ag_tables`, which is all that the loops write beside the output
#
#   ag_stack M P L        the list L with its last one in the cell 0 of the table at P
#   ag_queue M P N L       the list L with its last one in the cell in front of N
#   ag_reading M A S T     `reads` holds how many moves of S and T read each register
(define-library (backend baseline proof args-cells)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-add bkM-mul bkM-suc)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof regs-calls) field-at in-arena outs not-below)
		(only (backend baseline proof regs-back) cell-at)
		(only (backend baseline proof regs-emits) numeral)
		(prefix (only (backend baseline proof args-tally) F) backend/baseline/proof/args-tally:)
		(prefix (only (backend baseline proof regs-contracts) F) backend/baseline/proof/regs-contracts:))
	(export F tables)
	(begin
		(define F (unit "backend/baseline/proof/args-cells"))
		(import-unit F backend/baseline/proof/args-tally:F)
		(import-unit F backend/baseline/proof/regs-contracts:F)
		(define cat string-append)
		(define (sym . s) (string->symbol (apply cat s)))
		(define len "(natv (list_len L))")

		(def F local ag_word ((X class)) class "pAdd (pMul (natv (sx_arg1 X)) u10) (natv (sx_arg2 X))")
		(def F local ag_stack ((M P L class) (dummy i set)) wff (cat "∀ i (sx_isNat i ∧ paLT (natv i) " len " → yw_get M (pAdd P (pMul (natv i) u8)) = ag_word (ag_at L i))"))
		(def F local ag_queue ((M P N L class) (dummy i j set)) wff
			(cat "∀ i ∀ j ((sx_isNat i ∧ paLT (natv i) " len ") ∧ (pNat j ∧ pAdd j (ms (natv i)) = N) → yw_get M (pAdd P (pMul j u8)) = ag_word (ag_at L i))"))
		(def F local ag_reading ((M A S T class) (dummy b set)) wff "∀ b (sx_isNat b ∧ paLT (natv b) u10 → yw_get M (pAdd (pAdd A blf_reads) (pMul (natv b) u8)) = ag_sum S T b)")

		(define tables '(("reads" 13240 16) ("moves" 13048 12) ("late" 13144 12)))
		(define (below n bits lt) (list 'yz_range_below (bkM-nat (- n 1)) (bkM-suc (- n 1)) bits lt))
		(define (table-theorems t)
			(define name (car t))
			(define off (cadr t))
			(define n (caddr t))
			(define base (cat "(pAdd A blf_" name ")"))
			(define (cell j) (cat "(pAdd " base " (pMul " j " u8))"))
			(define (index v j) (list v (cat "Q → pNat " j " ∧ paLT " j " " (numeral n))))
			(define word (sym "ag_word_" name))
			(define (place bits lt) (cell-at off 0 (- n 1) 'b (below n bits lt)))
			(list
				(lemma word 'local '((X class)) (cat "pNat X ∧ paLT X " (numeral n) " → yb_bits u40 X")
					(list 'a (cat "pNat X → paLT X " (numeral n) " → paLT X u10000000000000000") '(by lia :cert ((0 1)))) '(b "pNat X ∧ paLT X u10000000000000000 → yb_bits u40 X" rl_word) '(by taut a b))
				(lemma (sym "ag_apart_" name) 'local '((A H J class)) (cat "(pNat A ∧ (pNat H ∧ pNat J)) ∧ ¬ J = H → ya_apart " (cell "H") " u8 " (cell "J") " u8")
					(list 'k (cat "pNat blf_" name " ∧ pNat u8") (list 'iani (bkM-nat off) (bkM-nat 8))) (list 'a (cat "pNat A → pNat blf_" name " → pNat " base) 'pAddNat)
					'(b1 "pNat H → pNat u8 → pNat (pMul H u8)" pMulNat) '(b2 "pNat J → pNat u8 → pNat (pMul J u8)" pMulNat)
					(list 'd1 (cat "pNat " base " → pNat (pMul H u8) → pNat " (cell "H")) 'pAddNat) (list 'd2 (cat "pNat " base " → pNat (pMul J u8) → pNat " (cell "J")) 'pAddNat)
					'(o "pNat J ∧ pNat H → ¬ paLT H J → J = H ∨ paLT J H" rl_order)
					(list 'e1 (cat "(pNat " base " ∧ (pNat H ∧ pNat J)) ∧ paLT H J → ¬ paLT " (cell "J") " (pAdd " (cell "H") " u8)") 'rl_entry_before)
					(list 'e2 (cat "(pNat " base " ∧ (pNat J ∧ pNat H)) ∧ paLT J H → ¬ paLT " (cell "H") " (pAdd " (cell "J") " u8)") 'rl_entry_before)
					(list 'by 'taut 'k 'a 'b1 'b2 'd1 'd2 'o 'e1 'e2 (list 'ya_apart (list 'pAdd (list 'pAdd 'A (list (sym "blf_" name))) '(pMul H (u8))) '(u8) (list 'pAdd (list 'pAdd 'A (list (sym "blf_" name))) '(pMul J (u8))) '(u8))))
				(lemma (sym "ag_" name "_area") 'local (list '(Q wff) '(M A J class) '(a "Q → ya_area M A blc_size_arena") (index 'j "J")) (cat "Q → ya_area M " (cell "J") " u8")
					'(b "Q → pNat A" (Lsyl yp_base a)) (list 'w "Q → yb_bits u40 J" (list 'Lsyl word 'j)) (in-arena (place 'w '(yz_right j)) 'a))
				(lemma (sym "ag_" name "_here") 'local (list '(Q wff) '(M N A J V S class) '(a "Q → ya_area M A blc_size_arena") (index 'j "J") '(n "Q → yi_memory N") '(s "Q → ya_same_but M N S") (list 'w (cat "Q → ya_word N " (cell "J") " u8 V")))
					(cat "Q → yw_get N " (cell "J") " = V")
					(list 'r (cat "Q → ya_area N " (cell "J") " u8") (list 'ya_area_same 's (list (sym "ag_" name "_area") 'a 'j)))
					(list 'g (cat "yi_memory N ∧ ya_area N " (cell "J") " u8 → ya_word N " (cell "J") " u8 V → yw_get N " (cell "J") " = V") 'yp_get) '(by taut g n r w))
				(lemma (sym "ag_" name "_other") 'local
					(list '(Q wff) '(M N A I J W class) '(a "Q → ya_area M A blc_size_arena") '(m "Q → yi_memory M ∧ yi_memory N") (index 'i "I") (index 'j "J") '(d "Q → ¬ I = J")
						(list 's (cat "Q → ya_same_but M N (union_class (ym_window " (cell "J") " u8) W)")) (list 'o (cat "Q → ya_out W " (cell "I") " u8")))
					(cat "Q → yw_get N " (cell "I") " = yw_get M " (cell "I"))
					'(b "Q → pNat A" (Lsyl yp_base a)) (list 'p (cat "Q → ya_apart " (cell "J") " u8 " (cell "I") " u8") (list 'Lsyl (sym "ag_apart_" name) '(by taut b i j d)))
					(list 'rl_get_same 'm (list (sym "ag_" name "_area") 'a 'i) 's '(ya_out_and p o)))
				(lemma (sym "ag_" name "_kept") 'local
					(list '(Q wff) '(M N A I W class) '(a "Q → ya_area M A blc_size_arena") '(m "Q → yi_memory M ∧ yi_memory N") (index 'i "I") '(s "Q → ya_same_but M N W") (list 'o (cat "Q → ya_out W " (cell "I") " u8")))
					(cat "Q → yw_get N " (cell "I") " = yw_get M " (cell "I")) (list 'rl_get_same 'm (list (sym "ag_" name "_area") 'a 'i) 's 'o))))
		(define F (add-decls F (foldr (λ (t r) (append (table-theorems t) r)) '() tables)))

		# --All that the loops write beside the output
		(define (window name size) (cat "(ym_window (pAdd A blf_" name ") " (numeral size) ")"))
		(define parts '(("reads" 13240 128) ("moves" 13048 96) ("late" 13144 96) ("count" 13032 8) ("late_count" 13040 8)))
		(def F local ag_tables ((A class)) class (foldr (λ (p r) (cat "union_class " (window (car p) (caddr p)) " (" r ")")) "empty_class" parts))
		(define (behind name here) (let loop ((ps parts)) (if (equal? (car (car ps)) name) here (list 'yz_into_next (loop (cdr ps))))))
		(define F
			(add-decls F
				(append
					(map
						(λ (t)
							(define name (car t))
							(define n (caddr t))
							(define size (* 8 n))
							(lemma (sym "ag_" name "_into") 'local (list '(Q wff) '(A J class) '(b "Q → pNat A") (list 'j (cat "Q → pNat J ∧ paLT J " (numeral n)))) (cat "Q → ym_window (pAdd (pAdd A blf_" name ") (pMul J u8)) u8 ⊆ ag_tables A")
								(list 'k (cat "pNat blf_" name) (bkM-nat (cadr t))) (list 'a (cat "pNat A → pNat blf_" name " → pNat (pAdd A blf_" name ")") 'pAddNat) (list 'p (cat "Q → pNat (pAdd A blf_" name ")") '(by taut b k a))
								(list 'w "Q → yb_bits u40 J" (list 'Lsyl (sym "ag_word_" name) 'j))
								(behind name
									(list 'yz_into_here (list 'iani (bkM-nat size) (bkM-nat 8)) (bkM-add (- size 8) 8) (not-below size size)
										(list 'ya_off_add (bkM-add 0 0) (bkM-add 0 (- size 8)) '(ya_off_here p) (list 'ya_range_mul (bkM-nat 8) (bkM-mul 0 8) (bkM-mul (- n 1) 8) (below n 'w '(yz_right j))))))))
						tables)
					(map
						(λ (name) (lemma (sym "ag_" name "_into") 'local '((Q wff) (A class) (b "Q → pNat A")) (cat "Q → ym_window (pAdd A blf_" name ") u8 ⊆ ag_tables A")
							(behind name '(yz_always yp_left))))
						'("count" "late_count")))))
		))
