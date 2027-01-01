# The loop `clear-reads`
#
#   ag_clearing M D A J    since the memory D only the tables of `arguments` were written, and the cells of `reads` below J are 0
#   ag_clear_none, ag_clear_next     it holds at the start, and after a round
(define-library (backend baseline proof args-clear)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof args-paths) round-theorems)
		(prefix (only (backend baseline proof args-cells) F) backend/baseline/proof/args-cells:)
		(prefix (only (backend baseline proof args-paths) F) backend/baseline/proof/args-paths:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/args-clear"))
		(import-unit F backend/baseline/proof/args-cells:F)
		(import-unit F backend/baseline/proof/args-paths:F)
		(define cat string-append)
		(define (cell m j) (cat "yw_get " m " (pAdd (pAdd A blf_reads) (pMul " j " u8))"))
		(define (clear m top j) (cat "pNat " j " ∧ paLT " j " " top " → " (cell m j) " = mz"))
		(define (known j) (cat "((yi_memory D ∧ ya_same_but D M (ag_tables A)) ∧ pNat X) ∧ ∀ " j " (" (clear "M" "X" j) ")"))
		(def F local ag_clearing ((M D A X class) (dummy j set)) wff (known "j"))
		(define here "(Q ∧ (pNat j ∧ paLT j (pAdd J u1)))")
		(define F
			(add-decls F
				(list
					(lemma 'ag_clear_at 'local '((M D A X class) (j set) (bound x set)) (cat "ag_clearing M D A X → " (clear "M" "X" "j"))
						(list 'o (cat "ag_clearing M D A X → " (known "x")) 'Lid) (list 'p (cat "ag_clearing M D A X → ∀ x (" (clear "M" "X" "x") ")") '(yz_right o)) '(by inst p j))
					(lemma 'ag_clear_same 'local '((M D A X class) (bound x set)) "ag_clearing M D A X → (yi_memory D ∧ ya_same_but D M (ag_tables A)) ∧ pNat X"
						(list 'o (cat "ag_clearing M D A X → " (known "x")) 'Lid) '(yz_left o))
					(lemma 'ag_clear_none 'local '((Q wff) (D A class) (m "Q → yi_memory D")) "Q → ag_clearing D D A mz"
						'(e "Q → empty_class ⊆ ag_tables A" yz_into_none) '(s "Q → ya_same_but D D (ag_tables A)" (ya_same_wider e ya_same_here)) '(z "pNat mz" pZeroNat) '(n "pNat j → ¬ paLT j mz" (by lia))
						(list 'v (cat "Q → (" (clear "D" "mz" "j") ")") '(by taut n)) (list 'al (cat "Q → ∀ j (" (clear "D" "mz" "j") ")") '(!! iald j v)) '(iand (iand (iand m s) (La1i z)) al))
					(lemma 'ag_clear_next 'local
						'((Q wff) (M N D A J class) (m "Q → yi_memory M") (a "Q → ya_area M A blc_size_arena") (i "Q → ag_clearing M D A J") (l "Q → paLT J u10") (n "Q → yi_memory N")
							(s "Q → ya_same_but M N (union_class (ym_window (pAdd (pAdd A blf_reads) (pMul J u8)) u8) empty_class)") (w "Q → ya_word N (pAdd (pAdd A blf_reads) (pMul J u8)) u8 mz"))
						"Q → ag_clearing N D A (pAdd J u1)"
						'(b "Q → pNat A" (Lsyl yp_base a)) '(i0 "ag_clearing M D A J → (yi_memory D ∧ ya_same_but D M (ag_tables A)) ∧ pNat J" (!! ag_clear_same x))'(h "Q → (yi_memory D ∧ ya_same_but D M (ag_tables A)) ∧ pNat J" (Lsyl i0 i))
						'(jn "Q → pNat J ∧ paLT J u10" (by taut h l)) '(t "Q → ya_same_but D N (ag_tables A)" (yz_same_into (yz_right (yz_left h)) s rl_refl (yz_into_and (ag_reads_into b jn) yz_into_none)))
						(list 'u1 "pNat u1" (bkM-nat 1)) '(ad "pNat J → pNat u1 → pNat (pAdd J u1)" pAddNat) '(jx "Q → pNat (pAdd J u1)" (by taut h ad u1))
						(list 'g (cat "ag_clearing M D A J → " (clear "M" "J" "j")) '(!! ag_clear_at x))
						'(f "(pNat j ∧ pNat J) ∧ ¬ paLT j J → J = j ∨ paLT J j" rl_from) '(f2 "(pNat j ∧ pNat J) ∧ paLT j (pAdd J u1) → ¬ paLT J j" (by lia :cert ((0 1))))
						'(f3 "((pNat j ∧ pNat J) ∧ paLT j (pAdd J u1)) ∧ paLT J u10 → paLT j u10" (by lia :cert ((0 1) (1 1))))
						'(q "J = j → j = J" Teqcom)
						(list 'jr (cat "(" here " ∧ ¬ j = J) → pNat j ∧ paLT j u10") '(by taut f3 jn)) (list 'jj (cat "(" here " ∧ ¬ j = J) → pNat J ∧ paLT J u10") '(by taut jn)) (list 'ne (cat "(" here " ∧ ¬ j = J) → ¬ j = J") 'anr)
						(list 'o (cat "(" here " ∧ ¬ j = J) → " (cell "N" "j") " = " (cell "M" "j")) '(ag_reads_other (yz_lift (yz_lift a)) (yz_lift (yz_lift (iand m n))) jr jj ne (yz_lift (yz_lift s)) ya_out_none))
						(list 'z (cat "(" here " ∧ ¬ j = J) → " (cell "M" "j") " = mz") '(by taut g i f f2 h q)) (list 'r1 (cat "(" here " ∧ ¬ j = J) → " (cell "N" "j") " = mz") '(mEqTrd o z))
						(list 'hr (cat "Q → " (cell "N" "J") " = mz") '(ag_reads_here a jn n s w)) (list 'c (cat "j = J → (" (cell "N" "j") " = mz ↔ " (cell "N" "J") " = mz)") '(by congr))
						(list 'v (cat "Q → (" (clear "N" "(pAdd J u1)" "j") ")") '(by taut r1 hr c)) (list 'al (cat "Q → ∀ j (" (clear "N" "(pAdd J u1)" "j") ")") '(!! iald j v))
						'(iand (iand (iand (yz_left (yz_left h)) t) jx) al)))))
		(define F (add-decls F (round-theorems 'clear_reads '(X1 M) '(ag_clearing M D A X1) '(D) '())))
		))
