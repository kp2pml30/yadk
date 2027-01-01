# What a row needs of layer 1, in the form in which the frame has it
#
#   lc_past_then               2 writes one after the other
#   lc_where                   where the tables are, at each block; lc_laid gives `lc_lay` of it
#   lc_way_idle, lc_call_idle  the way to the row and the return address of a call are in `lc_idle` and leave the registers
(define-library (backend baseline proof loop-facts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-add)
		(only (backend baseline proof number-proofs) num)
		(only (backend baseline proof facts) number-of field)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof safe) fact-theorem)
		(only (backend baseline proof formulas) add-decls run-names)
		(only (backend baseline proof states) all-of)
		(only (backend baseline proof regs) free-in)
		(only (backend baseline proof regs-calls) field-at)
		(only (backend baseline proof loop-loose) in-A arena-end number off-le nat-field le)
		(only (backend baseline proof loop-calm) change lay-parts)
		(prefix (only (backend baseline proof loop-way) F) backend/baseline/proof/loop-way:)
		(prefix (only (backend baseline proof loop-rest) F) backend/baseline/proof/loop-rest:))
	(export F run field-text call-writes)
	(begin
		(define F (unit "backend/baseline/proof/loop-facts"))
		(import-unit F backend/baseline/proof/loop-way:F)
		(import-unit F backend/baseline/proof/loop-rest:F)
		(define cat string-append)
		(define dec number->string)
		(define (sym . s) (string->symbol (apply cat s)))
		(define run (foldr (λ (x r) (cat " " (symbol->string x) r)) "" run-names))

		# --2 writes
		(define (place x) (cat "(yp_place_of A " x ")"))
		(define (gen m) (cat "(yp_field " m " A blf_gen)"))
		(define (behind m) (cat "(word_below u1000 x ∧ (yl_div blc_size_change J t ∧ ¬ paLT " (change m) " t))"))
		(define (was m) (cat "lc_was " m " t " (change m) " " (place "x") " k v"))
		(define (places m n) (cat "(" (behind m) " ∧ " (was n) " → " (was m) ")"))
		(define (gens m n) (cat "(¬ paLT g " (gen m) " ∧ lc_aged " m " A J g → lc_aged " n " A J g)"))
		(define (past m n) (cat "¬ paLT " (change n) " " (change m) " ∧ ((yp_open " m " A → ∀ t ∀ x ∀ k ∀ v " (places m n) ") ∧ ∀ g " (gens m n) ")"))
		(define (given-past s m n) # from the hypothesis S
			(list
				(list (sym s "p") (cat "Q → " (past m n)) (sym s))
				(list (sym s "w") (cat "∀ t ∀ x ∀ k ∀ v " (places m n) " → " (places m n)) '(Lsyl (!! eal v) (Lsyl (!! eal k) (Lsyl (!! eal x) (!! eal t)))))
				(list (sym s "g") (cat "∀ g " (gens m n) " → " (gens m n)) '(!! eal g))))
		(define F
			(add-decls F
				(list
					(apply lemma
						(append
							(list 'lc_past_then 'local
								(list '(Q wff) '(M N O A J class) '(bound t x k v g j set) '(h "Q → lc_past M N A J") '(l "Q → lc_past N O A J") (list 'n (cat "Q → (pNat J ∧ pNat " (change "M") ") ∧ (pNat " (change "N") " ∧ pNat " (change "O") ")"))
									(list 'e (cat "Q → " (gen "N") " = " (gen "M"))) '(op "Q → yp_open M A → yp_open N A"))
								"Q → lc_past M O A J")
							(append (given-past "h" "M" "N")
								(append (given-past "l" "N" "O")
									(list
										'(dv "yl_div blc_size_change J t → yl_div #24 J t" Lid) '(tn "pNat J → yl_div #24 J t → pNat t ∧ ¬ paLT t J" (!! lc_div_low j))
										(list 'u1 (le "t" (change "M") (change "N")) 'lc_le) (list 'u2 (le (change "M") (change "N") (change "O")) 'lc_le)
										(list 'b1 (cat "Q → ¬ paLT " (change "O") " " (change "M")) '(by taut hp lp n u2))
										(list 'bh (cat "Q → " (behind "M") " → " (behind "N")) '(by taut n hp dv tn u1))
										(list 'w1 (cat "Q ∧ yp_open M A → " (places "M" "O")) '(by taut hp lp op hw lw bh))
										(list 'c (cat (gen "N") " = " (gen "M") " → (paLT g " (gen "N") " ↔ paLT g " (gen "M") ")") '(by congr))
										(list 'g1 (cat "Q → " (gens "M" "O")) '(by taut hp lp hg lg e c))
										(list 'w2 (cat "Q ∧ yp_open M A → ∀ t ∀ x ∀ k ∀ v " (places "M" "O")) '(!! iald t (!! iald x (!! iald k (!! iald v w1)))))
										(list 'z (cat "Q → " (past "M" "O")) '(iand b1 (iand (exp w2) (!! iald g g1))))
										'z))))))))

		# --Where things are
		(define (at f) (list 'yw_get 'M (list 'pAdd 'A (num (field f)))))
		(define (same a b) (list 'wceq a b))
		(define (up x y) (list 'wn (list 'paLT x y))) # not below
		(define (nats xs) (all-of (map (λ (x) (list 'pNat x)) xs)))
		(define size (num (number-of "blc_size_arena")))
		(define where
			(list
				(nats '(A In Stop Blocks Count)) (nats (list 'Opens 'Opens_end 'Out 'End (at "change") (at "pos")))
				(list 'wa (up 'Blocks (list 'pAdd 'A size)) (up 'Opens (list 'pAdd 'Blocks (list 'pMul 'Count (num 8)))))
				(list 'wa (up (at "change") 'Opens_end) (up 'Out (at "change")))
				(list 'wa (up 'Opens_end (at "open")) (up 'End (list 'pAdd 'Out (num 64))))
				(list 'wa (up (at "pos") (list 'pAdd 'Out (num 64))) (up 'End (at "pos")))
				(list 'wa (same (at "opens") 'Opens) (list 'wa (same (at "out") 'Out) (same (at "blocks") 'Blocks)))
				(list 'wa (list 'yl_div (num 24) 'Opens_end (at "change")) (list 'wa (list 'pNat (at "last_block")) (up 'Opens_end 'Opens)))))
		(define (hidden d) (ilist (car d) (cadr d) 'local (cdddr d)))
		(define F
			(add-decls F
				(list
					(hidden (fact-theorem 'lc_where 'next '((1 A 64)) '() where))
					(hidden (fact-theorem 'lc_room_const 'sink_const '((1 A 64)) '() (list (up 'Out (list 'pAdd (at "change") (num 24))))))
					)))

		(define (field-text m f) (cat "(yw_get " m " (pAdd A #" (dec (field f)) "))"))
		(define (call-writes f) (cat "(ym_window (pAdd A #" (dec f) ") u8)"))
		))
