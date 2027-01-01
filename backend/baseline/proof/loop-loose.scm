# Two sets of addresses that the blocks of a row may write, and which words stay then
#
#   lc_idle, lc_loose          what any block may write, and what `assign` may write too
#   lc_SET_in                  a window is in the set; lc_SET_alike: the words of a range stay, if it is none of the set's, as lc_SET_RANGE and lc_SET_high say; lc_SET_beside: it is beside the set
(define-library (backend baseline proof loop-loose)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (backend baseline proof facts) field)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof regs-calls) not-below)
		(prefix (only (backend baseline proof labels-end) F) backend/baseline/proof/labels-end:)
		(prefix (only (backend baseline proof log) F) backend/baseline/proof/log:)
		(prefix (only (backend baseline proof regs-contracts) F) backend/baseline/proof/regs-contracts:))
	(export F in-A arena-end number off-le nat-field le lt avoids within body e8 idle loose quiet tables kit set-text)
	(begin
		(define F (unit "backend/baseline/proof/loop-loose"))
		(import-unit F backend/baseline/proof/labels-end:F)
		(import-unit F backend/baseline/proof/log:F)
		(import-unit F backend/baseline/proof/regs-contracts:F)
		(define cat string-append)
		(define (sym . s) (string->symbol (apply cat s)))
		(define (in-A f) (if (equal? f "size") "(pAdd A blc_size_arena)" (cat "(pAdd A blf_" f ")")))
		(define arena-end (in-A "size"))
		(define (number f) (if (equal? f "size") 234752 (field (list->string (map (λ (c) (if (eqv? c #\_) #\- c)) (string->list f))))))
		(define (nat-field f) (list (sym "n_" f) (cat "pNat A → pNat " (in-A f)) (list 'lc_add_nat (bkM-nat (number f)))))
		(define (le x y z) (cat "((pNat " x " ∧ pNat " y ") ∧ pNat " z ") ∧ (¬ paLT " y " " x " ∧ ¬ paLT " z " " y ") → ¬ paLT " z " " x))
		(define (lt a t x) (cat "((pNat " a " ∧ pNat " t ") ∧ pNat " x ") ∧ (paLT " a " " t " ∧ ¬ paLT " x " " t ") → paLT " a " " x))
		(define e8 (list 'e8 "pNat u8" (bkM-nat 8)))
		# the field HIGH is not below LOW
		(define (off-le step low high) (list step (cat "pNat A → ¬ paLT " (in-A high) " " (in-A low)) (list 'lc_off_le (not-below (number high) (number low)) (bkM-nat (number low)) (bkM-nat (number high)))))
		(define (joined op xs) (foldr (λ (x r) (if r (cat "(" x " " op " " r ")") x)) #false xs))

		(define F
			(add-decls F
				(list
					(lemma 'lc_add_nat 'local '((X N class) (n "pNat N")) "pNat X → pNat (pAdd X N)" '(a "pNat X → pNat N → pNat (pAdd X N)" pAddNat) '(by taut a n))
					(lemma 'lc_le 'local '((X Y Z class)) (le "X" "Y" "Z") '(by lia :cert ((1 1) (0 1))))
					(lemma 'lc_lt_le 'local '((X Y Z class)) (lt "X" "Y" "Z") '(by lia :cert ((1 1) (0 1))))
					(lemma 'lc_off_le_1 'local '((A X Y class)) "((pNat A ∧ pNat X) ∧ pNat Y) ∧ ¬ paLT Y X → ¬ paLT (pAdd A Y) (pAdd A X)" '(by lia :cert ((0 1))))
					(lemma 'lc_off_le 'local '((A X Y class) (l "¬ paLT Y X") (x "pNat X") (y "pNat Y")) "pNat A → ¬ paLT (pAdd A Y) (pAdd A X)"
						'(a "((pNat A ∧ pNat X) ∧ pNat Y) ∧ ¬ paLT Y X → ¬ paLT (pAdd A Y) (pAdd A X)" lc_off_le_1) '(by taut a l x y))
					(lemma 'lc_add_up 'local '((A X class)) "pNat A ∧ pNat X → ¬ paLT (pAdd A X) A" '(by lia))
					(lemma 'lc_off_low 'local '((A X class) (x "pNat X")) "pNat A → ¬ paLT (pAdd A X) A" '(a "pNat A ∧ pNat X → ¬ paLT (pAdd A X) A" lc_add_up) '(by taut a x))
					(lemma 'lc_window 'local '((X K class) (a set)) "a ∈ ym_window X K → pNat X ∧ pNat K → (pNat a ∧ pNat (pAdd X K)) ∧ (¬ paLT a X ∧ paLT a (pAdd X K))"
						'(b "a ∈ ym_window X K → pNat X ∧ pNat K → ¬ paLT a X ∧ paLT a (pAdd X K)" ll_window) '(c "a ∈ ym_window X K → pNat X ∧ pNat K → pNat a" ll_window_nat) '(n "pNat X → pNat K → pNat (pAdd X K)" pAddNat) '(by taut b c n))
					# a range that no write of S is in
					(lemma 'lc_alike_out 'local
						'((Q wff) (M N S F T X Y class) (bound p set) (n "Q → pNat F ∧ pNat T") (mm "Q → yi_memory M ∧ yi_memory N") (s "Q → ya_same_but M N S") (pc "Q → yv_piece M X Y")
							(xy "Q → (pNat X ∧ pNat Y) ∧ (¬ paLT F X ∧ ¬ paLT Y T)") (o "(Q ∧ yv_inside p u8 F T) → ya_out S p u8"))
						"Q → yv_alike M N F T" e8 '(d "yv_inside p u8 F T → pNat p ∧ (¬ paLT p F ∧ ¬ paLT T (pAdd p u8))" Lid) '(r "pNat p → pNat (pAdd p u8)" (lc_add_nat e8))
						'(np "(Q ∧ yv_inside p u8 F T) → ((pNat F ∧ pNat T) ∧ (pNat p ∧ pNat (pAdd p u8))) ∧ (¬ paLT p F ∧ ¬ paLT T (pAdd p u8))" (by taut n d r))
						(list 'b1 (le "X" "F" "p") 'lc_le) (list 'b2 (le "(pAdd p u8)" "T" "Y") 'lc_le)
						'(lx "(Q ∧ yv_inside p u8 F T) → ¬ paLT p X" (by taut np xy b1)) '(uy "(Q ∧ yv_inside p u8 F T) → ¬ paLT Y (pAdd p u8)" (by taut np xy b2))
						'(w "(Q ∧ yv_inside p u8 F T) → yw_get N p = yw_get M p" (rl_get_same (yz_lift mm) (yv_piece_by (La1i e8) (yz_lift pc) (Lsyl (Lsyl anl (Lsyl anr anl)) np) lx uy) (yz_lift s) o))
						'(!! yv_alike_all p (exp w)))
					(lemma 'lc_window_out 'local
						(list '(Q wff) '(E F T class) '(p set) '(n "Q → pNat E ∧ (pNat F ∧ pNat T)") '(h "Q → ¬ paLT E T ∨ ¬ paLT F (pAdd E u8)")) "(Q ∧ yv_inside p u8 F T) → ya_apart E u8 p u8" e8
						'(d "yv_inside p u8 F T → pNat p ∧ (¬ paLT p F ∧ ¬ paLT T (pAdd p u8))" Lid) '(r "pNat p → pNat (pAdd p u8)" (lc_add_nat e8)) '(r2 "pNat E → pNat (pAdd E u8)" (lc_add_nat e8))
						(list 'b1 (le "(pAdd p u8)" "T" "E") 'lc_le) (list 'b2 (le "(pAdd E u8)" "F" "p") 'lc_le)
						'(x "(Q ∧ yv_inside p u8 F T) → (((pNat E ∧ pNat u8) ∧ (pNat p ∧ pNat u8)) ∧ (¬ paLT E (pAdd p u8) ∨ ¬ paLT p (pAdd E u8)))" (by taut n h d r r2 b1 b2 e8))
						'(by taut x (ya_apart E u8 p u8))))))

		# --A set: what is below `blocks`, in the ranges MIDDLES of the arena, and from G on
		# the addresses from F up to T are not in it
		(define (avoids middles f t g)
			(cat "(¬ paLT " f " " (in-A "blocks") " ∧ ¬ paLT " g " " t ") ∧ " (joined "∧" (map (λ (m) (cat "(¬ paLT " (in-A (car m)) " " t " ∨ ¬ paLT " f " " (in-A (cadr m)) ")")) middles))))
		# they are
		(define (within middles f t g)
			(joined "∨" (append (list (cat "¬ paLT " (in-A "blocks") " " t)) (append (map (λ (m) (cat "(¬ paLT " f " " (in-A (car m)) " ∧ ¬ paLT " (in-A (cadr m)) " " t ")")) middles) (list (cat "¬ paLT " f " " g))))))
		(define (fields-of middles) (cons "blocks" (foldr (λ (m r) (append m r)) '() middles)))
		(define (body middles) (joined "∨" (append (list (cat "paLT a " (in-A "blocks"))) (append (map (λ (m) (cat "(¬ paLT a " (in-A (car m)) " ∧ paLT a " (in-A (cadr m)) ")")) middles) (list "¬ paLT a G")))))
		(define (maps f . lists) (let loop ((ls lists)) (if (null? (car ls)) '() (cons (apply f (map car ls)) (loop (map cdr ls))))))
		(define (numbered s ms) (map (λ (i) (sym s (number->string i))) (iota 1 1 (+ 1 (length ms)))))
		(define (kit name middles ranges)
			(define set (cat "(lc_" name " A G)"))
			(define (thm s) (sym "lc_" name "_" s))
			(define nats (map nat-field (fields-of middles)))
			(define given "Q ∧ seq_win R u8 a → ")
			(define in-range "(Q ∧ yv_inside p u8 F T) → ")
			(append
				(list
					(apply lemma
						(append (list (thm "free") 'local (list '(Q wff) '(A G R class) '(bound a set) '(n "Q → (pNat A ∧ pNat G) ∧ pNat R") (list 'h (cat "Q → " (avoids middles "R" "(pAdd R u8)" "G")))) (cat "Q → ya_out " set " R u8")
								(list 'm (cat "a ∈ " set " ↔ (pNat a → " (body middles) ")") '(by member)) '(w "a ∈ ym_window R u8 ↔ seq_win R u8 a" ya_in_window) '(b "a ∈ ym_window R u8 → pNat R ∧ pNat u8 → (pNat a ∧ pNat (pAdd R u8)) ∧ (¬ paLT a R ∧ paLT a (pAdd R u8))" lc_window) e8
								(list 'k (cat given "((pNat a ∧ pNat R) ∧ (pNat (pAdd R u8) ∧ pNat G)) ∧ (¬ paLT a R ∧ paLT a (pAdd R u8))") '(by taut w b e8 n)))
							(append nats
								(append
									(list (list 't1 (le (in-A "blocks") "R" "a") 'lc_le) (list 't2 (lt "a" "(pAdd R u8)" "G") 'lc_lt_le) (list 's0 (cat given "¬ paLT a " (in-A "blocks") " ∧ paLT a G") '(by taut n h k t1 t2 n_blocks)))
									(append
										(foldr append '()
											(maps
												(λ (s p q m)
													(list (list p (lt "a" "(pAdd R u8)" (in-A (car m))) 'lc_lt_le) (list q (le (in-A (cadr m)) "R" "a") 'lc_le)
														(list s (cat given "¬ (¬ paLT a " (in-A (car m)) " ∧ paLT a " (in-A (cadr m)) ")") (list 'by 'taut 'n 'h 'k p q (sym "n_" (car m)) (sym "n_" (cadr m))))))
												(numbered "s" middles) (numbered "p" middles) (numbered "q" middles) middles))
										(list
											(list 'e (cat "Q → a ∈ " set " → ¬ seq_win R u8 a") (append '(by taut m k s0) (numbered "s" middles)))
											'(!! ya_out_of a e)))))))
					(apply lemma
						(append
							(list (thm "beside") 'local
								(list '(Q wff) '(A G F T class) '(p set) '(bound a set) '(n "Q → (pNat A ∧ pNat G) ∧ (pNat F ∧ pNat T)") (list 'h (cat "Q → " (avoids middles "F" "T" "G"))))
								(cat in-range "ya_out " set " p u8") e8 '(d "yv_inside p u8 F T → pNat p ∧ (¬ paLT p F ∧ ¬ paLT T (pAdd p u8))" Lid) '(r "pNat p → pNat (pAdd p u8)" (lc_add_nat e8))
								(list 'np (cat in-range "(((pNat A ∧ pNat G) ∧ (pNat F ∧ pNat T)) ∧ (pNat p ∧ pNat (pAdd p u8))) ∧ (¬ paLT p F ∧ ¬ paLT T (pAdd p u8))") '(by taut n d r)))
							(append nats
								(append
									(list
										(list 't1 (le (in-A "blocks") "F" "p") 'lc_le) (list 't2 (le "(pAdd p u8)" "T" "G") 'lc_le)
										(list 'z0 (cat in-range "¬ paLT p " (in-A "blocks") " ∧ ¬ paLT G (pAdd p u8)") '(by taut np h n_blocks t1 t2)))
									(append
										(foldr append '()
											(maps
												(λ (m z p q)
													(list (list p (le "(pAdd p u8)" "T" (in-A (car m))) 'lc_le) (list q (le (in-A (cadr m)) "F" "p") 'lc_le)
														(list z (cat in-range "(¬ paLT " (in-A (car m)) " (pAdd p u8) ∨ ¬ paLT p " (in-A (cadr m)) ")") (list 'by 'taut 'np 'h p q (sym "n_" (car m)) (sym "n_" (cadr m))))))
												middles (numbered "z" middles) (numbered "o" middles) (numbered "q" middles)))
										(list
											(list 'av (cat in-range (avoids middles "p" "(pAdd p u8)" "G")) (list 'iand 'z0 (foldr (λ (z r) (if r (list 'iand z r) z)) #false (numbered "z" middles))))
											(list '!! (thm "free") 'a '(iand (Lsyl (Lsyl anl (Lsyl anl anl)) np) (Lsyl (Lsyl anl (Lsyl anr anl)) np)) 'av)))))))
					(lemma (thm "alike") 'local
						(list '(Q wff) '(M N A G F T X Y class) '(bound p a set) '(n "Q → (pNat A ∧ pNat G) ∧ (pNat F ∧ pNat T)") '(mm "Q → yi_memory M ∧ yi_memory N") (list 's (cat "Q → ya_same_but M N " set)) '(pc "Q → yv_piece M X Y")
							'(xy "Q → (pNat X ∧ pNat Y) ∧ (¬ paLT F X ∧ ¬ paLT Y T)") (list 'h (cat "Q → " (avoids middles "F" "T" "G"))))
						"Q → yv_alike M N F T" (list '!! 'lc_alike_out 'p '(Lsyl anr n) 'mm 's 'pc 'xy (list '!! (thm "beside") 'a 'n 'h)))
					(apply lemma
						(append
							(list (thm "in") 'local
								(list '(Q wff) '(A G X K class) '(bound a set) '(n "Q → (pNat A ∧ pNat G) ∧ (pNat X ∧ pNat K)")
									(list 'h (cat "Q → " (within middles "X" "(pAdd X K)" "G"))))
								(cat "Q → ym_window X K ⊆ " set)
								(list 'm (cat "a ∈ " set " ↔ (pNat a → " (body middles) ")") '(by member)) '(b "a ∈ ym_window X K → pNat X ∧ pNat K → (pNat a ∧ pNat (pAdd X K)) ∧ (¬ paLT a X ∧ paLT a (pAdd X K))" lc_window)
								'(k "Q ∧ a ∈ ym_window X K → ((pNat A ∧ pNat G) ∧ (pNat X ∧ pNat K)) ∧ ((pNat a ∧ pNat (pAdd X K)) ∧ (¬ paLT a X ∧ paLT a (pAdd X K)))" (by taut b n)))
							(append nats
								(append (list (list 't1 (lt "a" "(pAdd X K)" (in-A "blocks")) 'lc_lt_le) (list 't2 (le "G" "X" "a") 'lc_le))
									(append
										(foldr append '()
											(maps
												(λ (m s p q)
													(list (list p (le (in-A (car m)) "X" "a") 'lc_le) (list q (lt "a" "(pAdd X K)" (in-A (cadr m))) 'lc_lt_le)
														(list s (cat "Q ∧ a ∈ ym_window X K → ¬ paLT X " (in-A (car m)) " ∧ ¬ paLT " (in-A (cadr m)) " (pAdd X K) → ¬ paLT a " (in-A (car m)) " ∧ paLT a " (in-A (cadr m))) (list 'by 'taut 'k p q (sym "n_" (car m)) (sym "n_" (cadr m))))))
												middles (numbered "s" middles) (numbered "p" middles) (numbered "q" middles)))
										(list
											(list 'e (cat "Q → a ∈ ym_window X K → a ∈ " set) (append '(by taut m k h t1 t2 n_blocks) (numbered "s" middles)))
											'(!! yk_sub a e)))))))
					# a range behind the arena and below G
					(apply lemma
						(append
							(list (thm "high") 'local '((A G F T class)) (cat "((pNat A ∧ pNat F) ∧ pNat " arena-end ") ∧ (¬ paLT F " arena-end " ∧ ¬ paLT G T) → " (avoids middles "F" "T" "G")))
							(append (map nat-field (cons "blocks" (map cadr middles)))
								(append
									(foldr append '()
										(maps
											(λ (f a b c) (list (off-le a f "size") (list b (le (in-A f) arena-end "F") 'lc_le)
													(list c (cat "((pNat A ∧ pNat F) ∧ pNat " arena-end ") ∧ ¬ paLT F " arena-end " → ¬ paLT F " (in-A f)) (list 'by 'taut a b (sym "n_" f)))))
											(cons "blocks" (map cadr middles)) (numbered "a" (cons 0 middles)) (numbered "b" (cons 0 middles)) (numbered "c" (cons 0 middles))))
									(list (append '(by taut) (numbered "c" (cons 0 middles)))))))))
				# the ranges of the arena, by numbers
				(map
					(λ (r)
						(define f (cadr r))
						(define t (caddr r))
						(apply lemma
							(append
								(list (thm (car r)) 'local '((A G class)) (cat "(pNat A ∧ pNat G) ∧ ¬ paLT G " arena-end " → " (avoids middles (in-A f) (in-A t) "G"))
									(off-le 'x1 "blocks" f) (off-le 'x2 t "size") (nat-field "size") (nat-field t) (list 'x5 (le (in-A t) arena-end "G") 'lc_le))
								(append (maps (λ (m y) (if (<= (number t) (number (car m))) (off-le y t (car m)) (off-le y (cadr m) f))) middles (numbered "y" middles))
									(list (append (list 'by 'taut 'x1 'x2 'n_size (sym "n_" t) 'x5) (numbered "y" middles)))))))
					ranges)))
		(define (set-text middles) (cat "{a | pNat a → " (body middles) "}"))
		(define idle '(("pos" "out_end") ("order" "places")))
		(define loose '(("change" "changes_end") ("pos" "out_end") ("order" "known")))
		(define quiet '(("fields" "blocks" "change") ("out" "out" "pos") ("order" "out_end" "order") ("count" "entry_count" "next_entry")))
		(def F lc_idle ((A G class) (dummy a set)) class (set-text idle))
		(def F lc_loose ((A G class) (dummy a set)) class (set-text loose))
		(define tables '(("change" "change" "changes_end") ("places" "places" "known")))
		(define F (add-decls F (append (kit "idle" idle (append quiet tables)) (kit "loose" loose quiet))))
		))
