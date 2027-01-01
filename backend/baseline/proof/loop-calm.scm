# What stays when the blocks of a row write: most of the arena, the entries with an address, and the open branches
#
#   lc_lay                     where the tables are
#   lc_SET_keeps_RANGE         a range of the arena stays where only `lc_SET` is written, lc_SET_keeps one behind the arena
#   lc_calm                    what such writes keep: lc_calm_loose for 1 of them, lc_calm_then for 2
(define-library (backend baseline proof loop-calm)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof loop-loose) in-A arena-end off-le nat-field le lt avoids body e8 idle loose quiet tables number)
		(prefix (only (backend baseline proof loop-state) F) backend/baseline/proof/loop-state:)
		(prefix (only (backend baseline proof loop-loose) F) backend/baseline/proof/loop-loose:))
	(export F change lay-parts calm-parts kept)
	(begin
		(define F (unit "backend/baseline/proof/loop-calm"))
		(import-unit F backend/baseline/proof/loop-state:F)
		(import-unit F backend/baseline/proof/loop-loose:F)
		(define cat string-append)
		(define (sym . s) (string->symbol (apply cat s)))
		(define (change m) (cat "(yp_field " m " A blf_change)"))
		(define records-end "(lc_record_at U K)")
		(define entries-end "(pAdd C (pMul (natv Z) u8))")
		(define G (change "M"))
		(define (alike-in m n f t) (cat "yv_alike " m " " n " " f " " t))
		(define (alike f t) (alike-in "M" "N" f t))

		(define (seen m n) (cat "(word_below (natv Z) l → (ll_set (ll_entry " n " C l) v ↔ ll_set (ll_entry " m " C l) v))"))
		(def F lc_seen ((M N C Z class) (dummy l v set)) wff (cat "∀ l ∀ v " (seen "M" "N")))
		(define (calm-parts m n)
			(define (in f t) (alike-in m n (in-A f) (in-A t)))
			(cat "((" (in "blocks" "change") " ∧ " (in "out" "pos") ") ∧ (" (in "out_end" "order") " ∧ " (in "entry_count" "next_entry") ")) ∧ (lc_seen " m " " n " C Z ∧ " (alike-in m n "U" records-end) ")"))
		(def F lc_calm ((M N A C U Z K class)) wff (calm-parts "M" "N"))
		(define lay-nats (cat "((pNat A ∧ pNat C) ∧ (pNat U ∧ pNat J)) ∧ (pNat (natv Z) ∧ (pNat K ∧ pNat " G "))"))
		(define lay-order (cat "(¬ paLT C " arena-end " ∧ ¬ paLT U " entries-end ") ∧ (¬ paLT J " records-end " ∧ ¬ paLT " G " J)"))
		(define lay-pieces (cat "yl_div blc_size_change J " G " ∧ (yv_piece M A " arena-end " ∧ yv_piece M C " G ")"))
		(define lay-parts (cat "(" lay-nats ") ∧ ((" lay-order ") ∧ (" lay-pieces "))"))
		(def F lc_lay ((M A C U J Z K class)) wff lay-parts)

		(define order-text
			(cat "lc_lay M A C U J Z K → ((pNat " arena-end " ∧ pNat " entries-end ") ∧ pNat " records-end ") ∧ ((¬ paLT " entries-end " C ∧ ¬ paLT " records-end " U) ∧ ((¬ paLT U C ∧ ¬ paLT U " arena-end ") ∧ ((¬ paLT J " arena-end " ∧ ¬ paLT J C) ∧ ((¬ paLT " G " " entries-end " ∧ ¬ paLT " G " " records-end ") ∧ (¬ paLT " G " " arena-end " ∧ ¬ paLT " G " C)))))"))
		(define ordered (list 'od order-text 'lc_lay_order))
		(define (keep-binders . more) (list '(Q wff) (append '(M N A C U J Z K) (append more '(class)))'(bound p a set) '(l "Q → lc_lay M A C U J Z K") '(mm "Q → yi_memory M ∧ yi_memory N")))
		# AS is for the names of the theorems. With WINDOW? the 8 octets at E may be written too, which are an entry
		(define (kept as name set ranges window?)
			(define lc-set (cat "(lc_" name " A " G ")"))
			(define same (list 's (cat "Q → ya_same_but M N " (if window? (cat "(union_class (ym_window E u8) " lc-set ")") lc-set))))
			(define classes (if window? '(E) '()))
			(define (window-at x) (if window? (list (list 'w (cat "Q → pNat E ∧ ¬ paLT " x))) '()))
			# from the steps i, h1 and W, that E is beside the range
			(define (alike-by w)
				(if window?
					(list '!! 'lc_alike_out 'p '(Lsyl anr i) 'mm 's 'pc 'xy (list 'ya_out_and (list 'lc_window_out '(iand (Lsyl anl w) (Lsyl anr i)) w) (list '!! (sym "lc_" name "_beside") 'a 'i 'h1)))
					(list '!! alikes 'p 'a 'i 'mm 's 'pc 'xy 'h1)))
			(define parts (list ordered (list 'o (cat "lc_lay M A C U J Z K → " lay-parts) 'Lid) (list 'b (cat "lc_lay M A C U J Z K → (pNat A ∧ pNat " G ") ∧ ¬ paLT " G " " arena-end) '(by taut o od)) (nat-field "size")))
			(define alikes (sym "lc_" name "_alike"))
			(cons
				(apply lemma
					(append
						(list (sym "lc_" as "_keeps") 'local (append (apply keep-binders (append '(X T) classes)) (append (list same (list 'r (cat "Q → (pNat X ∧ pNat T) ∧ ((¬ paLT X " arena-end " ∧ ¬ paLT X C) ∧ ¬ paLT " G " T)"))) (window-at "X (pAdd E u8)"))) (cat "Q → " (alike "X" "T")))
						(append parts
							(list
								(list 'h (cat "((pNat A ∧ pNat X) ∧ pNat " arena-end ") ∧ (¬ paLT X " arena-end " ∧ ¬ paLT " G " T) → " (avoids set "X" "T" G)) (sym "lc_" name "_high"))
								(list 'h1 (cat "Q → " (avoids set "X" "T" G)) '(by taut l r b h n_size))
								(list 'i (cat "Q → (pNat A ∧ pNat " G ") ∧ (pNat X ∧ pNat T)") '(by taut l b r))
								(list 'pc (cat "Q → yv_piece M C " G) '(by taut l o)) (list 'xy (cat "Q → (pNat C ∧ pNat " G ") ∧ (¬ paLT X C ∧ ¬ paLT " G " T)") '(by taut l o r))
								(alike-by '(Lsyl orr (Lsyl anr w)))))))
				(map
					(λ (r)
						(define f (in-A (cadr r)))
						(define t (in-A (caddr r)))
						(apply lemma
							(append
								(list (sym "lc_" as "_keeps_" (car r)) 'local (append (apply keep-binders classes) (cons same (window-at "E C"))) (cat "Q → " (alike f t)))
								(append parts
									(append
										(list (nat-field (cadr r)) (nat-field (caddr r))
											(list 'h (cat "(pNat A ∧ pNat " G ") ∧ ¬ paLT " G " " arena-end " → " (avoids set f t G)) (sym "lc_" name "_" (car r)))
											(list 'h1 (cat "Q → " (avoids set f t G)) '(by taut l b h))
											(list 'i (cat "Q → (pNat A ∧ pNat " G ") ∧ (pNat " f " ∧ pNat " t ")") (list 'by 'taut 'l 'b (sym "n_" (cadr r)) (sym "n_" (caddr r))))
											(list 'w1 (cat "pNat A → ¬ paLT " f " A") (list 'lc_off_low (bkM-nat (number (cadr r))))) (off-le 'w2 (caddr r) "size")
											(list 'pc (cat "Q → yv_piece M A " arena-end) '(by taut l o)) (list 'xy (cat "Q → (pNat A ∧ pNat " arena-end ") ∧ (¬ paLT " f " A ∧ ¬ paLT " arena-end " " t ")") '(by taut l b n_size w1 w2)))
										(append
											(if window?
												(list (list 'v1 (le t arena-end "C") 'lc_le) (list 'v2 (le t "C" "E") 'lc_le) (list 'v3 (cat "Q → ¬ paLT C " t) '(by taut l o i b n_size w2 v1)) (list 'v (cat "Q → ¬ paLT E " t) '(by taut l o i w v3 v2)))
												'())
											(list (alike-by '(Lsyl orl v)))))))))
					ranges)))

		(define entry "(pAdd C (pMul l u8))")
		(define eq "ll_entry N C l = ll_entry M C l → ")
		(define (then-part k m n path) (list k (cat "Q → " (calm-parts m n)) path))
		(define F
			(add-decls F
				(append
					(list
						(lemma 'lc_below_nat 'local '((N class) (i set)) "word_below N i → pNat i ∧ paLT i N" '(a "word_below N i → pNat i" (word_belowNat Lid)) '(b "word_below N i → finiteNat i ∧ paLT i N" Lid) '(by taut a b))
						(lemma 'lc_lay_order 'local '((M A C U J Z K class))
							order-text
							(list 'o (cat "lc_lay M A C U J Z K → " lay-parts) 'Lid) e8 (nat-field "size")
							'(m8 "pNat (natv Z) → pNat u8 → pNat (pMul (natv Z) u8)" pMulNat) (list 'm9 (cat "pNat C → pNat (pMul (natv Z) u8) → pNat " entries-end) 'pAddNat)
							(list 'l1 (cat "pNat C ∧ pNat (pMul (natv Z) u8) → ¬ paLT " entries-end " C") 'lc_add_up)
							(list 'eb "pNat blc_size_branch" (bkM-nat 160)) '(k8 "pNat K → pNat blc_size_branch → pNat (pMul K blc_size_branch)" pMulNat) '(k9 "pNat U → pNat (pMul K blc_size_branch) → pNat (pAdd U (pMul K blc_size_branch))" pAddNat)
							(list 'k10 (cat "pNat (pAdd U (pMul K blc_size_branch)) → pNat " records-end) 'Lid)
							'(l2 "pNat U ∧ pNat (pMul K blc_size_branch) → ¬ paLT (pAdd U (pMul K blc_size_branch)) U" lc_add_up) (list 'l3 (cat "¬ paLT (pAdd U (pMul K blc_size_branch)) U → ¬ paLT " records-end " U") 'Lid)
							(list 'n (cat "lc_lay M A C U J Z K → ((pNat " arena-end " ∧ pNat " entries-end ") ∧ pNat " records-end ") ∧ (¬ paLT " entries-end " C ∧ ¬ paLT " records-end " U)") '(by taut o e8 n_size m8 m9 l1 eb k8 k9 k10 l2 l3))
							(list 'u1 (le "C" entries-end "U") 'lc_le) '(uc "lc_lay M A C U J Z K → ¬ paLT U C" (by taut o n u1))
							(list 'u2 (le arena-end "C" "U") 'lc_le) (list 'ua (cat "lc_lay M A C U J Z K → ¬ paLT U " arena-end) '(by taut o n uc u2))
							(list 'u3 (le "U" records-end "J") 'lc_le) '(ju "lc_lay M A C U J Z K → ¬ paLT J U" (by taut o n u3))
							(list 'u4 (le arena-end "U" "J") 'lc_le) (list 'ja (cat "lc_lay M A C U J Z K → ¬ paLT J " arena-end) '(by taut o n ju ua u4))
							(list 'u5 (le "C" "U" "J") 'lc_le) '(jc "lc_lay M A C U J Z K → ¬ paLT J C" (by taut o n ju uc u5))
							(list 'u6 (le entries-end "U" "J") 'lc_le) (list 'je (cat "lc_lay M A C U J Z K → ¬ paLT J " entries-end) '(by taut o n ju u6))
							(list 'u7 (le entries-end "J" G) 'lc_le) (list 'ge (cat "lc_lay M A C U J Z K → ¬ paLT " G " " entries-end) '(by taut o n je u7))
							(list 'u8 (le records-end "J" G) 'lc_le) (list 'gr (cat "lc_lay M A C U J Z K → ¬ paLT " G " " records-end) '(by taut o n u8))
							(list 'u9 (le arena-end "J" G) 'lc_le) (list 'ga (cat "lc_lay M A C U J Z K → ¬ paLT " G " " arena-end) '(by taut o n ja u9))
							(list 'u10 (le "C" "J" G) 'lc_le) (list 'gc (cat "lc_lay M A C U J Z K → ¬ paLT " G " C") '(by taut o n jc u10))
							'(by taut n uc ua ja jc ge gr ga gc)))
					(append (append (kept "loose" "loose" loose quiet #false) (kept "named" "idle" idle (append quiet tables) #true))
						(append (kept "idle" "idle" idle (append quiet tables) #false)
							(list
								(lemma 'lc_idle_loose 'local '((Q wff) (A G class) (bound a set) (n "Q → pNat A")) "Q → lc_idle A G ⊆ lc_loose A G"
									(list 'm (cat "a ∈ lc_idle A G ↔ (pNat a → " (body idle) ")") '(by member)) (list 'k (cat "a ∈ lc_loose A G ↔ (pNat a → " (body loose) ")") '(by member))
									(off-le 'o "places" "known") (nat-field "places") (nat-field "known") (list 't (lt "a" (in-A "places") (in-A "known")) 'lc_lt_le)
									'(e "Q → a ∈ lc_idle A G → a ∈ lc_loose A G" (by taut n m k o n_places n_known t))
									'(!! yk_sub a e))
								(lemma 'lc_entry_low_1 'local '((L Z class)) "(pNat L ∧ pNat Z) ∧ paLT L Z → ¬ paLT (pMul Z u8) (pAdd (pMul L u8) u8)" '(by lia :cert ((0 8))))
								(lemma 'lc_entry_low_2 'local '((C X Y class)) "((pNat C ∧ pNat X) ∧ pNat Y) ∧ ¬ paLT Y (pAdd X u8) → ¬ paLT (pAdd C Y) (pAdd (pAdd C X) u8)" '(by lia :cert ((0 1))))
								(lemma 'lc_seen_of 'local (list '(Q wff) '(M N C Z class) '(bound l v set) '(n "Q → pNat C ∧ pNat (natv Z)") (list 'al (cat "Q → " (alike "C" entries-end)))) "Q → lc_seen M N C Z"
									'(w "word_below (natv Z) l → pNat l ∧ paLT l (natv Z)" lc_below_nat) e8 '(m1 "pNat l → pNat u8 → pNat (pMul l u8)" pMulNat) '(m2 "pNat (natv Z) → pNat u8 → pNat (pMul (natv Z) u8)" pMulNat) (list 'm3 (cat "pNat C → pNat (pMul l u8) → pNat " entry) 'pAddNat)
									(list 'u1 "(pNat l ∧ pNat (natv Z)) ∧ paLT l (natv Z) → ¬ paLT (pMul (natv Z) u8) (pAdd (pMul l u8) u8)" 'lc_entry_low_1)
									(list 'u2 (cat "((pNat C ∧ pNat (pMul l u8)) ∧ pNat (pMul (natv Z) u8)) ∧ ¬ paLT (pMul (natv Z) u8) (pAdd (pMul l u8) u8) → ¬ paLT " entries-end " (pAdd " entry " u8)") 'lc_entry_low_2)
									(list 'u3 (cat "pNat C ∧ pNat (pMul l u8) → ¬ paLT " entry " C") 'lc_add_up)
									(list 'i (cat "Q ∧ word_below (natv Z) l → yv_inside " entry " u8 C " entries-end) '(yv_inside_is (by taut n w e8 m1 m3) (by taut n w e8 m1 u3) (by taut n w e8 m1 m2 u1 u2)))
									(list 'g (cat "Q ∧ word_below (natv Z) l → yw_get N " entry " = yw_get M " entry) '(yv_alike_at (yz_lift al) i))
									(list 'c1 (cat eq "(ll_set (ll_entry N C l) v ↔ ll_set (ll_entry M C l) v)") '(by congr))
									(list 'c2 (cat "yw_get N " entry " = yw_get M " entry " → (ll_set (ll_entry N C l) v ↔ ll_set (ll_entry M C l) v)") 'c1)
									(list 'e (cat "Q → " (seen "M" "N")) '(exp (Lsyl c2 g)))
									(list 'z (cat "Q → ∀ l ∀ v " (seen "M" "N")) '(!! iald l (!! iald v e)))
									'z)
								(lemma 'lc_seen_then 'local '((Q wff) (M N O C Z class) (bound l v set) (h "Q → lc_seen M N C Z") (k "Q → lc_seen N O C Z")) "Q → lc_seen M O C Z"
									(list 'h1 (cat "lc_seen M N C Z → " (seen "M" "N")) '(by inst (lc_seen M N C Z) l v)) (list 'k1 (cat "lc_seen N O C Z → " (seen "N" "O")) '(by inst (lc_seen N O C Z) l v))
									(list 'e (cat "Q → " (seen "M" "O")) '(by taut h k h1 k1))
									(list 'z (cat "Q → ∀ l ∀ v " (seen "M" "O")) '(!! iald l (!! iald v e)))
									'z)
								# 1 write
								(lemma 'lc_calm_loose 'local '((Q wff) (M N A C U J Z K class) (bound p a j v set) (l "Q → lc_lay M A C U J Z K") (mm "Q → yi_memory M ∧ yi_memory N") (s "Q → ya_same_but M N (lc_loose A (yp_field M A blf_change))")) "Q → lc_calm M N A C U Z K"
									ordered
									(list 'o (cat "lc_lay M A C U J Z K → " lay-parts) 'Lid) '(f "pNat C → ¬ paLT C C" ordIrrefl)
									(list 'r1 (cat "Q → (pNat C ∧ pNat " entries-end ") ∧ ((¬ paLT C " arena-end " ∧ ¬ paLT C C) ∧ ¬ paLT " G " " entries-end ")") '(by taut l o od f))
									(list 'r2 (cat "Q → (pNat U ∧ pNat " records-end ") ∧ ((¬ paLT U " arena-end " ∧ ¬ paLT U C) ∧ ¬ paLT " G " " records-end ")") '(by taut l o od))
									(list 'a1 (cat "Q → " (alike "C" entries-end)) '(!! lc_loose_keeps p a l mm s r1)) (list 'a2 (cat "Q → " (alike "U" records-end)) '(!! lc_loose_keeps p a l mm s r2))
									'(a3 "Q → lc_seen M N C Z" (!! lc_seen_of j v (by taut l o) a1))
									(list 'z (cat "Q → " (calm-parts "M" "N"))
										'(iand (iand (iand (!! lc_loose_keeps_fields p a l mm s) (!! lc_loose_keeps_out p a l mm s)) (iand (!! lc_loose_keeps_order p a l mm s) (!! lc_loose_keeps_count p a l mm s))) (iand a3 a2)))
									'z)
								# 1 write that may be to an entry too, which gets no address
								(lemma 'lc_calm_named 'local
									(list '(Q wff) '(M N A C U J Z K E class) '(bound p a set) '(l "Q → lc_lay M A C U J Z K") '(mm "Q → yi_memory M ∧ yi_memory N") (list 's (cat "Q → ya_same_but M N (union_class (ym_window E u8) (lc_idle A " G "))"))
										'(w "Q → pNat E ∧ (¬ paLT E C ∧ ¬ paLT U (pAdd E u8))") '(a3 "Q → lc_seen M N C Z"))
									"Q → lc_calm M N A C U Z K"
									ordered (list 'o (cat "lc_lay M A C U J Z K → " lay-parts) 'Lid) '(w1 "Q → pNat E ∧ ¬ paLT E C" (by taut w)) '(w2 "Q → pNat E ∧ ¬ paLT U (pAdd E u8)" (by taut w))
									(list 'r2 (cat "Q → (pNat U ∧ pNat " records-end ") ∧ ((¬ paLT U " arena-end " ∧ ¬ paLT U C) ∧ ¬ paLT " G " " records-end ")") '(by taut l o od))
									(list 'a2 (cat "Q → " (alike "U" records-end)) '(!! lc_named_keeps p a l mm s r2 w2))
									(list 'z (cat "Q → " (calm-parts "M" "N"))
										'(iand (iand (iand (!! lc_named_keeps_fields p a l mm s w1) (!! lc_named_keeps_out p a l mm s w1)) (iand (!! lc_named_keeps_order p a l mm s w1) (!! lc_named_keeps_count p a l mm s w1))) (iand a3 a2)))
									'z)
								(lemma 'lc_calm_then 'local '((Q wff) (M N O A C U Z K class) (bound l v set) (h "Q → lc_calm M N A C U Z K") (k "Q → lc_calm N O A C U Z K")) "Q → lc_calm M O A C U Z K"
									(list 'x (cat "Q → " (calm-parts "M" "N")) 'h) (list 'y (cat "Q → " (calm-parts "N" "O")) 'k)
									(list 'z (cat "Q → " (calm-parts "M" "O"))
										(let ((both (λ (path) (list 'yv_alike_then (list 'Lsyl path 'x) (list 'Lsyl path 'y)))))
											(list 'iand
												(list 'iand (list 'iand (both '(Lsyl anl (Lsyl anl anl))) (both '(Lsyl anr (Lsyl anl anl)))) (list 'iand (both '(Lsyl anl (Lsyl anr anl))) (both '(Lsyl anr (Lsyl anr anl)))))
												(list 'iand '(!! lc_seen_then l v (Lsyl (Lsyl anl anr) x) (Lsyl (Lsyl anl anr) y)) (both '(Lsyl anr anr))))))
									'z)))))))
		))
