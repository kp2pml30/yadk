# What `ys_arena` says in the words of the proofs on registers: the order of the registers, and that no name has a place
(define-library (backend baseline proof start-tables)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (model yair raw area) pow2-num)
		(only (backend baseline proof facts) field)
		(only (backend baseline proof number-proofs) num)
		(only (backend baseline proof walk) term->text)
		(only (backend baseline proof regs-calls) not-below word-bits)
		(only (backend baseline proof regs-rest) order-list)
		(only (backend baseline proof formulas) add-decls decls-text)
		(rename (only (backend baseline proof states) theorem name-with) (theorem named))
		(prefix (only (backend baseline proof regs-seats) F) backend/baseline/proof/regs-seats:)
		(prefix (only (backend baseline proof start-arena) F) backend/baseline/proof/start-arena:))
	(export F mm0)
	(begin
		(define F (unit "backend/baseline/proof/start-tables"))
		(import-unit F backend/baseline/proof/regs-seats:F)
		(import-unit F backend/baseline/proof/start-arena:F)
		(define str string-append)
		(define (n x) (str "(" (term->text (num x)) ")"))
		(define arena-size 234752)

		# --The order of the registers
		(define (word-of k) (str "yw_get M (pAdd A " (n (+ (field "order") (* 8 k))) ")"))
		(define (plain k) (str "yw_get M (pAdd (pAdd A " (n (field "order")) ") (pMul " (n k) " u8))"))
		(define (value k) (n (list-ref order-list k)))
		(define (entry-name k) (name-with "ys_ordered_" (string->symbol (number->string k))))
		(define F
			(add-decls F
				(map
					(λ (k)
						(named (entry-name k) 'local (list '(Q wff) '(M A class) '(a "Q → pNat A") (list 'h (str "Q → " (word-of k) " = " (value k)))) (str "Q → rl_ordered M A " (n k) " = " (value k))
							(list ':steps
								(list 'e (str "pNat A → pAdd (pAdd A " (n (field "order")) ") (pMul " (n k) " u8) = pAdd A " (n (+ (field "order") (* 8 k)))) '(by lia))
								(list 'c (str "pAdd (pAdd A " (n (field "order")) ") (pMul " (n k) " u8) = pAdd A " (n (+ (field "order") (* 8 k))) " → " (plain k) " = " (word-of k)) '(by congr))
								(list 'r (str "Q → " (plain k) " = " (value k)) '(mEqTrd (Lsyl c (Lsyl e a)) h))
								'r)))
					(iota 0 1 12))))

		# --No name has a place
		(define first (str "(pAdd A " (n (field "places")) ")"))
		(define last-one (str "(pAdd A " (n (field "known")) ")"))
		(define here (str "(pAdd " first " (pMul V u10))"))
		(theorem F ys_word_none ((X class)) #"(yb_bits u40 X ∧ ¬ paLT mz X) → X = mz"
			(proof
				(a #"yb_bits u40 X → pNat X" (by taut (yb_bits u40 X)))
				(l #"pNat X → (pNat X ∧ pNat mz) ∧ ¬ paLT X mz" (by lia))
				(p #"(pNat X ∧ pNat mz) ∧ (¬ paLT X mz ∧ ¬ paLT mz X) → X = mz" yz_point)
				(by taut a l p)))
		(define F
			(add-decls F
				(list
					(named 'ys_place_word 'local
						(list '(Q wff) '(M A V class) '(m "Q → yi_memory M") '(r "Q → ya_area M A blc_size_arena") '(a "Q → pNat A") '(v "Q → pNat V") '(l "Q → paLT V u1000")
							(list 't (str "Q → yv_table M " first " " last-one " mz")))
						"Q → yw_get M (yp_place_of A V) = mz"
						(list ':steps
							(list 'n0 (str "pNat A ∧ pNat V → pNat " here) '(by lia))
							(list 'l0 (str "pNat A ∧ pNat V → ¬ paLT " here " " first) '(by lia))
							(list 'u0 (str "(pNat A ∧ pNat V) ∧ paLT V u1000 → ¬ paLT " last-one " (pAdd " here " u8)") '(by lia :cert ((0 16))))
							(list 'd0 (str "pNat A ∧ pNat V → pAdd " first " (pMul (pMul V u2) u8) = " here) '(by lia))
							'(t0 "pNat V → pNat (pMul V u2)" (by lia))
							(list 'i (str "Q → yv_inside " here " u8 " first " " last-one) '(yv_inside_is (Lsyl n0 (iand a v)) (Lsyl l0 (iand a v)) (Lsyl u0 (iand (iand a v) l))))
							(list 'd (str "Q → yl_div u8 " first " " here) '(yv_div_by (Lsyl t0 v) (Lsyl d0 (iand a v))))
							(list 'z (str "Q → ¬ paLT mz (yw_get M " here ")") '(yv_table_at t i d))
							(list 'k (str "ya_area M A blc_size_arena → ya_area M A " (n arena-size)) 'Lid)
							(list 'p0 (str "pNat A → ¬ paLT (pAdd A " (n arena-size) ") " last-one) '(by lia))
							(list 'w (str "Q → yv_piece M A (pAdd A " (n arena-size) ")") (list 'yv_piece_whole (bkM-nat arena-size) '(Lsyl k r) '(La1i mEqId)))
							(list 'l1 (str "pNat A ∧ pNat V → ¬ paLT " here " A") '(by lia))
							(list 'u1 (str "(pNat A ∧ pNat V) ∧ paLT V u1000 → ¬ paLT (pAdd A " (n arena-size) ") (pAdd " here " u8)") '(by lia :cert ((0 16))))
							(list 'g (str "Q → ya_area M " here " u8") (list 'yv_piece_in (bkM-nat 8) 'w '(Lsyl n0 (iand a v)) '(Lsyl l1 (iand a v)) '(Lsyl u1 (iand (iand a v) l))))
							(list 'b (str "Q → yb_bits u40 (yw_get M " here ")") '(yz_word_bits (yz_get m g)))
							(list 'x (str "Q → yw_get M " here " = mz") '(Lsyl ys_word_none (iand b z)))
							'x)))))
		(define (bits-zero w) (list 'iani (list 'iani (list 'iani (bkM-nat w) (bkM-lt 0 w)) (not-below 64 w)) (list 'iani (bkM-nat 0) (list 'mpbir (list 'ordLtCongR (pow2-num w)) (bkM-lt 0 (expt 2 w))))))
		(define F
			(add-decls F
				(map
					(λ (k)
						(define w (n k))
						(named (name-with "ys_low_of_none_" (string->symbol (number->string k))) 'local '() (str "yw_trunc u40 " w " mz = mz")
							(list ':steps
								(list 'b (str "yb_bits " w " mz") (bits-zero k))
								(list 'z (str "T. → yw_trunc u40 " w " mz = mz") (list 'yx_trunc_none 'b (not-below 64 k) (pow2-num k) (list 'La1i (word-bits 0)) (list 'La1i (bkM-lt 0 (expt 2 k)))))
								'(ax_mp tru z))))
					'(8 16))))
		(theorem F ys_about_none ((M A V class)) #"yw_get M (yp_place_of A V) = mz → rl_about M A V = mz"
			(proof
				(t #"yw_lshr u40 u10 (yw_get M (yp_place_of A V)) = yp_field M A blf_gen → rl_about M A V = yw_trunc u40 u10 (yw_get M (yp_place_of A V))" ws_ifT)
				(f #"¬ yw_lshr u40 u10 (yw_get M (yp_place_of A V)) = yp_field M A blf_gen → rl_about M A V = mz" ws_ifF)
				(c #"yw_get M (yp_place_of A V) = mz → yw_trunc u40 u10 (yw_get M (yp_place_of A V)) = yw_trunc u40 u10 mz" (by congr))
				(e #"yw_get M (yp_place_of A V) = mz → yw_trunc u40 u10 (yw_get M (yp_place_of A V)) = mz" (mEqTrd c (La1i ys_low_of_none_16)))
				(d #"rl_about M A V = yw_trunc u40 u10 (yw_get M (yp_place_of A V)) ∧ yw_trunc u40 u10 (yw_get M (yp_place_of A V)) = mz → rl_about M A V = mz" (mEqTrd anl anr))
				(by taut t f e d)))
		(theorem F ys_place_cell ((W V P class)) #"W = mz ∧ P = sx_pCell → rl_place W V P"
			(proof
				(c #"W = mz → yw_trunc u40 u8 W = yw_trunc u40 u8 mz" (by congr))
				(e #"W = mz → yw_trunc u40 u8 W = mz" (mEqTrd c (La1i ys_low_of_none_8)))
				(h #"P = sx_pCell → sx_head P = sx_head sx_pCell" sx_headEq)
				(k #"P = sx_pCell → sx_head P = sym_pCell" (mEqTrd h (La1i sx_headNode)))
				(orld (orld (iand (Lsyl e anl) (Lsyl k anr))))))
		(define F
			(add-decls F
				(list
					(named 'ys_places_none_at 'local
						(list '(Q wff) '(M A class) '(bound x set) '(m "Q → yi_memory M") '(r "Q → ya_area M A blc_size_arena") '(a "Q → pNat A") (list 'g (str "Q → yw_get M (pAdd A " (n (field "gen")) ") = mz"))
							(list 't (str "Q → yv_table M " first " " last-one " mz")))
						"Q → rl_places M A sx_noPlace"
						(list ':steps
							'(b "sx_isNat x → pNat (natv x)" natvNat)
							'(p "sx_isNat x → bl_place sx_noPlace x = sx_pCell" rl_place_none)
							(list 'w "Q ∧ (sx_isNat x ∧ paLT (natv x) u1000) → yw_get M (yp_place_of A (natv x)) = mz"
								'(ys_place_word (Lsyl m anl) (Lsyl r anl) (Lsyl a anl) (Lsyl b (Lsyl anl anr)) (Lsyl anr anr) (Lsyl t anl)))
							(list 'o "Q ∧ (sx_isNat x ∧ paLT (natv x) u1000) → rl_place (rl_about M A (natv x)) (rl_value M A (natv x)) (bl_place sx_noPlace x)"
								'(Lsyl ys_place_cell (iand (Lsyl ys_about_none w) (Lsyl p (Lsyl anl anr)))))
							'(q "Q → ∀ x (sx_isNat x ∧ paLT (natv x) u1000 → rl_place (rl_about M A (natv x)) (rl_value M A (natv x)) (bl_place sx_noPlace x))" (!! iald x (exp o)))
							(list 'c "yp_field M A blf_gen = mz → (paLT (yp_field M A blf_gen) u1000000000000 ↔ paLT mz u1000000000000)" '(by congr))
							(list 'l "paLT mz u1000000000000" (bkM-lt 0 (expt 2 48)))
							'(g1 "Q → yp_field M A blf_gen = mz" g)
							'(s "Q → paLT (yp_field M A blf_gen) u1000000000000" (by taut c l g1))
							'(iand (iand (La1i sx_isPlaces_noPlace) s) q)))
					(named 'ys_places_none 'pub
						(list '(Q wff) '(M A class) '(m "Q → yi_memory M") '(r "Q → ya_area M A blc_size_arena") '(a "Q → pNat A") (list 'g (str "Q → yw_get M (pAdd A " (n (field "gen")) ") = mz"))
							(list 't (str "Q → yv_table M " first " " last-one " mz")))
						"Q → rl_places M A sx_noPlace" '(!! ys_places_none_at x m r a g t)))))

		# --Both from `ys_arena`
		(define ordered-words (str "pNat A ∧ " (foldr (λ (k s) (str (if (= k 11) "" "(") (word-of k) " = " (value k) (if (= k 11) s (str " ∧ " s ")")))) "" (iota 0 1 12))))
		(define none (str "yw_get M (pAdd A " (n (field "gen")) ") = mz ∧ yv_table M " first " " last-one " mz"))
		(define (nth-of k total) # part K of the conjunction `o`
			(let loop ((i k) (p 'o)) (if (= i 0) (if (= k (- total 1)) p (list 'anld p)) (loop (- i 1) (list 'anrd p)))))
		(define ordered (map (λ (k) (list (entry-name k) (nth-of 0 13) (nth-of (+ k 1) 13))) (iota 0 1 12)))
		(define (three k) (list 'iand (list-ref ordered k) (list 'iand (list-ref ordered (+ k 1)) (list-ref ordered (+ k 2)))))
		(define F
			(add-decls F
				(list
					(named 'ys_arena_none 'pub (list '(Q wff) '(M A class) '(m "Q → yi_memory M") '(r "Q → ya_area M A blc_size_arena") '(h "Q → ys_arena M A")) "Q → rl_places M A sx_noPlace"
						(list ':steps
							(list 'u (str "ys_arena M A → (" ordered-words ") ∧ (" none ")") 'Lid)
							'(ys_places_none m r (Lsyl (Lsyl anl anl) (Lsyl u h)) (Lsyl (Lsyl anl anr) (Lsyl u h)) (Lsyl (Lsyl anr anr) (Lsyl u h)))))
					(named 'ys_arena_ordered 'pub (list '(Q wff) '(M A class) '(h "Q → ys_arena M A")) "Q → rl_order_ok M A"
						(list ':steps
							(list 'u (str "ys_arena M A → (" ordered-words ") ∧ (" none ")") 'Lid)
							(list 'o (str "Q → " ordered-words) '(Lsyl anl (Lsyl u h)))
							(list 'iand (list 'iand (three 0) (three 3)) (list 'iand (three 6) (three 9))))))))
		(define mm0
			(decls-text F '("regs-seats.mm0" "start-arena.mm0") "Written by `../tests/safe.sh`: with the tables as `ys_arena` says, the registers are in their order and no name has a place"))
))
