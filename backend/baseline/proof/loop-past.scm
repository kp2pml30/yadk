# What a write of a row leaves of earlier times: each place still had what it had, and no word gets a later generation than that of now
#
#   lc_past                    what such writes leave: lc_past_idle where neither places nor changes are written, lc_past_then for 2 writes, lc_past_alike for any write that leaves the places and the changes
#   lc_assigned_*              the same for what `assign` writes, as the contracts say it
(define-library (backend baseline proof loop-past)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof loop-loose) in-A arena-end off-le nat-field le within e8 loose)
		(only (backend baseline proof loop-calm) change lay-parts)
		(prefix (only (backend baseline proof loop-was) F) backend/baseline/proof/loop-was:))
	(export F past-of)
	(begin
		(define F (unit "backend/baseline/proof/loop-past"))
		(import-unit F backend/baseline/proof/loop-was:F)
		(define cat string-append)
		(define G (change "M"))
		(define H "(pAdd (yp_field M A blf_change) #24)")
		(define gen "(yp_field M A blf_gen)")
		(define (at m x) (cat "yw_get " m " " x))
		(define (place x) (cat "(yp_place_of A " x ")"))
		(define (next x) (cat "(pAdd " x " u8)"))
		(define (what x) (cat "(pAdd " x " blf_change_what)"))
		(define (born m x) (cat "(yw_lshr u40 u10 (" (at m x) "))"))

		(define behind (cat "(word_below u1000 x ∧ (yl_div blc_size_change J t ∧ ¬ paLT " G " t))"))
		(define (was m n) (cat "lc_was " m " t " (change n) " " (place "x") " k v"))
		(define past-places (cat "(" behind " ∧ " (was "N" "N") " → " (was "M" "M") ")"))
		(define past-gens (cat "(¬ paLT g " gen " ∧ lc_aged M A J g → lc_aged N A J g)"))
		(define past-parts (cat "¬ paLT " (change "N") " " G " ∧ ((yp_open M A → ∀ t ∀ x ∀ k ∀ v " past-places ") ∧ ∀ g " past-gens ")"))
		(def F lc_past ((M N A J class) (dummy t x k v g set)) wff past-parts)
		(define (aged-place m) (cat "(word_below u1000 x → ¬ paLT g " (born m (place "x")) ")"))
		(define (aged-change m) (cat "(lc_change J " (change m) " e → ¬ paLT g " (born m (what "e")) ")"))
		(define (aged m) (cat "∀ x " (aged-place m) " ∧ ∀ e " (aged-change m)))

		# --Where a place is
		(define P "(pAdd A blf_places)")
		(define Y "(pMul X u10)")
		(define pX (place "X"))
		(define (low-of x) (let ((p (place x)))
				(cat "((pNat " p " ∧ pNat " (next p) ") ∧ pNat " (next (next p)) ") ∧ ((¬ paLT " p " " P " ∧ ¬ paLT " (next p) " " P ") ∧ ((¬ paLT (pAdd A blf_known) " (next p) " ∧ ¬ paLT (pAdd A blf_known) " (next (next p)) ") ∧ ¬ paLT (pAdd A blf_known) (pAdd " p " u10)))")))
		(define (place-step name x) (list name (cat "(pNat A ∧ pNat " x ") ∧ paLT " x " u1000 → " (low-of x)) 'lc_place_low))
		(define room "(pNat P ∧ pNat Y) ∧ ¬ paLT #65536 (pAdd Y #16) → ")
		(define F
			(add-decls F
				(list
					(lemma 'lc_row16_1 'local '((X class)) "pNat X ∧ paLT X #4096 → ¬ paLT #65536 (pAdd (pMul X #16) #16)" '(by lia :cert ((0 16))))
					(lemma 'lc_row16_2 'local '((P Y class)) (cat room "¬ paLT (pAdd P #65536) (pAdd (pAdd P Y) #8)") '(by lia :cert ((0 1))))
					(lemma 'lc_row16_3 'local '((P Y class)) (cat room "¬ paLT (pAdd P #65536) (pAdd (pAdd (pAdd P Y) #8) #8)") '(by lia :cert ((0 1))))
					(lemma 'lc_row16_4 'local '((P Y class)) (cat room "¬ paLT (pAdd P #65536) (pAdd (pAdd P Y) #16)") '(by lia :cert ((0 1))))
					(lemma 'lc_row16_5 'local '((P Y class)) "pNat P ∧ pNat Y → ¬ paLT (pAdd (pAdd P Y) #8) P" '(by lia))
					(lemma 'lc_places_end 'local '((A class)) "pNat A → pAdd (pAdd A #82504) #65536 = pAdd A #148040" '(by lia))
					(lemma 'lc_place_low 'local '((A X class)) (cat "(pNat A ∧ pNat X) ∧ paLT X u1000 → " (low-of "X"))
						(nat-field "places") (list 'nk "pNat u10" (bkM-nat 16)) e8 (list 'ny (cat "pNat X → pNat u10 → pNat " Y) 'pMulNat) (list 'np (cat "pNat " P " → pNat " Y " → pNat " pX) 'pAddNat)
						(list 'n1 (cat "pNat " pX " → pNat u8 → pNat " (next pX)) 'pAddNat) (list 'n2 (cat "pNat " (next pX) " → pNat u8 → pNat " (next (next pX))) 'pAddNat)
						(list 'r (cat "pNat X ∧ paLT X u1000 → ¬ paLT #65536 (pAdd " Y " u10)") 'lc_row16_1)
						(list 'e (cat "pNat A → pAdd " P " #65536 = pAdd A blf_known") 'lc_places_end)
						(list 'u1 (cat "(pNat " P " ∧ pNat " Y ") ∧ ¬ paLT #65536 (pAdd " Y " u10) → ¬ paLT (pAdd " P " #65536) " (next pX)) 'lc_row16_2)
						(list 'u2 (cat "(pNat " P " ∧ pNat " Y ") ∧ ¬ paLT #65536 (pAdd " Y " u10) → ¬ paLT (pAdd " P " #65536) " (next (next pX))) 'lc_row16_3)
						(list 'u3 (cat "(pNat " P " ∧ pNat " Y ") ∧ ¬ paLT #65536 (pAdd " Y " u10) → ¬ paLT (pAdd " P " #65536) (pAdd " pX " u10)") 'lc_row16_4)
						(list 'c1 (cat "pAdd " P " #65536 = pAdd A blf_known → (paLT (pAdd " P " #65536) " (next pX) " ↔ paLT (pAdd A blf_known) " (next pX) ")") '(by congr))
						(list 'c2 (cat "pAdd " P " #65536 = pAdd A blf_known → (paLT (pAdd " P " #65536) " (next (next pX)) " ↔ paLT (pAdd A blf_known) " (next (next pX)) ")") '(by congr))
						(list 'c3 (cat "pAdd " P " #65536 = pAdd A blf_known → (paLT (pAdd " P " #65536) (pAdd " pX " u10) ↔ paLT (pAdd A blf_known) (pAdd " pX " u10))") '(by congr))
						(list 'l1 (cat "pNat " P " ∧ pNat " Y " → ¬ paLT " pX " " P) 'lc_add_up) (list 'l2 (cat "pNat " P " ∧ pNat " Y " → ¬ paLT " (next pX) " " P) 'lc_row16_5)
						(list 'g1 (cat "(pNat A ∧ pNat X) ∧ paLT X u1000 → ((pNat " pX " ∧ pNat " (next pX) ") ∧ pNat " (next (next pX)) ") ∧ (¬ paLT " pX " " P " ∧ ¬ paLT " (next pX) " " P ")") '(by taut n_places nk e8 ny np n1 n2 l1 l2))
						(list 'g2 (cat "(pNat A ∧ pNat X) ∧ paLT X u1000 → (pNat " P " ∧ pNat " Y ") ∧ ¬ paLT #65536 (pAdd " Y " u10)") '(by taut n_places nk ny r))
						(list 'g3 (cat "(pNat A ∧ pNat X) ∧ paLT X u1000 → (¬ paLT (pAdd A blf_known) " (next pX) " ∧ ¬ paLT (pAdd A blf_known) " (next (next pX)) ") ∧ ¬ paLT (pAdd A blf_known) (pAdd " pX " u10)") '(by taut g2 e u1 u2 u3 c1 c2 c3))
						'(by taut g1 g3))
					# the 2 words of a place in a range that stays
					(lemma 'lc_place_keeps 'local '((Q wff) (M N A X class) (n "Q → (pNat A ∧ pNat X) ∧ paLT X u1000") (al "Q → yv_alike M N (pAdd A blf_places) (pAdd A blf_known)"))
						(cat "Q → " (at "N" pX) " = " (at "M" pX) " ∧ " (at "N" (next pX)) " = " (at "M" (next pX)))
						(list 'k (cat "Q → " (low-of "X")) '(Lsyl lc_place_low n))
						'(iand (yv_alike_at al (yv_inside_is (by taut k) (by taut k) (by taut k))) (yv_alike_at al (yv_inside_is (by taut k) (by taut k) (by taut k)))))
					(lemma 'lc_change_field 'local '((A class)) "pNat A → ¬ paLT (pAdd A #12656) (pAdd (pAdd A #12648) #8)" '(by lia))
					(lemma 'lc_div_self 'local '((Q wff) (J class) (n "Q → pNat J")) "Q → yl_div #24 J J" (list 'z "pNat mz" 'pZeroNat) '(e "pNat J → pAdd J (pMul mz #24) = J" (by lia)) '(yv_div_by (La1i z) (Lsyl e n)))
					(lemma 'lc_aged_at 'local '((M A J X g class) (bound x e r set)) (cat "lc_aged M A J g ∧ (pNat X ∧ paLT X u1000) → ¬ paLT g " (born "M" pX))
						(list 'u (cat "lc_aged M A J g → " (aged "M")) 'Lid) (list 'i (cat "∀ x " (aged-place "M") " → " (aged-place "M")) '(!! eal x))
						'(b "word_below u1000 x ↔ finiteNat x ∧ paLT x u1000" Lbiid) '(c1 "x = X → (paLT x u1000 ↔ paLT X u1000)" (by congr)) (list 'c2 (cat "x = X → (paLT g " (born "M" (place "x")) " ↔ paLT g " (born "M" pX) ")") '(by congr))
						(list 'k (cat "(lc_aged M A J g ∧ (pNat X ∧ paLT X u1000)) ∧ (finiteNat x ∧ x = X) → ¬ paLT g " (born "M" pX)) '(by taut u i b c1 c2))
						'(!! opsUseNat x (Lsyl anl anr) k)))))

		# --A write that is in `lc_idle`
		(define was-P (cat "Q ∧ " behind))
		(define gen-P (cat "Q ∧ (¬ paLT g " gen " ∧ lc_aged M A J g)"))
		(define bound '(bound p a t x k v g e f r set))
		(define changes-at (cat "Q → (pNat A ∧ pNat J) ∧ (pNat " G " ∧ (yl_div #24 J " G " ∧ ¬ paLT " G " J))"))
		(define where-steps
			(list (list 'o (cat "lc_lay M A C U J Z K → " lay-parts) 'Lid)
				(list 'od (cat "lc_lay M A C U J Z K → ¬ paLT J " arena-end " ∧ (¬ paLT J C ∧ ¬ paLT " G " " arena-end ")") '(by taut od1))
				(list 'dv (cat "yl_div blc_size_change J " G " → yl_div #24 J " G) 'Lid) (list 'ir (cat "pNat " G " → ¬ paLT " G " " G) 'ordIrrefl)
				(list 'ng changes-at '(by taut lay o dv))
				(list 'rj (cat "Q → (pNat J ∧ pNat " G ") ∧ ((¬ paLT J " arena-end " ∧ ¬ paLT J C) ∧ ¬ paLT " G " " G ")") '(by taut lay o od ir))))
		(define time-steps # from `ng`
			(list '(dt "yl_div blc_size_change J t → yl_div #24 J t" Lid) '(wb "word_below u1000 x → pNat x ∧ paLT x u1000" lc_below_nat)
				(list 'cq (cat was-P " → (pNat J ∧ yl_div #24 J t) ∧ (yl_div #24 J " G " ∧ ¬ paLT " G " t)") '(by taut ng dt))
				(list 'js "Q → yl_div #24 J J" '(lc_div_self (by taut ng))) (list 'jq (cat "Q → (pNat J ∧ yl_div #24 J J) ∧ (yl_div #24 J " G " ∧ ¬ paLT " G " J)") '(by taut ng js))
				(list 'au(cat "lc_aged M A J g → " (aged "M")) 'Lid) (list 'ax (cat "∀ x " (aged-place "M") " → " (aged-place "M")) '(!! eal x)) (list 'ae (cat "∀ e " (aged-change "M") " → " (aged-change "M")) '(!! eal e))
				(list 'bk (cat (at "N" (place "x")) " = " (at "M" (place "x")) " → (paLT g " (born "N" (place "x")) " ↔ paLT g " (born "M" (place "x")) ")") '(by congr))
				(list 'bw (cat (at "N" (what "e")) " = " (at "M" (what "e")) " → (paLT g " (born "N" (what "e")) " ↔ paLT g " (born "M" (what "e")) ")") '(by congr))))
		(define lay-steps (append where-steps time-steps))
		(define (order-step) (list 'od1 (cat "lc_lay M A C U J Z K → ((pNat " arena-end " ∧ pNat (pAdd C (pMul (natv Z) u8))) ∧ pNat (lc_record_at U K)) ∧ ((¬ paLT (pAdd C (pMul (natv Z) u8)) C ∧ ¬ paLT (lc_record_at U K) U) ∧ ((¬ paLT U C ∧ ¬ paLT U " arena-end ") ∧ ((¬ paLT J " arena-end " ∧ ¬ paLT J C) ∧ ((¬ paLT " G " (pAdd C (pMul (natv Z) u8)) ∧ ¬ paLT " G " (lc_record_at U K)) ∧ (¬ paLT " G " " arena-end " ∧ ¬ paLT " G " C)))))") 'lc_lay_order))
		(define finish # from the steps b1 (the changes don't shrink), w1 (places), g5 (generations)
			(list
				(list 'w2 (cat "Q ∧ yp_open M A → ∀ t ∀ x ∀ k ∀ v " past-places) '(!! iald t (!! iald x (!! iald k (!! iald v w1)))))
				(list 'z (cat "Q → " past-parts) '(iand b1 (iand (exp w2) (!! iald g (exp g5)))))
				'z))
		# no matter what was written: the changes stay, and the places too
		(define past-alike
			(apply lemma
				(append
					(list 'lc_past_alike 'local
						(list '(Q wff) '(M N A J class) '(bound t x k v g e f r set) (list 'ng changes-at) (list 'al (cat "Q → yv_alike M N J " G)) '(pl "Q → yv_alike M N (pAdd A blf_places) (pAdd A blf_known)") (list 'cn (cat "Q → yp_field N A blf_change = " G)))
						"Q → lc_past M N A J" (list 'ir (cat "pNat " G " → ¬ paLT " G " " G) 'ordIrrefl))
					(append time-steps
						(append
							(list
								(list 'ci (cat "yp_field N A blf_change = " G " → (paLT (yp_field N A blf_change) " G " ↔ paLT " G " " G ")") '(by congr)) (list 'b1 (cat "Q → ¬ paLT (yp_field N A blf_change) " G) '(by taut cn ci ir ng))
								(list 'px (cat "Q ∧ word_below u1000 x → " (at "N" (place "x")) " = " (at "M" (place "x")) " ∧ " (at "N" (next (place "x"))) " = " (at "M" (next (place "x")))) '(lc_place_keeps (by taut ng wb) (yz_lift pl)))
								(list 'wk (cat "(" was-P ") → lc_was N t " G " " (place "x") " k v → lc_was M t " G " " (place "x") " k v") '(!! lc_was_kept e f cq (yz_lift al) (by taut ng) (by taut px)))
								(list 'wc (cat "yp_field N A blf_change = " G " → (" (was "N" "N") " ↔ lc_was N t " G " " (place "x") " k v)") '(by congr))
								(list 'w1 (cat "Q ∧ yp_open M A → " past-places) '(by taut wk wc cn))
								(list 'g1 (cat gen-P " → " (aged-place "N")) '(by taut au ax bk px))
								(list 'os (cat "Q → lc_change J " G " e → " (at "N" "e") " = " (at "M" "e") " ∧ (" (at "N" (what "e")) " = " (at "M" (what "e")) " ∧ " (at "N" "(pAdd e blf_change_value)") " = " (at "M" "(pAdd e blf_change_value)") ")") '(lc_old_same jq al))
								(list 'cc (cat "yp_field N A blf_change = " G " → (lc_change J (yp_field N A blf_change) e ↔ lc_change J " G " e)") '(by congr))
								(list 'g2 (cat gen-P " → " (aged-change "N")) '(by taut au ae bw os cc cn))
								(list 'g4 (cat gen-P " → " (aged "N")) '(iand (!! iald x g1) (!! iald e g2))) (list 'g5 (cat gen-P " → lc_aged N A J g") 'g4))
							finish)))))
		# SET are the writes, and KEPT how the theorems are called that say what stays; those on the changes and on the arena want HIGH and LOW of it too
		(define (past-of name classes set kept more high low)
			(define (keeps s xs) (ilist '!! (string->symbol (cat "lc_" kept "_keeps" s)) 'p 'a 'lay 'mm 's xs))
					(apply lemma
						(append (list name 'local (append (list '(Q wff) (append '(M N A C U J Z K) (append classes '(class))) bound '(lay "Q → lc_lay M A C U J Z K") '(mm "Q → yi_memory M ∧ yi_memory N") (list 's (cat "Q → ya_same_but M N " set))) more) "Q → lc_past M N A J" (order-step))
							(append where-steps
								(list
									(nat-field "change") '(cf "pNat A → ¬ paLT (pAdd A blf_changes_end) (pAdd (pAdd A blf_change) u8)" lc_change_field) '(cr "pNat (pAdd A blf_change) → ¬ paLT (pAdd A blf_change) (pAdd A blf_change)" ordIrrefl)
									(list 'cn (cat "Q → yp_field N A blf_change = " G) (list 'yv_alike_at (keeps "_change" low) '(yv_inside_is (by taut ng n_change) (by taut ng n_change cr) (by taut ng cf))))
									(list 'al (cat "Q → yv_alike M N J " G) (keeps "" (cons 'rj high))) (list 'pl "Q → yv_alike M N (pAdd A blf_places) (pAdd A blf_known)" (keeps "_places" low))
									'(!! lc_past_alike t x k v g e f r ng al pl cn))))))
		(define idle-set (cat "(lc_idle A " G ")"))
		(define F
			(add-decls F
				(list
					past-alike
					(past-of 'lc_past_idle '() idle-set "idle" '() '() '())
					# an entry too
					(past-of 'lc_past_named '(E) (cat "(union_class (ym_window E u8) " idle-set ")") "named" '((en "Q → pNat E ∧ (¬ paLT E C ∧ ¬ paLT J (pAdd E u8))"))
						'((iand (Lsyl anl en) (Lsyl (Lsyl anr anr) en))) '((iand (Lsyl anl en) (Lsyl (Lsyl anl anr) en)))))))

		# --What `assign` writes
		(define WX (cat "(ym_window " pX " u10)"))
		(define Wc "(ym_window (pAdd A blf_change) u8)")
		(define WG (cat "(ym_window " G " #24)"))
		(define writes (cat "(union_class " WX " (union_class " Wc " (union_class " WG " empty_class)))"))
		(define open-writes (cat "(union_class " WX " (union_class " Wc " " WG "))"))
		(define assigned (cat "yp_assigned M N A " pX " W V"))
		(define un
			(list 'un (cat assigned " → (yi_memory N ∧ (ya_word N " pX " u8 W ∧ ya_word N " (next pX) " u8 V)) ∧ ((¬ yp_open M A → ya_same_but M N " WX ") ∧ (yp_open M A → ya_same_but M N " open-writes " ∧ yp_noted M N A " pX " " G "))") 'Lid))
		(define assign-binders (list '(lay "Q → lc_lay M A C U J Z K") '(mm "Q → yi_memory M") '(xn "Q → pNat X ∧ paLT X u1000") (list 'asg (cat "Q → " assigned))))
		(define classes '(M N A C U J Z K X W V class))
		(define in-writes
			(list
				(list 'u1 (cat "a ∈ " writes " ↔ a ∈ " WX " ∨ a ∈ (union_class " Wc " (union_class " WG " empty_class))") 'in_union)
				(list 'u2 (cat "a ∈ (union_class " Wc " (union_class " WG " empty_class)) ↔ a ∈ " Wc " ∨ a ∈ (union_class " WG " empty_class)") 'in_union)
				(list 'u3 (cat "a ∈ (union_class " WG " empty_class) ↔ a ∈ " WG " ∨ a ∈ empty_class") 'in_union)))
		(define base
			(list (order-step) (list 'o (cat "lc_lay M A C U J Z K → " lay-parts) 'Lid) (place-step 'lp "X") (list 'pk (cat "Q → " (low-of "X")) '(by taut lp lay o xn))
				(nat-field "size") (nat-field "places") (nat-field "known") (nat-field "change") (off-le 'ks "known" "size")
				(list 'pm (cat "Q → yv_piece M A " arena-end) '(by taut lay o))
				(list 'ga (cat "Q → (pNat A ∧ pNat " G ") ∧ ¬ paLT " G " " arena-end) '(by taut lay o od1))))
		(define (words-same x) (cat (at "N" (place x)) " = " (at "M" (place x)) " ∧ " (at "N" (next (place x))) " = " (at "M" (next (place x)))))
		(define F
			(add-decls F
				(list
					(lemma 'lc_order 'local '((I X class)) "(pNat I ∧ pNat X) ∧ ¬ paLT I X → X = I ∨ paLT X I" '(by lia :cert ((0 1))))
					(lemma 'lc_assigned_but'local '((M N A X W V class) (bound a set)) (cat assigned " → ya_same_but M N " writes)
						un (car in-writes) (cadr in-writes) (caddr in-writes)
						(list 'v1 (cat "a ∈ " open-writes " ↔ a ∈ " WX " ∨ a ∈ (union_class " Wc " " WG ")") 'in_union) (list 'v2 (cat "a ∈ (union_class " Wc " " WG ") ↔ a ∈ " Wc " ∨ a ∈ " WG) 'in_union)
						(list 'e1 (cat "(" assigned " ∧ ¬ yp_open M A) → a ∈ " WX " → a ∈ " writes) '(by taut u1)) (list 'e2 (cat "(" assigned " ∧ yp_open M A) → a ∈ " open-writes " → a ∈ " writes) '(by taut u1 u2 u3 v1 v2))
						(list 's1 (cat "(" assigned " ∧ ¬ yp_open M A) → ya_same_but M N " writes) '(ya_same_wider (!! yk_sub a e1) (by taut un)))
						(list 's2 (cat "(" assigned " ∧ yp_open M A) → ya_same_but M N " writes) '(ya_same_wider (!! yk_sub a e2) (by taut un)))
						'(by taut s1 s2))
					(apply lemma
						(append (list 'lc_assigned_loose 'local (append (list '(Q wff) classes '(bound a set)) assign-binders) (cat "Q → ya_same_but M N (lc_loose A " G ")"))
							(append base
								(append in-writes
									(list
										(off-le 'po "order" "places") (nat-field "order") (list 'le1 (le "(pAdd A blf_order)" P pX) 'lc_le) (list 'k16 "pNat u10" (bkM-nat 16)) e8 (list 'k24 "pNat #24" (bkM-nat 24))
										'(cf "pNat A → ¬ paLT (pAdd A blf_changes_end) (pAdd (pAdd A blf_change) u8)" lc_change_field) '(cr "pNat (pAdd A blf_change) → ¬ paLT (pAdd A blf_change) (pAdd A blf_change)" ordIrrefl) (list 'ir (cat "pNat " G " → ¬ paLT " G " " G) 'ordIrrefl)
										(list 'h1 (cat "Q → " (within loose pX (cat "(pAdd " pX " u10)") G)) '(by taut pk ga po n_order n_places le1))
										(list 'h2 (cat "Q → " (within loose "(pAdd A blf_change)" "(pAdd (pAdd A blf_change) u8)" G)) '(by taut ga n_change cf cr))
										(list 'h3 (cat "Q → " (within loose G (cat "(pAdd " G " #24)") G)) '(by taut ga ir))
										(list 'i1 (cat "Q → " WX " ⊆ lc_loose A " G) '(!! lc_loose_in a (by taut ga pk k16) h1))
										(list 'i2 (cat "Q → " Wc " ⊆ lc_loose A " G) '(!! lc_loose_in a (by taut ga n_change e8) h2))
										(list 'i3 (cat "Q → " WG " ⊆ lc_loose A " G) '(!! lc_loose_in a (by taut ga k24) h3))
										(list 'j1 (cat WX " ⊆ lc_loose A " G " → a ∈ " WX " → a ∈ lc_loose A " G) 'sub_mem) (list 'j2 (cat Wc " ⊆ lc_loose A " G " → a ∈ " Wc " → a ∈ lc_loose A " G) 'sub_mem) (list 'j3 (cat WG " ⊆ lc_loose A " G " → a ∈ " WG " → a ∈ lc_loose A " G) 'sub_mem)
										'(j4 "¬ a ∈ empty_class" in_empty)
										(list 'e (cat "Q → a ∈ " writes " → a ∈ lc_loose A " G) '(by taut u1 u2 u3 i1 i2 i3 j1 j2 j3 j4))
										'(ya_same_wider (!! yk_sub a e) (Lsyl (!! lc_assigned_but a) asg)))))))
					(lemma 'lc_assigned_calm 'local (append (list '(Q wff) classes '(bound p a l v set)) assign-binders) "Q → lc_calm M N A C U Z K"
						un '(!! lc_calm_loose p a l v lay (by taut mm asg un) (!! lc_assigned_loose a lay mm xn asg)))
					# the words of another place, 1st lemma: X's window is beside them
					(apply lemma
						(append (list 'lc_assigned_apart 'local (append (list '(Q wff) '(M N A C U J Z K X W V I class) '(bound a set)) (append assign-binders (list '(yn "Q → pNat I ∧ paLT I u1000") (list 'b (cat "Q → ¬ paLT " (place "I") " (pAdd " pX " u10) ∨ ¬ paLT " pX " " (next (next (place "I")))))))) (cat "Q → " (words-same "I")))
							(append base
								(list un
									(place-step 'lq "I") (list 'qk (cat "Q → " (low-of "I")) '(by taut lq lay o yn)) (list 'k16 "pNat u10" (bkM-nat 16)) e8 (list 'k24 "pNat #24" (bkM-nat 24))
									'(cf "pNat A → ¬ paLT (pAdd A blf_changes_end) (pAdd (pAdd A blf_change) u8)" lc_change_field) (off-le 'cp "changes_end" "places") (nat-field "changes_end") '(cn "pNat (pAdd A blf_change) → pNat u8 → pNat (pAdd (pAdd A blf_change) u8)" pAddNat)
									(list 't1 (le "(pAdd (pAdd A blf_change) u8)" "(pAdd A blf_changes_end)" P) 'lc_le) (list 't2 (le "(pAdd (pAdd A blf_change) u8)" P (place "I")) 'lc_le)
									(list 'below (cat "Q → ¬ paLT " (place "I") " (pAdd (pAdd A blf_change) u8)") '(by taut ga qk n_change e8 cn cf cp n_changes_end n_places t1 t2))
									(list 't3 (le (next (next (place "I"))) "(pAdd A blf_known)" arena-end) 'lc_le) (list 't4 (le (next (next (place "I"))) arena-end G) 'lc_le)
									(list 'above (cat "Q → ¬ paLT " arena-end " " (next (next (place "I"))) " ∧ ¬ paLT " G " " (next (next (place "I")))) '(by taut ga qk n_known n_size ks t3 t4))
									(list 'c1 (cat "Q → yv_clear (union_class " WG " empty_class) " (place "I") " " (next (next (place "I")))) '(yv_clear_above k24 (by taut ga qk) (by taut above) yv_clear_none))
									(list 'c2 (cat "Q → yv_clear (union_class " Wc " (union_class " WG " empty_class)) " (place "I") " " (next (next (place "I")))) '(yv_clear_below e8 (by taut ga n_change qk) below c1))
									(list 'c3 (cat "(Q ∧ ¬ paLT " (place "I") " (pAdd " pX " u10)) → yv_clear " writes " " (place "I") " " (next (next (place "I")))) '(yv_clear_below k16 (by taut pk qk) anr (yz_lift c2)))
									(list 'c4 (cat "(Q ∧ ¬ paLT " pX " " (next (next (place "I"))) ") → yv_clear " writes " " (place "I") " " (next (next (place "I")))) '(yv_clear_above k16 (by taut pk qk) anr (yz_lift c2)))
									(list 'c (cat "Q → yv_clear " writes " " (place "I") " " (next (next (place "I")))) '(by taut b c3 c4))
									(list 'pa (cat "pNat A → ¬ paLT " P " A") (list 'lc_off_low (bkM-nat 82504))) (list 't5 (le "A" P (place "I")) 'lc_le)
									(list 'al (cat "Q → yv_alike M N " (place "I") " " (next (next (place "I"))))
										(list 'yv_alike_of 'mm '(by taut asg un) '(Lsyl (!! lc_assigned_but a) asg) 'pm '(by taut ga n_size qk) '(by taut ga qk n_places pa t5) '(by taut above) 'c))
									(list 'i1 (cat "pNat " (place "I") " → ¬ paLT " (place "I") " " (place "I")) 'ordIrrefl) (list 'i2 (cat "pNat " (next (next (place "I"))) " → ¬ paLT " (next (next (place "I"))) " " (next (next (place "I")))) 'ordIrrefl)
									(list 'i3 (cat "pNat " (place "I") " ∧ pNat u8 → ¬ paLT " (next (place "I")) " " (place "I")) 'lc_add_up) (list 'i4 (cat "pNat " (next (place "I")) " ∧ pNat u8 → ¬ paLT " (next (next (place "I"))) " " (next (place "I"))) 'lc_add_up)
									'(iand (yv_alike_at al (yv_inside_is (by taut qk) (by taut qk i1) (by taut qk e8 i4))) (yv_alike_at al (yv_inside_is (by taut qk) (by taut qk e8 i3) (by taut qk i2))))))))
					(apply lemma
						(append (list 'lc_assigned_other 'local (append (list '(Q wff) '(M N A C U J Z K X W V I class) '(bound a set)) (append assign-binders '((yn "Q → pNat I ∧ paLT I u1000") (ne "Q → ¬ I = X")))) (cat "Q → " (words-same "I")))
							(append base
								(list
									'(t "(pNat I ∧ pNat X) ∧ ¬ paLT I X → X = I ∨ paLT X I" lc_order) '(c "X = I → I = X" Teqcom)
									(list 'bf (cat "(pNat " P " ∧ (pNat X ∧ pNat I)) ∧ paLT X I → ¬ paLT " (place "I") " (pAdd " pX " u10) ∧ ¬ paLT " (next (place "I")) " (pAdd " pX " u10)") 'rl_before)
									(list 'af (cat "(pNat " P " ∧ (pNat X ∧ pNat I)) ∧ paLT I X → ¬ paLT " pX " " (next (place "I")) " ∧ ¬ paLT " pX " " (next (next (place "I")))) 'rl_after)
									(list 'b (cat "Q → ¬ paLT " (place "I") " (pAdd " pX " u10) ∨ ¬ paLT " pX " " (next (next (place "I")))) '(by taut ga xn yn ne n_places t c bf af))
									'(!! lc_assigned_apart a lay mm xn asg yn b)))))
					# the new words
					(apply lemma
						(append (list 'lc_assigned_word 'local (append (list '(Q wff) classes '(bound a set)) assign-binders) (cat "Q → " (at "N" pX) " = W"))
							(append base
								(list un e8
									(list 'pa (cat "pNat A → ¬ paLT " P " A") (list 'lc_off_low (bkM-nat 82504))) (list 't1 (le "A" P pX) 'lc_le) (list 't2 (le (next pX) "(pAdd A blf_known)" arena-end) 'lc_le)
									(list 'ar (cat "Q → ya_area M " pX " u8") (list 'yv_piece_by '(La1i e8) 'pm '(by taut pk) '(by taut ga pk n_places pa t1) '(by taut ga pk n_known n_size ks t2)))
									(list 'an (cat "Q → ya_area N " pX " u8") '(ya_area_same (Lsyl (!! lc_assigned_but a) asg) ar))
									(list 'g (cat "yi_memory N ∧ ya_area N " pX " u8 → ya_word N " pX " u8 W → " (at "N" pX) " = W") 'yp_get)
									'(by taut g an asg un))))))))

		(define open-Q "(Q ∧ yp_open M A)")
		(define shut-Q "(Q ∧ ¬ yp_open M A)")
		(define area-binder (list 'ar (cat "Q → yp_open M A → ya_area M " G " #24")))
		(define (value x) (cat "(pAdd " x " blf_change_value)"))
		(define note (cat (at "N" G) " = " pX " ∧ (" (at "N" (what G)) " = " (at "M" pX) " ∧ " (at "N" (value G)) " = " (at "M" (next pX)) ")"))
		(define (read-of step r w)
			(list step (cat "yi_memory N ∧ ya_area N " r " u8 → ya_word N " r " u8 " w " → " (at "N" r) " = " w) 'yp_get))
		(define (entry-same e) (cat (at "N" e) " = " (at "M" e) " ∧ (" (at "N" (what e)) " = " (at "M" (what e)) " ∧ " (at "N" (value e)) " = " (at "M" (value e)) ")"))
		(define assigned-steps
			(list un
				(list 'nq (cat open-Q " → yp_field N A blf_change = " H " ∧ (" note ")") '(!! lc_assigned_noted a lay mm xn asg ar))
				(list 'sq (cat shut-Q " → yp_field N A blf_change = " G) '(!! lc_assigned_shut a lay mm xn asg))
				(list 'al (cat "Q → yv_alike M N J " G) '(!! lc_loose_keeps p a lay (by taut mm asg un) (!! lc_assigned_loose a lay mm xn asg) rj))
				(list 'ok (cat "Q ∧ (word_below u1000 x ∧ ¬ x = X) → " (words-same "x")) '(!! lc_assigned_other a (yz_lift lay) (yz_lift mm) (yz_lift xn) (yz_lift asg) (by taut wb) (by taut)))))
		(define F
			(add-decls F
				(list
					(lemma 'lc_fits_1'local '((G class)) "pNat G → ¬ paLT (pAdd G #24) (pAdd G #8)" '(by lia))
					(lemma 'lc_fits_2 'local '((G class)) "pNat G → ¬ paLT (pAdd G #24) (pAdd (pAdd G #8) #8)" '(by lia))
					(lemma 'lc_fits_3 'local '((G class)) "pNat G → ¬ paLT (pAdd G #24) (pAdd (pAdd G #16) #8)" '(by lia))
					(apply lemma
						(append (list 'lc_assigned_noted 'local (append (list '(Q wff) classes '(bound a set)) (append assign-binders (list area-binder))) (cat open-Q " → yp_field N A blf_change = " H " ∧ (" note ")"))
							(append base
								(list un e8 (list 'k16 "pNat u10" (bkM-nat 16)) (list 'k24 "pNat #24" (bkM-nat 24))
									(list 'nt (cat "yp_noted M N A " pX " " G " → ((ya_word N " G " u8 " pX " ∧ ya_word N (pAdd " G " u8) u8 (" (at "M" pX) ")) ∧ ya_word N (pAdd " G " u10) u8 (" (at "M" (next pX)) ")) ∧ ya_word N (pAdd A blf_change) u8 " H) 'Lid)
									(list 'er (cat H " = " H) 'mEqId)
									(list 'pc (cat open-Q " → yv_piece M " G " " H) '(yv_piece_whole k24 (by taut ar) (La1i er)))
									(list 'f0 (cat "pNat " G " → ¬ paLT " G " " G) 'ordIrrefl)
									(list 'f1 (cat "pNat " G " → ¬ paLT " H " (pAdd " G " u8)") 'lc_fits_1) (list 'f2 (cat "pNat " G " → ¬ paLT " H " (pAdd (pAdd " G " u8) u8)") 'lc_fits_2) (list 'f3 (cat "pNat " G " → ¬ paLT " H " (pAdd (pAdd " G " u10) u8)") 'lc_fits_3)
									(list 'f4 (cat "pNat " G " → ¬ paLT (pAdd " G " u8) " G) (list 'lc_off_low (bkM-nat 8))) (list 'f5 (cat "pNat " G " → ¬ paLT (pAdd " G " u10) " G) (list 'lc_off_low (bkM-nat 16)))
									(list 'n1 (cat "pNat " G " → pNat (pAdd " G " u8)") (list 'lc_add_nat (bkM-nat 8))) (list 'n2 (cat "pNat " G " → pNat (pAdd " G " u10)") (list 'lc_add_nat (bkM-nat 16)))
									(list 'sm (cat open-Q " → ya_same_but M N " writes) '(yz_lift (Lsyl (!! lc_assigned_but a) asg)))
									(list 'a1 (cat open-Q " → ya_area N " G " u8") '(ya_area_same sm (yv_piece_by (La1i e8) pc (by taut ga) (by taut ga f0) (by taut ga f1))))
									(list 'a2 (cat open-Q " → ya_area N (pAdd " G " u8) u8") '(ya_area_same sm (yv_piece_by (La1i e8) pc (by taut ga n1) (by taut ga f4) (by taut ga f2))))
									(list 'a3 (cat open-Q " → ya_area N (pAdd " G " u10) u8") '(ya_area_same sm (yv_piece_by (La1i e8) pc (by taut ga n2) (by taut ga f5) (by taut ga f3))))
									'(cf "pNat A → ¬ paLT (pAdd A blf_changes_end) (pAdd (pAdd A blf_change) u8)" lc_change_field) (off-le 'cs "changes_end" "size") (nat-field "changes_end") '(cn "pNat (pAdd A blf_change) → pNat u8 → pNat (pAdd (pAdd A blf_change) u8)" pAddNat)
									(list 't1 (le "(pAdd (pAdd A blf_change) u8)" "(pAdd A blf_changes_end)" arena-end) 'lc_le) (list 'cl "pNat A → ¬ paLT (pAdd A blf_change) A" (list 'lc_off_low (bkM-nat 12648)))
									(list 'a4 (cat open-Q " → ya_area N (pAdd A blf_change) u8")
										(list 'ya_area_same 'sm (list 'yv_piece_by '(La1i e8) '(yz_lift pm) '(by taut ga n_change) '(by taut ga cl) '(by taut ga e8 n_change cn n_changes_end n_size cf cs t1))))
									(read-of 'r1 G pX) (read-of 'r2 (cat "(pAdd " G " u8)") (cat "(" (at "M" pX) ")")) (read-of 'r3 (cat "(pAdd " G " u10)") (cat "(" (at "M" (next pX)) ")")) (read-of 'r4 "(pAdd A blf_change)" H)
									(list 'w (cat open-Q " → (yi_memory N ∧ ((ya_word N " G " u8 " pX " ∧ ya_word N (pAdd " G " u8) u8 (" (at "M" pX) ")) ∧ ya_word N (pAdd " G " u10) u8 (" (at "M" (next pX)) "))) ∧ ya_word N (pAdd A blf_change) u8 " H) '(by taut asg un nt))
									(list 'e1 (cat open-Q " → " (at "N" G) " = " pX) '(by taut w r1 a1)) (list 'e2 (cat open-Q " → " (at "N" (cat "(pAdd " G " u8)")) " = " (at "M" pX)) '(by taut w r2 a2)) (list 'e3 (cat open-Q " → " (at "N" (cat "(pAdd " G " u10)")) " = " (at "M" (next pX))) '(by taut w r3 a3))
									(list 'e4 (cat open-Q " → " (at "N" "(pAdd A blf_change)") " = " H) '(by taut w r4 a4))
									'(iand e4 (iand e1 (iand e2 e3)))))))
					(apply lemma
						(append (list 'lc_assigned_shut 'local (append (list '(Q wff) classes '(bound a set)) assign-binders) (cat shut-Q " → yp_field N A blf_change = " G))
							(append base
								(list un e8 (list 'k16 "pNat u10" (bkM-nat 16)) (list 'u (cat "a ∈ (union_class " WX " empty_class) ↔ a ∈ " WX " ∨ a ∈ empty_class") 'in_union)
									(list 'mn (cat shut-Q " → yi_memory N") '(by taut asg un))
									(list 'e (cat shut-Q " → a ∈ " WX " → a ∈ (union_class " WX " empty_class)") '(by taut u))
									(list 's (cat shut-Q " → ya_same_but M N (union_class " WX " empty_class)") '(ya_same_wider (!! yk_sub a e) (by taut asg un)))
									'(cf "pNat A → ¬ paLT (pAdd A blf_changes_end) (pAdd (pAdd A blf_change) u8)" lc_change_field) (off-le 'cp "changes_end" "places") (off-le 'cs "changes_end" "size") (nat-field "changes_end") '(cn "pNat (pAdd A blf_change) → pNat u8 → pNat (pAdd (pAdd A blf_change) u8)" pAddNat)
									(list 't1 (le "(pAdd (pAdd A blf_change) u8)" "(pAdd A blf_changes_end)" arena-end) 'lc_le) (list 't2 (le "(pAdd (pAdd A blf_change) u8)" "(pAdd A blf_changes_end)" P) 'lc_le) (list 't3 (le "(pAdd (pAdd A blf_change) u8)" P pX) 'lc_le)
									(list 'cl "pNat A → ¬ paLT (pAdd A blf_change) A" (list 'lc_off_low (bkM-nat 12648)))
									(list 'q (cat shut-Q " → (pNat (pAdd A blf_change) ∧ pNat (pAdd (pAdd A blf_change) u8)) ∧ (¬ paLT " arena-end " (pAdd (pAdd A blf_change) u8) ∧ ¬ paLT " pX " (pAdd (pAdd A blf_change) u8))") '(by taut ga pk n_change e8 cn n_changes_end n_places n_size cf cp cs t1 t2 t3))
									(list 'nn (cat shut-Q " → (pNat A ∧ pNat " arena-end ") ∧ (pNat (pAdd A blf_change) ∧ pNat (pAdd (pAdd A blf_change) u8))") '(by taut ga n_size q))
									(list 'c (cat shut-Q " → yv_clear (union_class " WX " empty_class) (pAdd A blf_change) (pAdd (pAdd A blf_change) u8)") '(yv_clear_above k16 (by taut pk q) (by taut q) yv_clear_none))
									(list 'al (cat shut-Q " → yv_alike M N (pAdd A blf_change) (pAdd (pAdd A blf_change) u8)")
										(list 'yv_alike_of '(yz_lift mm) 'mn 's '(yz_lift pm) 'nn '(by taut q ga cl) '(by taut q) 'c))
									'(i1 "pNat (pAdd A blf_change) → ¬ paLT (pAdd A blf_change) (pAdd A blf_change)" ordIrrefl) '(i2 "pNat (pAdd (pAdd A blf_change) u8) → ¬ paLT (pAdd (pAdd A blf_change) u8) (pAdd (pAdd A blf_change) u8)" ordIrrefl)
									'(yv_alike_at al (yv_inside_is (by taut q) (by taut q i1) (by taut q i2)))))))

					(apply lemma
						(append
							(list 'lc_assigned_aged 'local
								(append (list '(Q wff) classes bound) (append assign-binders (list area-binder (list 'gw (cat "Q → yw_lshr u40 u10 W = " gen))))) (cat gen-P " → lc_aged N A J g") (order-step))
							(append lay-steps
								(append assigned-steps
									(list
										(list 'ag (cat "lc_aged M A J g ∧ (pNat X ∧ paLT X u1000) → ¬ paLT g " (born "M" pX)) '(!! lc_aged_at x e r))
										(list 'wd (cat "Q → " (at "N" pX) " = W") '(!! lc_assigned_word a lay mm xn asg))
										(list 'y1 (cat "x = X → " (at "N" (place "x")) " = " (at "N" pX)) '(by congr)) (list 'y2 (cat (at "N" (place "x")) " = " (at "N" pX) " ∧ " (at "N" pX) " = W → " (at "N" (place "x")) " = W") '(mEqTrd anl anr))
										(list 'y3 (cat (at "N" (place "x")) " = W → (paLT g " (born "N" (place "x")) " ↔ paLT g (yw_lshr u40 u10 W))") '(by congr)) (list 'y4 (cat "yw_lshr u40 u10 W = " gen " → (paLT g (yw_lshr u40 u10 W) ↔ paLT g " gen ")") '(by congr))
										(list 'y5 (cat gen-P " ∧ x = X → ¬ paLT g " (born "N" (place "x"))) '(by taut wd gw y1 y2 y3 y4))
										(list 'y6 (cat gen-P " ∧ ¬ x = X → " (aged-place "N")) '(by taut au ax bk ok))
										(list 'g1 (cat gen-P " → " (aged-place "N")) '(by taut y5 y6))
										(list 'os (cat "Q → lc_change J " G " e → " (entry-same "e")) '(lc_old_same jq al))
										(list 'mj (cat "Q → (lc_change J " H " e ↔ lc_change J " G " e ∨ e = " G ")") '(Lsyl lc_change_more jq))
										(list 'v1 (cat "e = " G " → " (at "N" (what "e")) " = " (at "N" (what G))) '(by congr)) (list 'v2 (cat (at "N" (what "e")) " = " (at "N" (what G)) " ∧ " (at "N" (what G)) " = " (at "M" pX) " → " (at "N" (what "e")) " = " (at "M" pX)) '(mEqTrd anl anr))
										(list 'v3 (cat (at "N" (what "e")) " = " (at "M" pX) " → (paLT g " (born "N" (what "e")) " ↔ paLT g " (born "M" pX) ")") '(by congr))
										(list 'cc (cat "yp_field N A blf_change = " G " → (lc_change J (yp_field N A blf_change) e ↔ lc_change J " G " e)") '(by congr)) (list 'cd (cat "yp_field N A blf_change = " H " → (lc_change J (yp_field N A blf_change) e ↔ lc_change J " H " e)") '(by congr))
										(list 'v4 (cat gen-P " → lc_change J " G " e → ¬ paLT g " (born "N" (what "e"))) '(by taut au ae bw os))
										(list 'v5 (cat "(" gen-P " ∧ yp_open M A) ∧ e = " G " → ¬ paLT g " (born "N" (what "e"))) '(by taut nq v1 v2 v3 ag xn))
										(list 'v6 (cat gen-P " ∧ yp_open M A → " (aged-change "N")) '(by taut v4 v5 nq cd mj)) (list 'v7 (cat gen-P " ∧ ¬ yp_open M A → " (aged-change "N")) '(by taut v4 sq cc))
										(list 'g2 (cat gen-P " → " (aged-change "N")) '(by taut v6 v7))
										(list 'g4 (cat gen-P " → " (aged "N")) '(iand (!! iald x g1) (!! iald e g2)))
										'g4)))))
					(apply lemma
						(append
							(list 'lc_past_assigned 'local
								(append (list '(Q wff) classes bound) (append assign-binders (list area-binder (list 'gw (cat "Q → yw_lshr u40 u10 W = " gen))))) "Q → lc_past M N A J" (order-step))
							(append lay-steps
								(append assigned-steps
									(let ((ctx (cat "(" open-Q " ∧ " behind ")")))
										(list
											(list 'ci (cat "yp_field N A blf_change = " G " → (paLT (yp_field N A blf_change) " G " ↔ paLT " G " " G ")") '(by congr)) (list 'cj (cat "yp_field N A blf_change = " H " → (paLT (yp_field N A blf_change) " G " ↔ paLT " H " " G ")") '(by congr))
											(list 'hl (cat "pNat " G " → ¬ paLT " H " " G) (list 'lc_off_low (bkM-nat 24)))
											(list 'b1 (cat "Q → ¬ paLT (yp_field N A blf_change) " G) '(by taut nq sq ci cj hl ir ng))
											(list 'cx (cat "x = X → " (place "x") " = " pX) '(by congr))
											(list 'co (cat ctx " → (pNat J ∧ yl_div #24 J t) ∧ (yl_div #24 J " G " ∧ ¬ paLT " G " t)") '(by taut ng dt))
											(list 'e1 (cat ctx " → lc_change t " G " e → " (entry-same "e")) '(lc_old_same co (yz_lift (yz_lift al)))) (list 'f1 (cat ctx " → lc_change t " G " f → " (entry-same "f")) '(lc_old_same co (yz_lift (yz_lift al))))
											(list 'm1 (cat ctx " → (lc_change t " H " e ↔ lc_change t " G " e ∨ e = " G ")") '(Lsyl lc_change_more co)) (list 'm2 (cat ctx " → (lc_change t " H " f ↔ lc_change t " G " f ∨ f = " G ")") '(Lsyl lc_change_more co))
											(list 'e2 (cat ctx " → (lc_change t " H " e ↔ lc_change t " G " e ∨ (yp_open M A ∧ e = " G "))") '(by taut m1)) (list 'f2 (cat ctx " → (lc_change t " H " f ↔ lc_change t " G " f ∨ (yp_open M A ∧ f = " G "))") '(by taut m2))
											(list 'n1 (cat ctx " ∧ yp_open M A → " note) '(by taut nq))
											(list 'o1 (cat ctx " → ¬ (yp_open M A ∧ " (place "x") " = " pX ") → " (words-same "x")) '(by taut ok cx))
											(list 'wk (cat ctx " → lc_was N t " H " " (place "x") " k v → " (was "M" "M")) '(!! lc_was_back e f (Lsyl yn_number (by taut ng)) e1 e2 f1 f2 n1 o1))
											(list 'wc (cat "yp_field N A blf_change = " H " → (" (was "N" "N") " ↔ lc_was N t " H " " (place "x") " k v)") '(by congr))
											(list 'w1 (cat open-Q " → " past-places) '(by taut wk wc nq))
											(list 'g5 (cat gen-P " → lc_aged N A J g") '(!! lc_assigned_aged p a t x k v g e f r lay mm xn asg ar gw))))
									finish)))))))
		))
