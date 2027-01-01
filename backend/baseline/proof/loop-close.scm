# The invariant behind the end of a body: M is the memory at the record, E that at `ended`, and N that at `next`, where `body` is 0
#
#   lc_known_close, lc_rest_close the state with no body open: the addresses of the blocks are below that of `pos`, as the end wrote something
#   lc_next_between            a state with no body open is the invariant
#   lc_close                   all of it for an end with the open statement at E
(define-library (backend baseline proof loop-close)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-ne)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof labels-still) spared-field)
		(only (backend baseline proof regs-calls) field-area field-at outs)
		(only (backend baseline proof loop-gone) laid-text state-hyps run-text)
		(prefix (only (backend baseline proof loop-ending) F) backend/baseline/proof/loop-ending:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-close"))
		(import-unit F backend/baseline/proof/loop-ending:F)
		(define cat string-append)
		(define (sym . s) (string->symbol (apply cat s)))
		(define dec number->string)
		(define (read m f) (cat "yp_field " m " A blf_" f))
		(define (f m x) (cat "(" (read m x) ")"))
		(define records-same "yv_alike M N U (lc_record_at U K)")

		# --The blocks that have an address
		(define (seen-1 m) (cat "(pr l mz ∈ D → (∃ x pr l x ∈ W ∧ ∃ v ll_set (ll_entry " m " C l) v))"))
		(define (other-at m) (cat "(word_below (natv Z) y ∧ ll_set (ll_entry " m " C y) v → l = y)"))
		(define (seen-2 m i k) (cat "(word_below (natv Z) l ∧ ll_set (ll_entry " m " C l) v → (¬ paLT (x_addr " i ") v ∧ (" k " = mz → paLT v (x_addr " i "))) ∧ ∀ y " (other-at m) ")"))
		(define (known m i k) (cat "∀ l " (seen-1 m) " ∧ ∀ l ∀ v " (seen-2 m i k)))
		(define (rest-parts m s p i k)
			(cat "((" (read m "open") " = lc_record_at U K ∧ " (read m "body") " = " k ") ∧ (" (read m "entry_count") " = mz ∧ " (read m "longest") " = blc_most)) ∧ (((lc_waiting V K ∧ lc_arms_read O W Y F V) ∧ (lc_records " m " A U V ∧ lc_gens " m " A U J K " p ")) ∧ (lc_sites " m " U Z " s " K ∧ (lc_known W " m " C Z D " i " " k " ∧ lc_first " m " A C D " p " " i " " k ")))"))
		(define (moved f w) (cat (read "N" f) " = " (read "M" f) " → (" (read "N" f) " = " w " ↔ " (read "M" f) " = " w ")"))
		(define start "(pAdd elf_entry (Tb0 (Tb1 u2)))")
		(define F
			(add-decls F
				(list
					(lemma 'lc_addr_below 'local '((B I X V class)) "((pNat B ∧ pNat I) ∧ (pNat X ∧ pNat V)) ∧ (paLT I X ∧ ¬ paLT (pAdd B I) V) → ¬ paLT (pAdd B X) V ∧ paLT V (pAdd B X)" '(iand (by lia :cert ((1 1) (0 1))) (by lia :cert ((1 1) (0 1)))))
					(lemma 'lc_known_close 'local '((Q wff) (W M N C Z D I X class) (bound l v y x set) (sn "Q → lc_seen M N C Z") (bl "Q → pr l x ∈ W → word_below (natv Z) l") (iy "Q → (pNat I ∧ pNat X) ∧ paLT I X") (h "Q → lc_known W M C Z D I u1")) "Q → lc_known W N C Z D X mz"
						(list 'o (cat "lc_known W M C Z D I u1 → " (known "M" "I" "u1")) 'Lid) (list 'i1 (cat "∀ l " (seen-1 "M") " → " (seen-1 "M")) '(!! eal l)) (list 'i2 (cat "∀ l ∀ v " (seen-2 "M" "I" "u1") " → " (seen-2 "M" "I" "u1")) '(Lsyl (!! eal v) (!! eal l))) (list 'i3 (cat "∀ y " (other-at "M") " → " (other-at "M")) '(!! eal y))
						'(s1 "lc_seen M N C Z → (word_below (natv Z) l → (ll_set (ll_entry N C l) v ↔ ll_set (ll_entry M C l) v))" (by inst (lc_seen M N C Z) l v)) '(s2 "lc_seen M N C Z → (word_below (natv Z) y → (ll_set (ll_entry N C y) v ↔ ll_set (ll_entry M C y) v))" (by inst (lc_seen M N C Z) y v))
						'(b1 "pr l x ∈ W → Q → word_below (natv Z) l" (by taut bl)) '(b2 "∃ x pr l x ∈ W → Q → word_below (natv Z) l" (!! eex x b1))
						'(e1 "(Q ∧ word_below (natv Z) l) → ll_set (ll_entry M C l) v → ll_set (ll_entry N C l) v" (by taut sn s1)) '(e2 "(Q ∧ word_below (natv Z) l) → ∃ v ll_set (ll_entry M C l) v → ∃ v ll_set (ll_entry N C l) v" (!! eximd v e1))
						(list 'k1 (cat "Q → " (seen-1 "N")) '(by taut h o i1 b2 e2))
						'(vn "ll_set (ll_entry M C l) v → pNat v" anl) (list 'kb "pNat u400000" (bkM-nat 4194304))
						'(up "((pNat u400000 ∧ pNat I) ∧ (pNat X ∧ pNat v)) ∧ (paLT I X ∧ ¬ paLT (x_addr I) v) → ¬ paLT (x_addr X) v ∧ paLT v (x_addr X)" lc_addr_below)
						'(k2 "(Q ∧ (word_below (natv Z) l ∧ ll_set (ll_entry N C l) v)) → ¬ paLT (x_addr X) v ∧ (mz = mz → paLT v (x_addr X))" (by taut h o i2 sn s1 vn kb up iy))
						(list 'k3 (cat "(Q ∧ (word_below (natv Z) l ∧ ll_set (ll_entry N C l) v)) → " (other-at "N")) '(by taut h o i2 i3 sn s1 s2))
						(list 'k4 (cat "Q → " (seen-2 "N" "X" "mz")) '(exp (iand k2 (!! iald y k3))))
						(list 'z (cat "Q → " (known "N" "X" "mz")) '(iand (!! iald l k1) (!! iald l (!! iald v k4)))) '(y1 "Q → lc_known W N C Z D X mz" z) 'y1)
					(lemma 'lc_first_close 'local '((N A C D L X class)) "lc_first N A C D L X u1 → lc_first N A C D L X mz"
						(list 'o (cat "lc_first N A C D L X u1 → ((u1 = mz ∧ D = empty_class) ∧ ((L = u40 ∧ X = blc_head_size) ∧ yp_field N A blf_blocks_seen = mz)) ∨ (pr mz mz ∈ D ∧ ll_set (ll_entry N C mz) " start ")") 'Lid)
						(list 'o2 (cat "((mz = mz ∧ D = empty_class) ∧ ((L = u40 ∧ X = blc_head_size) ∧ yp_field N A blf_blocks_seen = mz)) ∨ (pr mz mz ∈ D ∧ ll_set (ll_entry N C mz) " start ") → lc_first N A C D L X mz") 'Lid)
						'(nz "¬ u1 = mz" yx_not_same) '(by taut o o2 nz))

					# --The state
					(lemma 'lc_rest_close 'local
						(list '(Q wff) '(O W Y F Z A C U J M N V K S R D P I L X Out End class) '(bound l v x y p k i g r d q t j s f w set)
							'(nn "Q → ((pNat A ∧ pNat U) ∧ (pNat J ∧ pNat K)) ∧ pNat (yp_field M A blf_last_block)") (list 'al (cat "Q → " records-same)) '(sn "Q → lc_seen M N C Z") '(pa "Q → lc_past M N A J") '(fo "Q → yp_field M A blf_opens = U")
							'(mk "Q → yj_branches M U (lc_record_at U K) J (yp_field M A blf_change) Out End") '(bl "Q → pr l x ∈ W → word_below (natv Z) l") '(pl "Q → (pNat P ∧ pNat L) ∧ ¬ paLT L P") '(iy "Q → (pNat I ∧ pNat X) ∧ paLT I X") '(s1 "Q → S ⊆ R") '(s2 "Q → pair p (pair l k) ∈ R → pair p (pair l k) ∈ S ∨ paLT l (natv Z)")
							(list 'e1 (cat "Q → " (read "N" "open") " = " (read "M" "open"))) (list 'e2 (cat "Q → " (read "N" "body") " = mz")) (list 'e3 (cat "Q → " (read "N" "entry_count") " = " (read "M" "entry_count"))) (list 'e4 (cat "Q → " (read "N" "longest") " = " (read "M" "longest")))
							(list 'fl (cat "Q → " (read "N" "last_block") " = " (read "M" "last_block") " ∧ " (read "N" "gen") " = " (read "M" "gen"))) '(h0 "Q → lc_rest O W Y F Z A C U J M V K S D P I u1"))
						"Q → lc_rest O W Y F Z A C U J N V K R D L X mz"
						(list 'h (cat "Q → " (rest-parts "M" "S" "P" "I" "u1")) 'h0)
						'(nj "Q → pNat J" (by taut nn)) '(np "Q → ((pNat P ∧ pNat L) ∧ pNat (yp_field M A blf_last_block)) ∧ ¬ paLT L P" (by taut nn pl)) '(n "Q → pNat U ∧ pNat K" (by taut nn))
						(list 'm1 (moved "open" "lc_record_at U K") '(by congr)) (list 'm3 (moved "entry_count" "mz") '(by congr)) (list 'm4 (moved "longest" "blc_most") '(by congr))
						(list 'f1 (cat "Q → (" (read "N" "open") " = lc_record_at U K ∧ " (read "N" "body") " = mz) ∧ (" (read "N" "entry_count") " = mz ∧ " (read "N" "longest") " = blc_most)") '(by taut h e1 e2 e3 e4 m1 m3 m4))
						'(r1 "Q → lc_records N A U V" (!! lc_records_step i k g r x p d q t v y j s f w n al nj pa (by taut h fo) mk (by taut h) (by taut h)))
						'(r2 "Q → lc_gens N A U J K L" (!! lc_gens_step i g t x k v n al pa np fl (Lsyl (Lsyl anr (Lsyl anr (Lsyl anl anr))) h)))
						'(r3 "Q → lc_sites N U Z R K" (!! lc_sites_step p l k i n al s1 s2 (Lsyl (Lsyl anl (Lsyl anr anr)) h)))
						'(kn "Q → lc_known W M C Z D I u1" (Lsyl (Lsyl anl (Lsyl anr (Lsyl anr anr))) h))
						'(r4 "Q → lc_known W N C Z D X mz" (!! lc_known_close l v y x sn bl iy kn))
						'(r5 "Q → lc_first N A C D L X mz" (Lsyl lc_first_close (!! lc_first_step l v x y sn bl kn (Lsyl (Lsyl anr (Lsyl anr (Lsyl anr anr))) h))))
						(list 'z (cat "Q → " (rest-parts "N" "R" "L" "X" "mz")) '(iand f1 (iand (iand (Lsyl (Lsyl anl (Lsyl anl anr)) h) (iand r1 r2)) (iand r3 (iand r4 r5)))))
						'(y1 "Q → lc_rest O W Y F Z A C U J N V K R D L X mz" z)
						'y1)
					(lemma 'lc_next_between 'local
						'((O W Y F Z G A H B C U J M class) (bound v c e d p i set) (Q (wff v c e d p i)) (st "Q → lc_state O W Y F Z G A H B C U J M v c e d p i mz")
							(a "Q → yp_field M A blf_held = mz ∧ (lc_after O W Y F v c p d ∧ lc_open W M A H B C U Z e v d empty_class)"))
						"Q → lc_next O W Y F Z G A H B C U J M"
						'(y "Q → lc_between O W Y F Z G A H B C U J M v c e d p i" (iand st a)) '(z "Q → lc_between O W Y F Z G A H B C U J M v c e d p i ∨ lc_inside O W Y F Z G A H B C U J M v c e d p i" (Lsyl orl y))
						'(w "Q → ∃ v ∃ c ∃ e ∃ d ∃ p ∃ i (lc_between O W Y F Z G A H B C U J M v c e d p i ∨ lc_inside O W Y F Z G A H B C U J M v c e d p i)"
							(Lsyl (!! iex v) (Lsyl (!! iex c) (Lsyl (!! iex e) (Lsyl (!! iex d) (Lsyl (!! iex p) (Lsyl (!! iex i) z)))))))
						'(t "Q → lc_next O W Y F Z G A H B C U J M" w) 't)
					# the open statement doesn't read `body`
					(lemma 'lc_open_same 'local '((Q wff) (W M N A H B C U Z S V D P class) (bound e l set) (o "Q → lc_open W M A H B C U Z S V D empty_class") (le "Q → lc_less N S M S A H B C Z") (q "Q → lc_waiting V P ∧ lc_quads N M U P")) "Q → lc_open W N A H B C U Z S V D empty_class"
						'(a "lc_waiting V P ∧ lc_quads N M U P → lc_arms_code W N H U Z V e l → lc_arms_code W M H U Z V e l" lc_arms_same)
						'(!! lc_open_step e l o le (iand (Lsyl (Lsyl anl anr) anr) (by taut q a)))))))

		# --The write of `body`
		(define body-window "(union_class (ym_window (pAdd A #12584) #8) empty_class)")
		(define (kept x n) (list (sym "k_" x) (cat "Q → " (read "N" x) " = " (read "E" x)) (list 'rl_get_same 'mm (field-area n 'ae 'nb) 'sw (outs (field-at n 'nb) (list (field-at 12584 'nb)) 'none))))
		(define (from-e x) (list (sym "j_" x) (cat "Q → " (read "N" x) " = " (read "M" x)) (list 'mEqTrd (sym "k_" x) (list (sym "lc_kept_" x) 'nb 'ca))))
		(define entries "(pAdd C (pMul (natv Z) u8))")
		(define arena "(pAdd A blc_size_arena)")
		(define change-e (f "E" "change"))
		(define F
			(add-decls F
				(list
					(lemma 'lc_pos_up 'local '((H I J class)) "((pNat H ∧ pNat I) ∧ pNat J) ∧ paLT (pAdd H I) (pAdd H J) → paLT I J" '(by lia :cert ((0 1))))
					(lemma 'lc_close 'local
						(list '(Q wff) '(O W Y F A In Stop C Z U J H End Source B M E N V K S R D P L I X class) '(bound l v x y p k i g r d q t j s f w a e n o set)
							'(m "Q → yi_memory M") '(b "Q → yb_bits u40 A") (list 'ss (cat "Q → yv_state M A" run-text)) '(me "Q → yi_memory E") (list 'se (cat "Q → yv_state E A" run-text)) '(mn "Q → yi_memory N") (list 'sw (cat "Q → ya_same_but E N " body-window)) '(e2 "Q → yp_field N A blf_body = mz")
							'(mk "Q → yj_branches M U (lc_record_at U K) J (yp_field M A blf_change) H End") '(bl "Q → pr l x ∈ W → word_below (natv Z) l") '(st "Q → lc_state O W Y F Z In A H B C U J M V K S D P I u1") '(hm "Q → yp_field M A blf_held = mz")
							'(go "Q → lc_gone M E A C U J Z K H B S R") '(s1 "Q → S ⊆ R") '(s2 "Q → pair p (pair l k) ∈ R → pair p (pair l k) ∈ S ∨ paLT l (natv Z)")
							'(nx "Q → yp_field E A blf_next = pAdd In L") '(px "Q → yp_field E A blf_pos = pAdd H X") '(pl "Q → (pNat P ∧ pNat L) ∧ ¬ paLT L P") '(iy "Q → (pNat I ∧ pNat X) ∧ paLT I X")
							'(op "Q → lc_open W E A H B C U Z R V D empty_class"))
						"Q → lc_state O W Y F Z In A H B C U J N V K R D L X mz ∧ (yp_field N A blf_held = mz ∧ lc_open W N A H B C U Z R V D empty_class)"
						(list 'w1 (cat "Q → " (laid-text "M")) '(lc_laid_where m b ss)) '(nb "Q → pNat A" (yz_nat b)) '(ae "Q → ya_area E A blc_size_arena" (lw_arena se b)) '(mm "Q → yi_memory E ∧ yi_memory N" (iand me mn))
						'(gg "Q → (lc_calm M E A C U Z K ∧ lc_past M E A J) ∧ (ll_state E A H B C (natv Z) R ∧ ll_less E (yp_field E A blf_pos) R M (yp_field M A blf_pos) S H B C (natv Z))" go) '(ca "Q → lc_calm M E A C U Z K" (Lsyl (Lsyl anl anl) gg)) '(le0 "Q → ll_state E A H B C (natv Z) R" (Lsyl (Lsyl anl anr) gg))
						'(so "lc_state O W Y F Z In A H B C U J M V K S D P I u1 → ((pNat P ∧ yp_field M A blf_next = pAdd In P) ∧ (pNat I ∧ yp_field M A blf_pos = pAdd H I)) ∧ (ll_state M A H B C (natv Z) S ∧ lc_rest O W Y F Z A C U J M V K S D P I u1)" Lid)
						'(rr "Q → lc_rest O W Y F Z A C U J M V K S D P I u1" (Lsyl (Lsyl (Lsyl anr anr) so) st))
						(list 'ru (cat "Q → " (rest-parts "M" "S" "P" "I" "u1")) 'rr) '(wa "Q → lc_waiting V K" (Lsyl (Lsyl anl (Lsyl anl (Lsyl anl anr))) ru)) '(nc "Q → pNat K" (Lsyl lc_waiting_nat wa))
						'(oe "Q → yp_field E A blf_open = lc_record_at U K" (mEqTrd (lc_kept_open nb ca) (Lsyl (Lsyl anl (Lsyl anl anl)) ru)))
						'(ly "Q → lc_lay E A C U J Z K" (!! lc_laid k n me b se oe nc))
						(list 'we (cat "Q → " (laid-text "E")) '(lc_laid_where me b se)) (list 'ng (cat "Q → pNat A ∧ pNat " change-e) '(by taut we))
						(list 'sl (cat "Q → ya_same_but E N (lc_ending A " change-e ")") '(ya_same_wider (yz_into_and (!! lc_ending_body a ng) yz_into_none) sw))
						# what stays
						(list 'od (cat "lc_lay E A C U J Z K → ((pNat " arena " ∧ pNat " entries ") ∧ pNat (lc_record_at U K)) ∧ ((¬ paLT " entries " C ∧ ¬ paLT (lc_record_at U K) U) ∧ ((¬ paLT U C ∧ ¬ paLT U " arena ") ∧ ((¬ paLT J " arena " ∧ ¬ paLT J C) ∧ ((¬ paLT " change-e " " entries " ∧ ¬ paLT " change-e " (lc_record_at U K)) ∧ (¬ paLT " change-e " " arena " ∧ ¬ paLT " change-e " C)))))") 'lc_lay_order)
						(list 'lo (cat "lc_lay E A C U J Z K → (((pNat A ∧ pNat C) ∧ (pNat U ∧ pNat J)) ∧ (pNat (natv Z) ∧ (pNat K ∧ pNat " change-e "))) ∧ (((¬ paLT C " arena " ∧ ¬ paLT U " entries ") ∧ (¬ paLT J (lc_record_at U K) ∧ ¬ paLT " change-e " J)) ∧ (yl_div blc_size_change J " change-e " ∧ (yv_piece E A " arena " ∧ yv_piece E C " change-e ")))") 'Lid)
						'(ir "pNat C → ¬ paLT C C" ordIrrefl)
						(list 'r1 (cat "Q → (pNat C ∧ pNat " entries ") ∧ ((¬ paLT C " arena " ∧ ¬ paLT C C) ∧ ¬ paLT " change-e " " entries ")") '(by taut ly lo od ir)) (list 'r2 (cat "Q → (pNat U ∧ pNat (lc_record_at U K)) ∧ ((¬ paLT U " arena " ∧ ¬ paLT U C) ∧ ¬ paLT " change-e " (lc_record_at U K))") '(by taut ly lo od))
						(list 'a1 (cat "Q → yv_alike E N C " entries) '(!! lc_ending_keeps p a ly mm sl r1)) '(a2 "Q → yv_alike E N U (lc_record_at U K)" (!! lc_ending_keeps p a ly mm sl r2))
						'(cu "Q → ((yv_alike M E (pAdd A blf_blocks) (pAdd A blf_change) ∧ yv_alike M E (pAdd A blf_out) (pAdd A blf_pos)) ∧ (yv_alike M E (pAdd A blf_out_end) (pAdd A blf_order) ∧ yv_alike M E (pAdd A blf_entry_count) (pAdd A blf_next_entry))) ∧ (lc_seen M E C Z ∧ yv_alike M E U (lc_record_at U K))" ca)
						(list 'al (cat "Q → " records-same) '(yv_alike_then (Lsyl (Lsyl anr anr) cu) a2)) '(sn "Q → lc_seen M N C Z" (!! lc_seen_then l v (Lsyl (Lsyl anl anr) cu) (!! lc_seen_of j v (by taut ly lo) a1)))
						'(pe "Q → lc_past E N A J" (!! lc_past_ending p a t x k v g e f r ly mm sl))
						(kept "open" 12632) (kept "last_block" 12592) (kept "gen" 12600) (kept "opens" 12624) (kept "entry_count" 217704) (kept "longest" 12696) (kept "held" 12704) (kept "change" 12648) (kept "next" 8) (kept "pos" 12672)
						(from-e "open") (from-e "last_block") (from-e "gen") (from-e "entry_count") (from-e "longest") (from-e "held")
						'(e3 "Q → (yp_open E A ↔ yp_open M A)" (Lsyl rl_open_is (iand (lc_kept_open nb ca) (lc_kept_opens nb ca)))) '(c1 "yp_field N A blf_change = yp_field E A blf_change → (pNat (yp_field N A blf_change) ↔ pNat (yp_field E A blf_change))" (by congr))
						'(nn "Q → (pNat J ∧ pNat (yp_field M A blf_change)) ∧ (pNat (yp_field E A blf_change) ∧ pNat (yp_field N A blf_change))" (by taut w1 we k_change c1))
						'(pa "Q → lc_past M N A J" (!! lc_past_then t x k v g j (Lsyl (Lsyl anr anl) gg) pe nn (lc_kept_gen nb ca) (by taut e3)))
						# the labels
						'(su "ll_state E A H B C (natv Z) R → (is_set R ∧ ll_ground E A H B C (natv Z)) ∧ (ll_near H (yp_field E A blf_pos) ∧ ll_inv E H (yp_field E A blf_pos) C (natv Z) R (natv Z))" Lid)
						'(g0 "Q → ya_area E A blc_size_arena ∧ ll_ground E A H B C (natv Z)" (by taut ae le0 su))
						'(ft "yi_memory E ∧ (ya_area E A blc_size_arena ∧ ll_ground E A H B C (natv Z)) → (yb_bits u40 (yp_field E A blf_pos) ∧ yb_bits u40 H) ∧ ((pNat (yp_field E A blf_pos) ∧ pNat H) ∧ ll_lay A C (natv Z) H (yp_field E A blf_pos))" ll_facts)
						'(lc "Q → ll_lay A C (natv Z) H (yp_field E A blf_pos)" (by taut me g0 ft)) '(np "Q → pNat (yp_field E A blf_pos)" (by taut we))
						(list 'sp (cat "Q → ll_spared A C (natv Z) H (yp_field E A blf_pos) " body-window) (list 'll_spared_and (spared-field 12584 8 'nb 'lc 'np) 'll_spared_none))
						'(c2 "yp_field N A blf_pos = yp_field E A blf_pos → (pNat (yp_field N A blf_pos) ↔ pNat (yp_field E A blf_pos))" (by congr)) '(c3 "yp_field N A blf_pos = yp_field E A blf_pos → (paLT (yp_field N A blf_pos) (yp_field E A blf_pos) ↔ paLT (yp_field E A blf_pos) (yp_field E A blf_pos))" (by congr)) '(c4 "yp_field N A blf_pos = yp_field E A blf_pos → (ll_near H (yp_field N A blf_pos) ↔ ll_near H (yp_field E A blf_pos))" (by congr)) '(i2 "pNat (yp_field E A blf_pos) → ¬ paLT (yp_field E A blf_pos) (yp_field E A blf_pos)" ordIrrefl)
						'(n2 "Q → pNat (yp_field N A blf_pos)" (by taut np k_pos c2)) '(up "Q → ¬ paLT (yp_field N A blf_pos) (yp_field E A blf_pos)" (by taut np k_pos c3 i2)) '(nr "Q → ll_near H (yp_field N A blf_pos)" (by taut le0 su k_pos c4))
						'(ls "Q → ll_state N A H B C (natv Z) R ∧ ll_less N (yp_field N A blf_pos) R E (yp_field E A blf_pos) R H B C (natv Z)" (ll_still mm g0 sw sp n2 up le0 nr))
						# all of it
						'(nq "Q → ((pNat A ∧ pNat U) ∧ (pNat J ∧ pNat K)) ∧ pNat (yp_field M A blf_last_block)" (by taut w1 nc))
						'(rn "Q → lc_rest O W Y F Z A C U J N V K R D L X mz"
							(!! lc_rest_close l v x y p k i g r d q t j s f w nq al sn pa (by taut w1) mk bl pl iy s1 s2 j_open e2 j_entry_count j_longest (iand j_last_block j_gen) rr))
						'(on "Q → lc_open W N A H B C U Z R V D empty_class" (!! lc_open_same e l op (lc_less_of (iand (iand (by taut w1) np) n2) up (Lsyl anr ls)) (iand wa (!! lc_quads_same i (by taut w1 nc) a2))))
						'(s0 "Q → ((pNat L ∧ yp_field N A blf_next = pAdd In L) ∧ (pNat X ∧ yp_field N A blf_pos = pAdd H X)) ∧ (ll_state N A H B C (natv Z) R ∧ lc_rest O W Y F Z A C U J N V K R D L X mz)"
							(iand (iand (iand (Lsyl (Lsyl anr anl) pl) (mEqTrd k_next nx)) (iand (Lsyl (Lsyl anr anl) iy) (mEqTrd k_pos px))) (iand (Lsyl anl ls) rn)))
						'(s3 "Q → lc_state O W Y F Z In A H B C U J N V K R D L X mz" s0)
						'(iand s3 (iand (mEqTrd j_held hm) on))))))
		))
