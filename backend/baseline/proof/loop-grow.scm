# From the writes and the octets of a call to its piece
#
#   lc_grown                   output at `pos` and writes W that no part of the state is in: `lc_gone`
#   lc_piece_wrote             such a step that wrote the octets of the instructions G, without a label
#   lc_front_octets            what is in front of the last 4 octets is there
(define-library (backend baseline proof loop-grow)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof regs-calls) field-area)
		(only (backend baseline proof labels-still) spared-field)
		(only (backend baseline proof loop-loose) le)
		(only (backend baseline proof loop-writes) idle-theorems)
		(only (backend baseline proof loop-gone) laid-text state-hyps run-text)
		(prefix (only (backend baseline proof loop-piece) F) backend/baseline/proof/loop-piece:))
	(export F step-hyps step-facts label-facts next-kept)
	(begin
		(define F (unit "backend/baseline/proof/loop-grow"))
		(import-unit F backend/baseline/proof/loop-piece:F)
		(define cat string-append)
		(define (f m x) (cat "(yp_field " m " A blf_" x ")"))
		(define (pos m) (f m "pos"))
		(define pM (pos "M"))
		(define pN (pos "N"))
		(define G (f "M" "change"))
		(define (gone n r) (cat "lc_gone M " n " A C U J Z K H B S " r))
		(define (next n) (cat "yp_field " n " A blf_next = yp_field M A blf_next"))
		(define (len o) (cat "(natv (list_len " o "))"))
		(define (octets g l) (cat "(ab_puts " g " " l " sx_Nil)"))
		(define label-facts # the numbers of a state, from ar m st
			(list
				'(su "ll_state M A H B C (natv Z) S → (is_set S ∧ ll_ground M A H B C (natv Z)) ∧ (ll_near H (yp_field M A blf_pos) ∧ ll_inv M H (yp_field M A blf_pos) C (natv Z) S (natv Z))" Lid) '(g0 "Q → ya_area M A blc_size_arena ∧ ll_ground M A H B C (natv Z)" (by taut ar st su))
				'(ft "yi_memory M ∧ (ya_area M A blc_size_arena ∧ ll_ground M A H B C (natv Z)) → (yb_bits u40 (yp_field M A blf_pos) ∧ yb_bits u40 H) ∧ ((pNat (yp_field M A blf_pos) ∧ pNat H) ∧ ll_lay A C (natv Z) H (yp_field M A blf_pos))" ll_facts)
				'(ly "Q → ll_lay A C (natv Z) H (yp_field M A blf_pos)" (by taut m g0 ft)) '(np "Q → pNat (yp_field M A blf_pos) ∧ pNat H" (by taut m g0 ft))))
		(define (writes w) (cat "(union_class (ym_window (pAdd A #12672) #8) (union_class (ym_window " pM " L) " w "))"))
		(define ends "(pAdd C (pMul (natv Z) #8))")
		(define (places p) (cat "(¬ paLT " p " " G " ∧ ¬ paLT " p " H) ∧ ¬ paLT " p " (pAdd (pAdd A #8) #8)"))
		(define (idle-at x k) (cat "¬ paLT (pAdd A #12488) (pAdd " x " " k ") ∨ ((¬ paLT " x " (pAdd A #12672) ∧ ¬ paLT (pAdd A #12680) (pAdd " x " " k ")) ∨ ((¬ paLT " x " (pAdd A #12736) ∧ ¬ paLT (pAdd A #82504) (pAdd " x " " k ")) ∨ ¬ paLT " x " " G "))"))
		# the output and `pos`, for a step from M to N that wrote W too
		(define (step-hyps n w)
			(append (state-hyps "M")
				(list '(o "Q → yp_field M A blf_open = lc_record_at U K") '(k0 "Q → pNat K") '(st "Q → ll_state M A H B C (natv Z) S") '(nl "pNat L") (list 'sm (cat "Q → yi_memory " n " ∧ ya_same_but M " n " (rl_adds_writes A " pM " L " w ")"))
					(list 'wi (cat "Q → W ⊆ lc_idle A " G)) (list 'ws (cat "Q → ll_spared A C (natv Z) H " pM " W")) '(wn "Q → ya_out W (pAdd A #8) #8"))))
		(define (step-facts n w)
			(append
				(list '(lay "Q → lc_lay M A C U J Z K" (!! lc_laid k n m b s o k0)) (list 'w (cat "Q → " (laid-text "M")) '(lc_laid_where m b s)) '(ar "Q → ya_area M A blc_size_arena" (lw_arena s b)) '(nb "Q → pNat A" (yz_nat b)) (list 'mm (cat "Q → yi_memory M ∧ yi_memory " n) '(iand m (Lsyl anl sm))))
				(append label-facts
					(list
						(list 'n8 "pNat #8" (bkM-nat 8)) '(a4 "pNat (natv Z) → pNat #8 → pNat (pMul (natv Z) #8)" pMulNat) (list 'a5 (cat "pNat C → pNat (pMul (natv Z) #8) → pNat " ends) 'pAddNat) (list 'a6 (cat "pNat C ∧ pNat (pMul (natv Z) #8) → ¬ paLT " ends " C") 'lc_add_up)
						(list 'l1 (le "C" ends "U") 'lc_le) (list 'l2 (le "C" "U" "J") 'lc_le) (list 'l3 (le "C" "J" G) 'lc_le)
						(list 'gc (cat "Q → ¬ paLT " G " C") '(by taut w n8 a4 a5 a6 l1 l2 l3))
						(list 'pl (cat "(((pNat A ∧ pNat " G ") ∧ (pNat " pM " ∧ pNat C)) ∧ pNat H) ∧ (((¬ paLT C (pAdd A blc_size_arena) ∧ ¬ paLT " G " C) ∧ ¬ paLT H " G ") ∧ ¬ paLT " pM " (pAdd H #64)) → " (places pM)) 'lc_grown_places)
						(list 'pg (cat "Q → " (places pM)) '(by taut w gc pl)) (list 'ng (cat "Q → (pNat A ∧ pNat " G ") ∧ pNat " pM) '(by taut w))
						# they are idle, and spare the labels
						(list 'n1 "pNat #12672" (bkM-nat 12672)) '(n2 "pNat A → pNat (pAdd A #12672)" (lc_add_nat n1)) (list 'n3 (cat "Q → (pNat A ∧ pNat " G ") ∧ (pNat (pAdd A #12672) ∧ pNat #8)") '(by taut ng n2 n8))
						'(x1 "pNat A → ¬ paLT (pAdd A #12672) (pAdd A #12672) ∧ ¬ paLT (pAdd A #12680) (pAdd (pAdd A #12672) #8)" (iand (by lia) (by lia)))
						(list 'h1 (cat "Q → " (idle-at "(pAdd A #12672)" "#8")) '(by taut nb x1)) (list 'i1 (cat "Q → ym_window (pAdd A #12672) #8 ⊆ lc_idle A " G) '(!! lc_idle_in a n3 h1))
						(list 'n4 (cat "Q → (pNat A ∧ pNat " G ") ∧ (pNat " pM " ∧ pNat L)") '(by taut ng nl)) (list 'h2 (cat "Q → " (idle-at pM "L")) '(by taut pg)) (list 'i2 (cat "Q → ym_window " pM " L ⊆ lc_idle A " G) '(!! lc_idle_in a n4 h2))
						(list 's1 (cat "Q → ll_spared A C (natv Z) H " pM " (ym_window (pAdd A #12672) #8)") (spared-field 12672 8 'nb 'ly '(Lsyl anl np)))
						(list 'ir (cat "pNat " pM " → ¬ paLT " pM " " pM) 'ordIrrefl) (list 's2 (cat "Q → ll_spared A C (natv Z) H " pM " (ym_window " pM " L)") '(ll_spared_above nl ly (Lsyl anl np) (Lsyl anl np) (Lsyl (Lsyl anr anl) pg) (by taut np ir)))
						(list 'sw (cat "Q → ya_same_but M " n " " (writes w)) '(Lsyl anr sm))
						# `next` is in none of them
						'(x2 "pNat A → ¬ paLT (pAdd A #12672) (pAdd (pAdd A #8) #8)" (by lia)) '(n5 "pNat A → pNat (pAdd A #8)" (lc_add_nat n8)) '(a1 "Q → ya_apart (pAdd A #12672) #8 (pAdd A #8) #8" (Lsyl lc_apart_low (by taut nb n2 n5 n8 x2)))
						(list 'a2 (cat "Q → ya_apart " pM " L (pAdd A #8) #8") '(Lsyl lc_apart_low (by taut ng nl n5 n8 pg)))))))
		(define (next-kept n out) (list 'xx (cat "Q → " (next n)) (list 'rl_get_same 'mm (field-area 8 'ar 'nb) 'sw (list 'ya_out_and 'a1 (list 'ya_out_and 'a2 out)))))
		(define F
			(add-decls F
				(append (foldr append '() (map idle-theorems '(("frames_100" 15688 256) ("frames_80" 15688 128) ("evict_frame" 16264 16))))
				(list
					(lemma 'lc_grown_places 'local '((A G P C H class)) "(((pNat A ∧ pNat G) ∧ (pNat P ∧ pNat C)) ∧ pNat H) ∧ (((¬ paLT C (pAdd A blc_size_arena) ∧ ¬ paLT G C) ∧ ¬ paLT H G) ∧ ¬ paLT P (pAdd H #64)) → (¬ paLT P G ∧ ¬ paLT P H) ∧ ¬ paLT P (pAdd (pAdd A #8) #8)"
						'(iand (iand (by lia :cert ((2 1) (3 1))) (by lia :cert ((3 1)))) (by lia :cert ((0 1) (1 1) (2 1) (3 1)))))
					(apply lemma
						(append
							(list 'lc_grown 'local
								(append '((Q wff) (M N A In Stop C Z U J H End Source B K S W L class) (bound p a t x k v g e f r j n i set)) (append (step-hyps "N" "W")
									(list (list 'nn (cat "Q → pNat " pN)) (list 'up (cat "Q → ¬ paLT " pN " " pM)) (list 'nr (cat "Q → ll_near H " pN)))))
								(cat "Q → " (gone "N" "S") " ∧ " (next "N")))
							(append (step-facts "N" "W")
								(list
									(list 'gg (cat "Q → " (gone "N" "S")) '(!! lc_gone_grown p a t x k v g e f r j lay mm sw (yz_into_and i1 (yz_into_and i2 wi)) ar (ll_spared_and s1 (ll_spared_and s2 ws)) nn up nr st))
									(next-kept "N" 'wn) '(iand gg xx)))))
					(let ((at "(pAdd H I)") (lo (len "O")) (e (cat "(pAdd I " (len "O") ")")))
						(lemma 'lc_piece_wrote 'local
							(list '(Q wff) '(M N A C U J Z K H B S I O G class) '(bound p l k e u q x t i b a set) '(m "Q → yi_memory M") '(ar "Q → ya_area M A blc_size_arena") '(st "Q → ll_state M A H B C (natv Z) S") (list 'go (cat "Q → " (gone "N" "S"))) (list 'nx (cat "Q → " (next "N")))
								(list 'pm (cat "Q → " pM " = pAdd H I")) '(lim "Q → pNat I ∧ ¬ paLT I blf_elf_code_align") (list 'oc (cat "Q → rl_octets empty_class N " pM " O")) (list 'pn (cat "Q → " pN " = pAdd " pM " " lo)) (list 'sh (cat "Q → ¬ paLT #16 " lo))
								(list 'g (cat "Q ∧ (sx_isLabels l ∧ abs_lb l) → " (octets "G" "l") " = O")))
							(cat "Q → lc_piece M N A C U J Z K H B S S G I " e " #16")
							(car label-facts) (cadr label-facts) (list-ref label-facts 2) (list-ref label-facts 3) (list-ref label-facts 4)
							(list 'ol (cat "rl_octets empty_class N " pM " O → pNat " pM " ∧ sx_isList abs_byte O") 'rl_octets_list) (list 'so (cat "sx_isList abs_byte O → sx_isList sxt_Nat O ∧ bytes_seq (sxd_bytes O) " lo) 'abs_octSeq) (list 'sn (cat "bytes_seq (sxd_bytes O) " lo " → pNat " lo) 'bytes_nat)
							(list 'n0 (cat "Q → (pNat H ∧ pNat I) ∧ pNat " lo) '(by taut np lim oc ol so sn))
							(list 'c1 (cat pM " = " at " → pAdd " pM " " lo " = pAdd " at " " lo) 'Taddeq1) (list 'a1 (cat "(pNat H ∧ pNat I) ∧ pNat " lo " → pAdd " at " " lo " = pAdd H " e) '(by lia))
							(list 'p1 (cat "Q → " pN " = pAdd " at " " lo) '(mEqTrd pn (Lsyl c1 pm))) (list 'p2 (cat "Q → " pN " = pAdd H " e) '(mEqTrd p1 (Lsyl a1 n0)))
							(list 'c2 (cat pM " = " at " → (rl_octets empty_class N " pM " O ↔ rl_octets empty_class N " at " O)") '(by congr)) (list 'o1 (cat "Q → rl_octets empty_class N " at " O") '(by taut oc pm c2))
							(list 'n1 (cat "pNat H → pNat I → pNat " at) 'pAddNat) (list 'n2 (cat "pNat " at " → pNat " lo " → pNat (pAdd " at " " lo ")") 'pAddNat) (list 'ir (cat "pNat (pAdd " at " " lo ") → ¬ paLT (pAdd " at " " lo ") (pAdd " at " " lo ")") 'ordIrrefl)
							(list 'c3 (cat pN " = pAdd " at " " lo " → (pNat " pN " ∧ ¬ paLT " pN " (pAdd " at " " lo ") ↔ pNat (pAdd " at " " lo ") ∧ ¬ paLT (pAdd " at " " lo ") (pAdd " at " " lo "))") '(by congr))
							(list 'rg (cat "Q → pNat " pN " ∧ ¬ paLT " pN " (pAdd " at " " lo ")") '(by taut n0 n1 n2 ir p1 c3))
							# no site is in the new octets
							(list 'sp (cat "Q → ll_spots M H " pM " (natv Z) S") (list 'by 'taut 'st 'su (list 'll_inv 'M 'H '(yp_field M A blf_pos) 'C '(natv Z) 'S '(natv Z)))) (list 'hl (cat "ll_spots M H " pM " (natv Z) S ∧ (pNat " pM " ∧ pNat a) → a ∈ ll_holes S → paLT a " pM) 'll_hole_low)
							(list 'c4 (cat pM " = " at " → (paLT a " pM " ↔ paLT a " at ")") '(by congr)) (list 'nh (cat "Q ∧ (pNat a ∧ (¬ paLT a " at " ∧ paLT a (pAdd " at " " lo "))) → ¬ a ∈ ll_holes S") '(by taut sp np hl pm c4))
							(list 'pu (cat "Q → lc_puts N S A H B C Z I G " e) '(!! lc_puts_plain e l u q x t i b a (Lsyl anl n0) (Lsyl anr lim) (La1i mEqId) g rg nh o1))
							(list 'b1 (cat "pNat I → pNat " lo " → pNat " e) 'pAddNat) (list 'b2 (cat "pNat I ∧ pNat " lo " → ¬ paLT " e " I") 'lc_add_up) (list 'b3 (cat "(pNat I ∧ pNat " lo ") ∧ ¬ paLT #16 " lo " → ¬ paLT (pAdd I #16) " e) '(by lia :cert ((0 1))))
							(list 'od (cat "Q → (pNat I ∧ pNat " e ") ∧ (¬ paLT " e " I ∧ ¬ paLT (pAdd I #16) " e ")") '(by taut n0 b1 b2 b3 sh))
							'(!! lc_piece_same p l k go (iand nx (iand pm p2)) od pu)))

					# --Octets in front of the last 4
					(lemma 'lc_before_last 'local '((P J L K class)) "(((pNat P ∧ pNat J) ∧ pNat L) ∧ paLT J L) ∧ K = pAdd P (pAdd L u4) → paLT (pAdd (pAdd P J) u4) K" '(by lia :cert ((0 -1) (1 1))))
					(let ((pn (pos "n")) (lo (len "O")) (ld (len "D")) (app "(list_append D W)") (at "(pAdd P i)"))
						(lemma 'lc_front_octets 'local
							(list '(Q wff) '(A P O D W class) '(n set) '(bound i b j a set) '(h "Q → rl_octets (rl_holes (ll_last A) n) n P O") (list 'e (cat "Q → O = " app)) (list 'd (cat "Q → sx_isList abs_byte D ∧ sx_isList abs_byte W")) (list 'le (cat "Q → " lo " = pAdd " ld " u4")) (list 'pq (cat "Q → " pn " = pAdd P " lo)))
							"Q → rl_octets empty_class n P D"
							'(l "rl_octets (rl_holes (ll_last A) n) n P O → pNat P ∧ sx_isList abs_byte O" rl_octets_list) (list 'r (cat "rl_octets (rl_holes (ll_last A) n) n P O → pr i b ∈ sxd_bytes O → " at " ∈ rl_holes (ll_last A) n ∨ pr " at " b ∈ n") 'rl_octets_at)
							(list 'ba (cat "sx_isList abs_byte D → sx_isList abs_byte W → sxd_bytes " app " = bytes_cat (sxd_bytes D) " ld " (sxd_bytes W)") 'abs_bytesApp)
							(list 'c1 (cat "sxd_bytes " app " = bytes_cat (sxd_bytes D) " ld " (sxd_bytes W) → (pr i b ∈ sxd_bytes " app " ↔ pr i b ∈ bytes_cat (sxd_bytes D) " ld " (sxd_bytes W))") '(by congr)) (list 'c2 (cat "O = " app " → (pr i b ∈ sxd_bytes O ↔ pr i b ∈ sxd_bytes " app ")") '(by congr))
							(list 'mb (cat "pr i b ∈ bytes_cat (sxd_bytes D) " ld " (sxd_bytes W) ↔ bytes_at (sxd_bytes D) i b ∨ ∃ j (bytes_at (sxd_bytes W) j b ∧ pAdd " ld " j = i)") '(by member)) '(xa "bytes_at (sxd_bytes D) i b ↔ pr i b ∈ sxd_bytes D" xEdge)
							(list 'wi (cat "sx_isList abs_byte D → pr i b ∈ sxd_bytes D → word_below " ld " i") '(!! rl_byte_in i b)) (list 'wn (cat "word_below " ld " i → pNat i ∧ paLT i " ld) 'lc_below_nat)
							(list 'so (cat "sx_isList abs_byte D → sx_isList sxt_Nat D ∧ bytes_seq (sxd_bytes D) " ld) 'abs_octSeq) (list 'sn (cat "bytes_seq (sxd_bytes D) " ld " → pNat " ld) 'bytes_nat)
							(list 'k1 (cat "Q ∧ pr i b ∈ sxd_bytes D → (" at " ∈ rl_holes (ll_last A) n ∨ pr " at " b ∈ n) ∧ (((pNat P ∧ pNat i) ∧ pNat " ld ") ∧ paLT i " ld ")") '(by taut h e d l r ba c1 c2 mb xa wi wn so sn))
							(list 'pe (cat "Q → " pn " = pAdd P (pAdd " ld " u4)") '(mEqTrd pq (Lsyl Taddeq2 le))) (list 'lw (cat "(((pNat P ∧ pNat i) ∧ pNat " ld ") ∧ paLT i " ld ") ∧ " pn " = pAdd P (pAdd " ld " u4) → paLT (pAdd " at " u4) " pn) 'lc_before_last)
							(list 'ma (cat "a ∈ rl_holes (ll_last A) n ↔ pNat a ∧ (paLT a " pn " ∧ ¬ paLT (pAdd a u4) " pn ")") 'll_last_at) (list 'c3 (cat "a = " at " → (a ∈ rl_holes (ll_last A) n ↔ " at " ∈ rl_holes (ll_last A) n) ∧ (paLT (pAdd a u4) " pn " ↔ paLT (pAdd " at " u4) " pn ")") '(iand (by congr) (by congr)))
							(list 'k2 (cat "(Q ∧ pr i b ∈ sxd_bytes D) ∧ a = " at " → pr " at " b ∈ n") '(by taut k1 pe lw ma c3))
							(list 'an (cat "pNat P → pNat i → pNat " at) 'pAddNat) (list 'as (cat "pNat " at " → is_set " at) 'yn_number) (list 'k3 (cat "Q ∧ pr i b ∈ sxd_bytes D → is_set " at) '(by taut k1 an as)) (list 'k4 (cat "Q ∧ pr i b ∈ sxd_bytes D → pr " at " b ∈ n") '(!! lc_use a k3 k2))
							(list 'g (cat "Q → pr i b ∈ sxd_bytes D → " at " ∈ empty_class ∨ pr " at " b ∈ n") '(by taut k4)) '(nl "Q → pNat P ∧ sx_isList abs_byte D" (by taut h l d)) '(!! rl_octets_of i b nl g)))
					))))
		))
