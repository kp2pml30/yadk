# A name whose place waits for a label waits for that of a block
#
#   lc_kind_low                the 8 bits of a word's kind are those of the 16 that `about` takes
#   lc_lab_low                 the number of that label is below the number of blocks, by layer 1's bound on the places
(define-library (backend baseline proof loop-marks)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (model amd64 mem sem) bkM-nat bkM-add bkM-lt bkM-ne)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof regs-calls) not-below)
		(only (backend baseline proof loop-gone) run-text)
		(prefix (only (backend baseline proof loop-gone) F) backend/baseline/proof/loop-gone:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-marks"))
		(import-unit F backend/baseline/proof/loop-gone:F)
		(define cat string-append)
		(define place "(yp_place_of A (natv Y))")
		(define word (cat "(yw_get M " place ")"))
		(define value "(rl_value M A (natv Y))")
		(define about "(rl_about M A (natv Y))")
		(define p "(bl_place E Y)")
		(define low (cat "(yw_trunc u40 u8 " word ")"))
		(define about-low (cat "(yw_trunc u40 u8 " about ")"))
		(define cut (cat "(yw_trunc u40 u10 " word ")"))
		(define now (cat "yw_lshr u40 u10 " word " = yp_field M A blf_gen"))
		(define name "sx_isNat Y ∧ paLT (natv Y) #4096")
		(define count "(pAdd A #82504)")
		(define (not-lab other n) # a place of another kind
			(list (string->symbol (cat "h" n)) (cat "sx_head " p " = sym_pLab → (sx_head " p " = sym_" other " ↔ sym_pLab = sym_" other ")") 'Teqeq1))
		(define (apart other n) (list (string->symbol (cat "d" n)) (cat "¬ sym_pLab = sym_" other) (sx-sym-ne 'pLab (string->symbol other))))
		(define F
			(add-decls F
				(list
					(lemma 'lc_kind_low 'local '((A class)) "yb_bits #64 A → yw_trunc #64 #8 (yw_trunc #64 #16 A) = yw_trunc #64 #8 A"
						(list 'n "pNat #256" (bkM-nat 256)) (list 'z16 "yb_bits #16 mz" '(yv_zero_16)) (list 'b16 "¬ paLT #64 #16" '(yv_below_16)) '(z8 "yb_bits #8 mz" (yv_zero_8)) '(b8 "¬ paLT #64 #8" (yv_below_8)) '(p16 "pow2 #16 = pMul #256 #256" (yx_low_pow_16)) '(p8 "pow2 #8 = #256" (yv_pow_8))
						'(h "yb_bits #64 A → yx_low (yw_trunc #64 #16 A) A" (yx_low_trunc z16 b16 n p16 Lid))
						'(a "yb_bits #64 A → yb_bits #16 (yw_trunc #64 #16 A)" (yz_left (yz_trunc_any z16 b16 Lid))) '(w "yb_bits #16 (yw_trunc #64 #16 A) → yb_bits #64 (yw_trunc #64 #16 A)" rl_wide_16)
						'(yx_low_end z8 b8 p8 (Lsyl w a) Lid h))
					(lemma 'lc_lab_place 'local '((W V P class)) "rl_place W V P ∧ sx_head P = sym_pLab → yw_trunc #64 #8 W = #3 ∧ natv (sx_arg1 P) = V"
						'(h1 "sx_head P = sym_pLab → (sx_head P = sym_pCell ↔ sym_pLab = sym_pCell)" Teqeq1) '(h2 "sx_head P = sym_pLab → (sx_head P = sym_pReg ↔ sym_pLab = sym_pReg)" Teqeq1) '(h3 "sx_head P = sym_pLab → (sx_head P = sym_pConst ↔ sym_pLab = sym_pConst)" Teqeq1)
						(list 'd1 "¬ sym_pLab = sym_pCell" (sx-sym-ne 'pLab 'pCell)) (list 'd2 "¬ sym_pLab = sym_pReg" (sx-sym-ne 'pLab 'pReg)) (list 'd3 "¬ sym_pLab = sym_pConst" (sx-sym-ne 'pLab 'pConst))
						'(u "rl_place W V P → ((yw_trunc #64 #8 W = mz ∧ sx_head P = sym_pCell) ∨ (yw_trunc #64 #8 W = u1 ∧ ((sx_head P = sym_pReg ∧ natv (sx_arg1 P) = V) ∧ paLT V #16))) ∨ ((yw_trunc #64 #8 W = u2 ∧ (sx_head P = sym_pConst ∧ natv (sx_arg1 P) = V)) ∨ (yw_trunc #64 #8 W = #3 ∧ (sx_head P = sym_pLab ∧ natv (sx_arg1 P) = V)))" Lid)
						'(by taut u h1 h2 h3 d1 d2 d3))
					(lemma 'lc_trunc_none 'local '() "yw_trunc #64 #8 mz = mz"
						(list 'n0 "pNat mz" (bkM-nat 0)) '(b "yb_bits #64 mz" rl_bits_0) (list 'l "paLT mz #256" (bkM-lt 0 256)) '(e "pAdd (pMul mz #256) mz = mz" (by lia))
						'(k "(yb_bits #64 mz ∧ (pNat mz ∧ pNat mz)) ∧ (paLT mz #256 ∧ pAdd (pMul mz #256) mz = mz) → yw_lshr #64 #8 mz = mz ∧ yw_trunc #64 #8 mz = mz" rl_cut_8) '(by taut n0 b l e k))
					# what the word of the place has if `about` says that it waits
					(lemma 'lc_about_lab 'local '((M A Y class)) (cat "yb_bits #64 " word " ∧ " about-low " = #3 → " low " = #3")
						(list 't1 (cat now " → " about " = " cut) 'ws_ifT) (list 't2 (cat "¬ " now " → " about " = mz") 'ws_ifF)
						(list 'c1 (cat about " = " cut " → (" about-low " = #3 ↔ yw_trunc #64 #8 " cut " = #3)") '(by congr)) (list 'c2 (cat about " = mz → (" about-low " = #3 ↔ yw_trunc #64 #8 mz = #3)") '(by congr))
						(list 'l (cat "yb_bits #64 " word " → yw_trunc #64 #8 " cut " = " low) 'lc_kind_low) (list 'c3 (cat "yw_trunc #64 #8 " cut " = " low " → (yw_trunc #64 #8 " cut " = #3 ↔ " low " = #3)") 'Teqeq1)
						'(z "yw_trunc #64 #8 mz = mz" lc_trunc_none) '(c4 "yw_trunc #64 #8 mz = mz → (yw_trunc #64 #8 mz = #3 ↔ mz = #3)" Teqeq1) (list 'n "¬ mz = #3" (bkM-ne 0 3))
						'(by taut t1 t2 c1 c2 l c3 z c4 n))
					(lemma 'lc_kind_lab 'local '((K V C class)) "pNat V ∧ (yv_kind K V C ∧ yw_trunc #64 #8 K = #3) → paLT V C"
						'(u "yv_kind K V C → (¬ yw_ltu #64 #2 (yw_trunc #64 #8 K) = mz → (pNat (pAdd V u1) ∧ pNat C) ∧ ¬ paLT C (pAdd V u1))" anr)
						'(y "yb_bits u1 (yw_ltu #64 #2 (yw_trunc #64 #8 K)) ∧ yv_ltu #64 #2 (yw_trunc #64 #8 K) (yw_ltu #64 #2 (yw_trunc #64 #8 K))" yw_ltu_is)
						'(v "yv_ltu #64 #2 (yw_trunc #64 #8 K) (yw_ltu #64 #2 (yw_trunc #64 #8 K)) → (paLT #2 (yw_trunc #64 #8 K) ∧ yw_ltu #64 #2 (yw_trunc #64 #8 K) = u1) ∨ (¬ paLT #2 (yw_trunc #64 #8 K) ∧ yw_ltu #64 #2 (yw_trunc #64 #8 K) = mz)" Lid)
						'(c "yw_trunc #64 #8 K = #3 → (paLT #2 (yw_trunc #64 #8 K) ↔ paLT #2 #3)" (by congr)) (list 'l "paLT #2 #3" (bkM-lt 2 3)) '(e "yw_ltu #64 #2 (yw_trunc #64 #8 K) = u1 → (yw_ltu #64 #2 (yw_trunc #64 #8 K) = mz ↔ u1 = mz)" Teqeq1) (list 'n "¬ u1 = mz" (bkM-ne 1 0))
						'(g"(pNat V ∧ pNat C) ∧ ¬ paLT C (pAdd V u1) → paLT V C" (by lia :cert ((0 1)))) '(by taut u y v c l e n g))
					(lemma 'lc_place_end 'local '((A N class)) "(pNat A ∧ pNat N) ∧ paLT N #4096 → (pNat (pAdd (pAdd A #82504) (pMul N #16)) ∧ ¬ paLT (pAdd (pAdd A #82504) (pMul N #16)) (pAdd A #82504)) ∧ ¬ paLT (pAdd A #148040) (pAdd (pAdd (pAdd A #82504) (pMul N #16)) #16)"
						(list 'k "pNat #82504" (bkM-nat 82504)) (list 'k1 "pNat #16" (bkM-nat 16)) '(a "pNat A → pNat #82504 → pNat (pAdd A #82504)" pAddNat) '(b "pNat N → pNat #16 → pNat (pMul N #16)" pMulNat) '(c "pNat (pAdd A #82504) → pNat (pMul N #16) → pNat (pAdd (pAdd A #82504) (pMul N #16))" pAddNat)
						'(n "(pNat A ∧ pNat N) ∧ paLT N #4096 → pNat (pAdd (pAdd A #82504) (pMul N #16))" (by taut k k1 a b c)) '(iand (iand n (by lia)) (by lia :cert ((0 16)))))
					(lemma 'lc_lab_low 'local
						(list '(Q wff) '(M A In Stop C Z U J H End Source R Y class) '(m "Q → yi_memory M") '(b "Q → yb_bits #64 A") (list 's (cat "Q → yv_state M A" run-text)) '(rg "Q → rl_regs M A R") (list 'yn (cat "Q → " name)) '(lb "Q → sx_head (bl_place (sx_arg1 R) Y) = sym_pLab"))
						"Q → paLT (natv (sx_arg1 (bl_place (sx_arg1 R) Y))) (natv Z)"
						'(nb "Q → pNat A" (yz_nat b)) '(ar "Q → ya_area M A blc_size_arena" (lw_arena s b))
						(list 'px (cat "Q → yp_place A " place) '(Lsyl rl_at_place (iand nb yn))) (list 'pz (cat "Q → (yb_bits #64 A ∧ yb_bits #64 " place ") ∧ (ya_area M " place " #8 ∧ ya_area M (pAdd " place " #8) #8)") '(Lsyl yp_place_area (iand ar px)))
						(list 'wb (cat "Q → yb_bits #64 " word) '(yz_word_bits (yz_get m (yz_left (yz_right pz)))))
						'(pl "Q → rl_places M A (sx_arg1 R)" (by taut rg (rl_regs M A R))) (list 'rp (cat "Q → rl_place " about " " value " (bl_place (sx_arg1 R) Y)") '(rl_place_named_ok pl yn))
						(list 'tr (cat "Q → " about-low " = #3 ∧ natv (sx_arg1 (bl_place (sx_arg1 R) Y)) = " value) '(Lsyl lc_lab_place (iand rp lb))) (list 'kw (cat "Q → " low " = #3") '(Lsyl lc_about_lab (iand wb (Lsyl anl tr))))
						'(ny "Q → pNat (natv Y)" (Lsyl natvNat (Lsyl anl yn))) (list 'pe (cat "Q → (pNat " place " ∧ ¬ paLT " place " " count ") ∧ ¬ paLT (pAdd A #148040) (pAdd " place " #16)") '(Lsyl lc_place_end (iand (iand nb ny) (Lsyl anr yn))))
						(list 'i (cat "Q → yv_inside " place " #16 " count " (pAdd A #148040)") '(iand (Lsyl (Lsyl anl anl) pe) (iand (Lsyl (Lsyl anr anl) pe) (Lsyl anr pe)))) (list 'd (cat "Q → yl_div #16 " count " " place) '(yv_div_by ny (La1i mEqId)))
						(list 'kd (cat "Q → yv_kind " word " " value " (natv Z)") '(yv_places_at (Lsyl yj_places_of s) i d)) (list 'vl (cat "Q → paLT " value " (natv Z)") '(Lsyl lc_kind_lab (iand (yz_nat (yz_word_bits (yz_get m (yz_right (yz_right pz))))) (iand kd kw))))
						(list 'c (cat "natv (sx_arg1 (bl_place (sx_arg1 R) Y)) = " value " → (paLT (natv (sx_arg1 (bl_place (sx_arg1 R) Y))) (natv Z) ↔ paLT " value " (natv Z))") '(by congr)) '(by taut tr vl c))
				)))
		))
