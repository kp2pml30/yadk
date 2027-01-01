# A branch that isn't fused from `go`, over `first-arm`, to `next` with its 1st arm open
#
#   lc_next_at                 `lc_next` from `lc_inside` for any classes that are sets
#   lc_next_arm                `lc_next` with a 1st arm open, for any way to its state and its code
#   lc_branch_done             `lc_next` behind it: M is the memory at the row, E that at `first-arm` and N that at `next`
#   lc_branch_row, lc_branch_at  from the row, and from `go`, with the record read
#   lc_branch                  the theorem
(define-library (backend baseline proof loop-branch)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof regs-calls) not-below word-bits)
		(only (backend baseline proof loop-gone) laid-text state-hyps)
		(only (backend baseline proof loop-sum) goal at)
		(only (backend baseline proof loop-go) go-facts rename)
		(only (backend baseline proof loop-parted) branch-at)
		(only (backend baseline proof loop-branch-walk) test-code to-arm)
		(only (backend baseline proof loop-add) Q1 at-go at-hyps bl go-hyps inn item-classes known-of next parts-of-state program public-hyps read-hyps record-step record-steps row-facts run-classes start-steps state to-row zs)
		(prefix (only (backend baseline proof loop-add) F) backend/baseline/proof/loop-add:)
		(prefix (only (backend baseline proof loop-parted) F) backend/baseline/proof/loop-parted:)
		(prefix (only (backend baseline proof loop-branched) F) backend/baseline/proof/loop-branched:)
		(prefix (only (backend baseline proof loop-branch-walk) F) backend/baseline/proof/loop-branch-walk:)
		(prefix (only (backend baseline proof loop-arm-walk) F) backend/baseline/proof/loop-arm-walk:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-branch"))
		(import-unit F backend/baseline/proof/loop-add:F)
		(import-unit F backend/baseline/proof/loop-parted:F)
		(import-unit F backend/baseline/proof/loop-branched:F)
		(import-unit F backend/baseline/proof/loop-branch-walk:F)
		(import-unit F backend/baseline/proof/loop-arm-walk:F)
		(define cat string-append)
		(define (f m x) (cat "(yp_field " m " A blf_" x ")"))
		(define (of s p) (list 'Lsyl s p))
		(define (path . ps) (let loop ((ps ps)) (if (null? (cdr ps)) (car ps) (of (car ps) (loop (cdr ps))))))
		(define (lift s) (list 'yz_lift s))
		(define used '(v c e d p i k g r x y k1 k2 u q1 d1 q2 d2 f))
		(define here (rename '(("M" "Source")) (branch-at "v c")))
		(define G (test-code "r" "y"))
		(define here-hyps (append go-hyps (list (list 'ab (cat "Q → " here)) '(pu "Q → f = u"))))
		(define open-rl '(Lsyl (Lsyl anl (Lsyl anl anr)) ot)) (define open-rr '(Lsyl (Lsyl anr (Lsyl anl anr)) ot))
		(define nat-y (path 'anl 'anl 'anl 'anl 'ab))
		(define word-y (path 'anl 'anl 'anr 'anl 'anl 'ab)) (define no-list (path 'anr 'anl 'anr 'anl 'anl 'ab))
		(define arms (path 'anr 'anl 'ab))
		(define ends-at (path 'anl 'anr 'ab))
		(define count "(pAdd (natv Z) c)")

		# --Behind the blocks
		(define (piece n) (cat "lc_piece M " n " A C U J Z c H B e o " G " i j #32"))
		(define (opened m n) (cat "lc_opened " m " " n " A H B C Z o " (f m "open") " " count " j"))
		(define more "(adjoin_class v (pair c (lc_arm k2 g r x q2 d2)))")
		(define sites (cat "(lc_arm_sites o H j " count ")"))
		(define after "(pAdd j (Tb0 (Tb1 u1)))")
		(define (open-at s k r x) (cat "lc_open W N A H B C U Z " s " " more " d (single_class (rbe_node " k " " r " " x " " after "))"))
		(define (inside k g l r x) (cat "((lc_body O W Y F " more " (ms c) " k " " g " u d ∧ lc_held N A " k " " g " " l " " x ") ∧ ((rl_regs N A " r " ∧ rbe_Regs " r ") ∧ " (open-at sites l r x) "))"))
		# with the set z9 for the sites
		(define S9 (cat "(Q ∧ z9 = " sites ")"))
		(define (sym . s) (string->symbol (apply cat s)))
		(define (by-sites name kind text) (list name (cat "z9 = " sites " → (" (text "z9") " ↔ " (text sites) ")") (sym "lc_sites_cg_" kind)))
		(define (less-at s) (cat "lc_less N " s " M e A H B C Z"))
		(define (code-at s) (cat "lc_code N " s " A H B C Z i (bl_test r (sx_bWord y)) j"))
		(define (file-at s) (cat "lc_file N A H B C Z " s " z1 z2"))
		(define done-hyps
			(append (state-hyps "M") (cons bl (append here-hyps
				(list '(mk "Q → yj_branches M U (lc_record_at U c) J (yp_field M A blf_change) H End")
					'(me "Q → yi_memory E") (list 'se (cat "Q → " (state "E"))) '(re "Q → rl_regs E A r") (list 'pi (cat "Q → " (piece "E"))) '(yr "Q → rbe_name y")
					'(mn "Q → yi_memory N") (list 'sn (cat "Q → " (state "N"))) (list 'od (cat "Q → " (opened "E" "N"))))))))
		(define (pc . ps) (of (apply path ps) 'un))
		# parts of what is known at `first-arm`, there and at `next`
		(define (in8 . ps) (of (apply path ps) '(Lsyl anr anl)))
		(define (in9 . ps) (of (apply path ps) '(Lsyl anr (Lsyl anl anl))))
		(define z21 (append zs '(z17 z18 z19 z20 z21)))
		(define F
			(add-decls F
				(list
					(let* ((given '((v "V") (n "K") (s "S") (d "D") (p "P") (i "I"))) (is (λ (g) (cat (symbol->string (car g)) " = " (cadr g)))) (C6 (fold (λ (c g) (cat "(" c " ∧ " (is g) ")")) "Q" given))
							(inside-at (λ (xs) (cat "lc_inside O W Y F Z T A H B C U J M" (apply cat (map (λ (x) (cat " " x)) xs)))))
							(under (λ (k) (let loop ((k k)) (if (= k 0) 'anr (of (loop (- k 1)) 'anl)))))
							(up (let loop ((k 6)) (if (= k 1) 'anl (of (loop (- k 1)) 'anl)))))
						(lemma 'lc_next_at 'local
							'((Q wff) (O W Y F Z T A H B C U J M V K S D P I class) (bound v n s d p i set)
								(h "Q → lc_inside O W Y F Z T A H B C U J M V K S D P I") (s1 "Q → is_set V") (s2 "Q → is_set K") (s3 "Q → is_set S") (s4 "Q → is_set D") (s5 "Q → is_set P") (s6 "Q → is_set I"))
							"Q → lc_next O W Y F Z T A H B C U J M"
							(list 'cg (cat C6 " → (" (inside-at '("v" "n" "s" "d" "p" "i")) " ↔ " (inside-at '("V" "K" "S" "D" "P" "I")) ")") (ilist 'by 'congr (map under '(5 4 3 2 1 0))))
							(list 'a0 (cat C6 " → " (inside-at '("v" "n" "s" "d" "p" "i"))) (list 'mpbird 'cg (of 'h up)))
							(list 'a1 (cat C6 " → ∃ v ∃ n ∃ s ∃ d ∃ p ∃ i (lc_between O W Y F Z T A H B C U J M v n s d p i ∨ " (inside-at '("v" "n" "s" "d" "p" "i")) ")")
								'(Lsyl (!! iex v) (Lsyl (!! iex n) (Lsyl (!! iex s) (Lsyl (!! iex d) (Lsyl (!! iex p) (Lsyl (!! iex i) (Lsyl orr a0))))))))
							(list 'a2 (cat C6 " → lc_next O W Y F Z T A H B C U J M") 'a1)
							'(e1 "is_set V → ∃ v v = V" Lid) '(e2 "is_set K → ∃ n n = K" Lid) '(e3 "is_set S → ∃ s s = S" Lid) '(e4 "is_set D → ∃ d d = D" Lid) '(e5 "is_set P → ∃ p p = P" Lid) '(e6 "is_set I → ∃ i i = I" Lid)
							'(!! opsUse v (Lsyl e1 s1) (!! opsUse n (Lsyl e2 (yz_lift s2)) (!! opsUse s (Lsyl e3 (yz_lift (yz_lift s3))) (!! opsUse d (Lsyl e4 (yz_lift (yz_lift (yz_lift s4))))
								(!! opsUse p (Lsyl e5 (yz_lift (yz_lift (yz_lift (yz_lift s5))))) (!! opsUse i (Lsyl e6 (yz_lift (yz_lift (yz_lift (yz_lift (yz_lift s6)))))) a2))))))))
					(lemma 'lc_next_arm 'local
						(list '(O W Y F In A C Z U J H B N class) '(bound k1 g r x u d c v k2 q1 d1 q2 d2 o j set) '(Q (wff k1 g r x u d c v k2 q1 d1 q2 d2 o j)) '(bound z1 z2 z3 z4 z5 z6 z7 set)
							(list 'st (cat "Q → lc_state O W Y F Z In A H B C U J N " more " (ms c) " sites " d u " after " u1")) '(hz "Q → yp_field N A blf_held = mz") '(re "Q → rl_regs N A r ∧ rbe_Regs r") '(ty "Q → lc_types g x")
							'(ar "Q → lc_derives O W (br_is_body u d g k1 q1 d1) ∧ lc_derives O W (br_is_blocks q1 d1 q2 d2)") (list 'on (cat "Q → " (open-at sites "k1" "r" "x"))) '(nc "Q → pNat c") '(nj "Q → pNat j"))
						"Q → lc_next O W Y F Z In A H B C U J N"
						(list 'bo (cat "Q → lc_body O W Y F " more " (ms c) k1 g u d") '(Lsyl (!! lc_body_arm q1 d1 z1 z2 z3 z4 z5 z6 z7) ar))
						'(kk "k1 = k1" mEqId) '(hl "yp_field N A blf_held = mz ∧ (k1 = k1 ∧ lc_types g x) → lc_held N A k1 g k1 x" lc_held_none) '(ho "Q → lc_held N A k1 g k1 x" (Lsyl hl (iand hz (iand (La1i kk) ty))))
						(list 'i0 (cat "Q → " (inside "k1" "g" "k1" "r" "x")) '(iand (iand bo ho) (iand re on)))
						# the names of the definition, as the arm has those of the body
						(list 'i1 (cat "Q → ∃ z5 " (inside "k1" "g" "k1" "r" "z5")) '(by exi i0 x)) (list 'i2 (cat "Q → ∃ z4 ∃ z5 " (inside "k1" "g" "k1" "z4" "z5")) '(by exi i1 r))
						(list 'i3 (cat "Q → ∃ z3 ∃ z4 ∃ z5 " (inside "k1" "g" "z3" "z4" "z5")) '(by exi i2 k1)) (list 'i5 (cat "Q → ∃ z2 ∃ z3 ∃ z4 ∃ z5 " (inside "k1" "z2" "z3" "z4" "z5")) '(by exi i3 g))
						(list 'i6 (cat "Q → ∃ z1 ∃ z2 ∃ z3 ∃ z4 ∃ z5 " (inside "z1" "z2" "z3" "z4" "z5")) '(by exi i5 k1))
						(list 'i4 (cat "Q → lc_inside O W Y F Z In A H B C U J N " more " (ms c) " sites " d u " after) '(iand st i6))
						(list 'v1 (cat "is_set " more) '(ax_mp set_is_set ym_adjoin_set)) (list 'v2 (cat "is_set (adjoin_class o (pair (pAdd H (pAdd j u2)) (pair " count " mz)))") '(ax_mp set_is_set ym_adjoin_set)) (list 'v3 (cat "is_set " sites) 'v2)
						'(v4 "pNat c → pNat (ms c)" pSuccNat) '(v5 "pNat (ms c) → is_set (ms c)" yn_number) (list 'v6 "pNat (Tb0 (Tb1 u1))" (bkM-nat 6)) (list 'v7 (cat "pNat j → pNat (Tb0 (Tb1 u1)) → pNat " after) 'pAddNat) (list 'v8 (cat "pNat " after " → is_set " after) 'yn_number)
						(list 'v9 (cat "Q → is_set " after) '(by taut nj v6 v7 v8))
						'(!! lc_next_at z1 z2 z3 z4 z5 z6 i4 (La1i v1) (Lsyl v5 (Lsyl v4 nc)) (La1i v3) (La1i set_is_set) (La1i set_is_set) v9))
					(lemma 'lc_sites_cg_less 'local '((N M A H B C Z R T S class)) "R = T → (lc_less N R M S A H B C Z ↔ lc_less N T M S A H B C Z)" '(by congr))
					(lemma 'lc_sites_cg_code 'local '((N A H B C Z R T I G J class)) "R = T → (lc_code N R A H B C Z I G J ↔ lc_code N T A H B C Z I G J)" '(by congr))
					(lemma 'lc_sites_cg_file 'local '((N A H B C Z R T E L class)) "R = T → (lc_file N A H B C Z R E L ↔ lc_file N A H B C Z T E L)" '(by congr))
					(lemma 'lc_sites_cg_open 'local '((W N A H B C U Z R T V D X class)) "R = T → (lc_open W N A H B C U Z R V D X ↔ lc_open W N A H B C U Z T V D X)" '(by congr))
					(lemma 'lc_gen_up 'local '((Y X class)) "pNat Y ∧ pNat X → pNat (pAdd Y X) ∧ ¬ paLT (pAdd Y X) Y" '(a "pNat Y → pNat X → pNat (pAdd Y X)" pAddNat) '(b "pNat Y ∧ pNat X → ¬ paLT (pAdd Y X) Y" (by lia)) '(by taut a b))
					(apply lemma
						(append
							(list 'lc_branch_done 'local
								(append (list '(O W Y F A In Stop C Z U J H End Source B M E N class) (append '(bound) (append used '(o j set))) (list 'Q (cons 'wff (append used '(o j)))) (append '(bound) (append z21 '(set)))) done-hyps)
								"Q → lc_next O W Y F Z In A H B C U J N")
							(append (parts-of-state)
								(list
									(list 'w1 (cat "Q → " (laid-text "M")) '(lc_laid_where m b s)) '(nb "Q → pNat A" (yz_nat b)) '(ar "Q → ya_area M A blc_size_arena" (lw_arena s b)) '(nh "Q → pNat H" (by taut w1))
									(list 'hf "Q → ((sx_isNat (sx_arg1 (rl_head_of r)) ∧ sx_isNat (sx_arg2 (rl_head_of r))) ∧ abl_num (sx_arg1 (rl_head_of r))) ∧ ((sx_isPlaces (sx_arg1 r) ∧ sx_isPlaces (sx_arg1 (rl_freed r))) ∧ ¬ sx_head (sx_arg2 r) = sym_Nil)" (list 'lc_head_facts 'm 'ar open-rl open-rr))
									'(ph "Q → sx_isPlaces (sx_arg1 r)" (Lsyl (Lsyl anl (Lsyl anl anr)) hf))
									# the test
									(list 'oe (cat "Q → bl_test r (sx_bWord y) = " G) (list 'lc_code_test 'ph nat-y))
									'(gt "sx_isRegs r → sx_isBOp (sx_bWord y) → sx_isList abs_ins (bl_test r (sx_bWord y))" abl_testIns) '(rs "rl_regs M A r → sx_isRegs r" anl) '(wb "sx_isNat y → sx_isBOp (sx_bWord y)" sx_isBOp_bWord)
									(list 'g0 "Q → sx_isList abs_ins (bl_test r (sx_bWord y))" (list 'sylc 'gt (of 'rs open-rl) (of 'wb nat-y))) (list 'gi (cat "Q → sx_isList abs_ins " G) '(mpbid (Lsyl sx_indCong oe) g0))
									'(lx "lc_types g x → sx_isList sxt_Bind x" (!! lc_types_list z1 z2 z3)) '(xl "Q → sx_isList sxt_Bind x" (Lsyl lx (Lsyl (Lsyl anr anl) ot)))
									(list 'op "Q → lc_open W M A H B C U Z e v d (single_class (rbe_node (yb_branch (natv y) k1 k2) r x i))" (list 'mpbid (of 'lc_node_as (path 'anr 'anl 'anl 'anl 'ab)) '(Lsyl (Lsyl anr anr) ot)))
									'(pl "Q → (pNat f ∧ pNat u) ∧ ¬ paLT u f" (Lsyl lc_same_place (iand pn pu)))
									# what it wrote
									(list 'un (cat "Q → ((lc_gone M E A C U J Z c H B e o ∧ (e ⊆ o ∧ ∀ z1 ∀ z2 ∀ z3 (pair z1 (pair z2 z3) ∈ o → pair z1 (pair z2 z3) ∈ e ∨ paLT z2 (natv Z)))) ∧ (yv_alike M E (pAdd A #8) (pAdd A #128) ∧ (yp_field M A blf_pos = pAdd H i ∧ yp_field E A blf_pos = pAdd H j))) ∧ (((pNat i ∧ pNat j) ∧ (¬ paLT j i ∧ ¬ paLT (pAdd i #32) j)) ∧ lc_puts E o A H B C Z i " G " j)") '(Lsyl (!! lc_piece_is z1 z2 z3) pi))
									'(cf "f = u → pAdd In f = pAdd In u" (by congr)) '(nn "Q → yp_field M A blf_next = pAdd In u" (mEqTrd nx (Lsyl cf pu)))
									'(i8 "pNat A → yv_inside (pAdd A #8) #8 (pAdd A #8) (pAdd A #128)" lc_ahead_8) (list 'ne "Q → yp_field E A blf_next = pAdd In u" (list 'mEqTrd (list 'yv_alike_at (pc 'anl 'anr 'anl) '(Lsyl i8 nb)) 'nn))
									(list 'px "Q → yp_field E A blf_pos = pAdd H j" (pc 'anr 'anr 'anr 'anl))
									(list 'cd0 (cat "Q → lc_code E o A H B C Z i " G " j") (list '!! 'lc_puts_code 'z1 'z2 'z3 'z4 'z5 'z6 'z7 'z8 'z9 'z10 (pc 'anr 'anr) (list 'iand 'nh (pc 'anr 'anl 'anl 'anr)) 'px 'gi))
									'(cd1 "Q → lc_code E o A H B C Z i (bl_test r (sx_bWord y)) j" (mpbird (Lsyl lc_code_cg (iand oe (La1i mEqId))) cd0))
									# the state
									(list 'rk "Q → rbe_Regs r" open-rr)
									(list 'bs (cat "Q → lc_state O W Y F Z In A H B C U J N " more " (ms c) " sites " d u " after " u1 ∧ (((yp_field N A blf_held = mz ∧ rl_regs N A r) ∧ (lc_less N " sites " E o A H B C Z ∧ lc_less E o M e A H B C Z)) ∧ (lc_quads N M U c ∧ (yw_get N (pAdd (lc_record_at U c) blf_branch_quad)) = pAdd H (pAdd j u2)))")
										(append '(!! lc_branched_state) (append z21
											(list 'm 'b 's 'me 'se 'mn 'sn 'od 'mk 'bl 'st 'hm (pc 'anl 'anl 'anl) (pc 'anl 'anr 'anl 'anl) '(!! lc_piece_at z7 z8 z9 pi) 'ne 'px 'pl (list 'iand (pc 'anl 'anl 'anr) (pc 'anl 'anr 'anl 'anr)) '(iand re rk) '(Lsyl (Lsyl anr anl) ot) (of 'anr arms)))))
									(list 'le (cat "Q → lc_less N " sites " M e A H B C Z") (of '(!! lc_less_trans z1 z2) (path 'anr 'anl 'anr 'bs)))
									(list 'cd (cat "Q → lc_code N " sites " A H B C Z i (bl_test r (sx_bWord y)) j") (of '(!! lc_code_less z1 z2) (list 'iand (path 'anl 'anr 'anl 'anr 'bs) 'cd1)))
									(list 'ou (cat (opened "E" "N") " → lc_jumps N A H B C Z " sites " j") (list 'by 'taut (list 'lc_opened 'E 'N 'A 'H 'B 'C 'Z 'o '(yp_field E A blf_open) '(pAdd (natv Z) c) 'j)))
									(list 'ju (cat "lc_jumps N A H B C Z " sites " j → ∀ z1 ∀ z2 (lc_file N A H B C Z " sites " z1 z2 → a64_at z1 (x_addr j) mz x_escape ∧ a64_at z1 (x_addr j) u1 cpu_x84)") 'Lid)
									(list 'jc (cat "Q ∧ lc_file N A H B C Z " sites " z1 z2 → a64_at z1 (x_addr j) mz x_escape ∧ a64_at z1 (x_addr j) u1 cpu_x84") (list 'imp '(Lsyl (Lsyl (!! eal z2) (!! eal z1)) (Lsyl ju (Lsyl ou od)))))
									(list 'wa "Q → lc_waiting v c" (path 'anl 'anl 'anl 'anr 'anr 'anr 'lc_state_is 'st))
									(list 'v2 (cat "is_set (adjoin_class o (pair (pAdd H (pAdd j u2)) (pair " count " mz)))") '(ax_mp set_is_set ym_adjoin_set)) (list 'v3 (cat "is_set " sites) 'v2)
									(by-sites 'c1 "less" less-at) (by-sites 'c2 "code" code-at) (by-sites 'c3 "file" file-at) (by-sites 'c4 "open" (λ (t) (open-at t "k1" "r" "x")))
									(list 'le9 (cat S9 " → " (less-at "z9")) '(mpbird (Lsyl c1 anr) (yz_lift le))) (list 'cd9 (cat S9 " → " (code-at "z9")) '(mpbird (Lsyl c2 anr) (yz_lift cd)))
									(list 'jc9 (cat S9 " ∧ " (file-at "z9") " → a64_at z1 (x_addr j) mz x_escape ∧ a64_at z1 (x_addr j) u1 cpu_x84") '(by taut c3 jc))
									(list 'on9 (cat S9 " → " (open-at "z9" "k1" "r" "x"))
										(list '!! 'lc_open_branch 'y 'k1 'k2 'j 'z1 'z2 'z3 'z4 (lift 'op) 'le9 (lift (list 'iand 'wa (path 'anl 'anr 'anr 'bs))) (lift (list 'iand (pc 'anr 'anl 'anl 'anr) (path 'anr 'anr 'anr 'bs))) 'cd9 'jc9 '(yz_lift (iand (iand rk xl) yr))))
									(list 'os (cat "is_set " sites " → ∃ z9 z9 = " sites) 'Lid)
									(list 'on (cat "Q → " (open-at sites "k1" "r" "x")) '(!! opsUse z9 (La1i (ax_mp v3 os)) (mpbid (Lsyl c4 anr) on9)))
									(list '!! 'lc_next_arm 'k1 'g 'r 'x 'u 'd 'c 'v 'k2 'q1 'd1 'q2 'd2 'o 'j 'z1 'z2 'z3 'z4 'z5 'z6 'z7 '(Lsyl anl bs) (path 'anl 'anl 'anl 'anr 'bs) (list 'iand (path 'anr 'anl 'anl 'anr 'bs) 'rk) '(Lsyl (Lsyl anr anl) ot) (of 'anl arms) 'on 'nc (pc 'anr 'anl 'anl 'anr))))))

					# --From the row
					(let* ((ran-row '(("D" "M") ("K" "c") ("X0" "e") ("I" "i"))) (at-arm (cat "(rbe_name y ∧ " (rename ran-row (to-arm G "r")) ")")) (Q8 (cat "(Q ∧ " at-arm ")"))
							(P1 (cat "(" Q8 " ∧ " (piece "m8") ")")) (C9 (cat "(" P1 " ∧ (" (known-of "n9") " ∧ " (opened "m8" "n9") "))"))
							(arm (at "first_arm" "(rl_3 A #132 mz)" "m8")) (by1 (λ (h) (lift (lift h)))) (by9 (λ (h) (lift (by1 h)))))
						(apply lemma
							(append
								(list 'lc_branch_row 'local
									(append (list (append run-classes '(M class)) (append '(bound) (append used '(set))) (list 'Q (cons 'wff used)) item-classes (append '(bound m8 n9 o j) (append z21 '(set))))
										(append program (append (state-hyps "M") (cons bl (cons inn (append here-hyps (append (row-facts "branch")
											(list '(e4 "Q → V4 = natv y") (list 'to (cat "Q ∧ (" (known-of "n9") " ∧ (lc_next O W Y F Z In A H B C U J n9 ∧ " (next "n9") " ∈ All)) → " (next "n9") " ∈ " goal))))))))))
									(cat "Q → " (at "sink_branch" "(yp_1 A)" "M") " ∈ " goal))
								(append start-steps
									(list
										(list 'w1 (cat "Q → " (laid-text "M")) '(lc_laid_where m b s)) '(nz "Q → pNat (natv Z) ∧ pNat c" (by taut w1 nc)) (list 'tn "pNat #32 ∧ ¬ paLT #4096 #32" (list 'iani (bkM-nat 32) (not-below 4096 32)))
										# at `first-arm`
										(list 'ru (cat Q8 " → (rl_regs m8 A r ∧ sx_isList sxt_Ins " G ") ∧ ∃ o ∃ j " (piece "m8")) (of '(!! lc_ran_is o j) (path 'anl 'anr 'anr 'anr)))
										(list 'rt (cat P1 " → (lc_fit m8 A In Stop C Z U J H End c B o ∧ (((pNat A ∧ pNat J) ∧ pNat H) ∧ (pNat " (f "M" "change") " ∧ pNat " (f "m8" "change") "))) ∧ (((pNat j ∧ ¬ paLT j #168) ∧ paLT j #2143297536) ∧ " (f "m8" "pos") " = pAdd H j)")
											(list '!! 'lc_ran_fit 'z1 'z2 'z3 (in8 'anl 'anl 'anr) (by1 'b) (in8 'anr 'anl 'anr) (by1 'dn) (by1 'om) (by1 'nc) (by1 'ls) 'tn 'anr))
										# at `next`
										(list 'dd (cat C9 " → lc_next O W Y F Z In A H B C U J n9")
											(append (ilist '!! 'lc_branch_done (append used (append '(o j) z21)))
												(map (λ (h)
														(case (car h)
															((yr) (in9 'anl)) ((me) (in9 'anl 'anl 'anr)) ((se) (in9 'anr 'anl 'anr)) ((re) '(Lsyl (Lsyl (Lsyl anl anl) ru) (Lsyl anl anl))) ((pi) '(Lsyl anr anl))
															((mn) (path 'anl 'anl 'anr)) ((sn) (path 'anr 'anl 'anr)) ((od) (path 'anr 'anr)) (else (by9 (car h)))))
													done-hyps)))
										(list 't9 (cat C9 " ∧ " (next "n9") " ∈ All → " (next "n9") " ∈ " goal) (of 'to (list 'iand '(Lsyl (Lsyl anl (Lsyl anl anl)) anl) (list 'iand '(Lsyl (Lsyl anl anr) anl) '(iand (Lsyl dd anl) anr)))))
										(list 'n8 (cat C9 " → " (next "n9") " ∈ " goal) '(Lsyl (ob_to_if ym_pair_set) (exp t9)))
										(list 'aw (cat P1 " → " arm " ∈ " goal)
											(append '(!! lc_arm_walk z1 z2 n9 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 has keeps) (list (by1 'links) 'refuses 'sh 'set_is_set
												(list 'iand (in8 'anl 'anl 'anr) (list 'iand (in8 'anr 'anl 'anr) (list 'iand (in8 'anl 'anr 'anr 'anr) (list 'iand (by1 'b) (list 'iand (list 'La1i (word-bits 132)) (list 'La1i (word-bits 0)))))))
												(path 'anl 'anl 'rt) '(Lsyl anr rt) '(Lsyl (Lsyl (Lsyl anl anl) ru) anl) (of 'lc_gen_up (by1 'nz)) 'n8)))
										(list 'zz (cat Q8 " → ∃ o ∃ j " (piece "m8") " → " arm " ∈ " goal) '(!! opsElim o (!! opsElim j (exp aw)))) (list 'tt (cat Q8 " → " arm " ∈ " goal) '(by taut ru zz))
										(list '!! 'lc_branch_walk 'm8 'has 'keeps 'links 'alone 'refuses 'sh 'l 'b 'dn 'om 'nc 'ls 'it 'e4 nat-y 'su 'm 's 'rn 'hm 'kn 'tt)))))))))

		# --From `go`
		(define F
			(add-decls F
				(list
					(apply lemma
						(append
							(list 'lc_branch_at 'local
								(append (list (append run-classes '(M class)) (append '(bound) (append used '(set))) (list 'Q (cons 'wff used)) (append '(bound m8 q o j) (append z21 '(set))))
									(append (at-hyps 19 here-hyps) (list (list 'to (cat "Q ∧ (" (known-of "q") " ∧ (lc_next O W Y F Z In A H B C U J q ∧ " (next "q") " ∈ All)) → " (next "q") " ∈ " goal)))))
								(cat "Q → " at-go " ∈ " goal))
							(append go-facts
								(list (to-row "branch" (append used (append '(m8 q o j) z21)) (list word-y))))))
					(apply lemma
						(append
							(list 'lc_branch 'pub
								(ilist '(Q wff) (append run-classes '(M class)) '(bound z1 z3 q set) (public-hyps 19))
								(cat "Q → " at-go " ∈ " goal))
							(append (record-steps 19)
								(append (record-step 'gq (ilist '!! 'lc_branch_at (append used (append '(nj q nn na) z21))) here "u" no-list ends-at)
									(list
										(list 'rr (cat Q1 " → " at-go " ∈ " goal)
											(append (ilist '!! 'lc_read_branch '(x9 k1 k2 u q1 d1 q2 d2 y q3 c3 nj nn na nb nc nd nv)) (append zs (append '(z17 z18 z19 z20) (append read-hyps '(gq))))))
										'(!! lc_go_case v c e d f i p k g s1 r x hm iv rr)))))))))
		))
