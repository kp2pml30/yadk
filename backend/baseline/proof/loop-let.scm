# The invariant behind 1 `let`, for all ops at once
#
#   lc_code_none               no octets for an op that is only noted
#   lc_op_open                 the open statement behind a `let`, by the values that `bl_op`, `bl_after` and `ab_ty` have for its form
#   lc_state_step              `lc_state` behind a row
#   lc_next_let                `lc_next` from them
(define-library (backend baseline proof loop-let)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof loop-kinds) closed)
		(prefix (only (backend baseline proof loop-writes) F) backend/baseline/proof/loop-writes:)
		(prefix (only (backend baseline proof loop-forms) F) backend/baseline/proof/loop-forms:)
		(prefix (only (backend baseline proof loop-kinds) F) backend/baseline/proof/loop-kinds:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-let"))
		(import-unit F backend/baseline/proof/loop-writes:F)
		(import-unit F backend/baseline/proof/loop-forms:F)
		(import-unit F backend/baseline/proof/loop-kinds:F)
		(define cat string-append)
		(define (same-wff name binders if-text left right) (lemma name 'local binders (cat if-text " → (" left " ↔ " right ")") '(by congr)))
		(define file-of "lc_file N A H B C Z R e l")
		(define file-parts
			(cat "((x_seq e ∧ (¬ paLT (pAdd H (x_len e)) (yp_field N A blf_pos) ∧ paLT (x_addr (x_len e)) elf_codeEnd)) ∧ ((sx_isLabels l ∧ abs_lb l) ∧ ∀ u ∀ v (pair u v ∈ lc_labels l Z → paLT v elf_codeEnd))) ∧ "
				"∃ x ∃ t ((lc_loaded e H x ∧ t = lc_labels l Z) ∧ ll_fits N H (yp_field N A blf_pos) B C (natv Z) R x t)"))
		(define (node l r x i) (cat "(single_class (rbe_node " l " " r " " x " " i "))"))
		(define let-node "(yb_let (natv y) G0 h)")
		(define new-types "(sx_Cons (sx_bind y T2) x)")
		(define in-use "(((Q ∧ f = F0) ∧ g = G0) ∧ j = J0)")
		(define F
			(add-decls F
				(list
					(lemma 'lc_use 'local '((bound x set) (Q E wff) (X class) (s "Q → is_set X") (h "Q ∧ x = X → E")) "Q → E" '(!! opsUse x s h))

					# --No octets
					(lemma 'lc_win_none 'local '((E I class) (bound j set)) "abs_win E I mz sx_Nil"
						'(z "natv (list_len sx_Nil) = mz" rl_len_none) '(c "natv (list_len sx_Nil) = mz → (paLT j (natv (list_len sx_Nil)) ↔ paLT j mz)" (by congr)) '(n "pNat j → ¬ paLT j mz" (by lia))
						'(a "(pNat j ∧ paLT j (natv (list_len sx_Nil))) → abs_ob E (pAdd I (pAdd mz j)) (x_at (sxd_bytes sx_Nil) j)" (by taut z c n))
						'(b "∀ j ((pNat j ∧ paLT j (natv (list_len sx_Nil))) → abs_ob E (pAdd I (pAdd mz j)) (x_at (sxd_bytes sx_Nil) j))" (!! ax_gen j a)) '(y "abs_win E I mz sx_Nil" b) 'y)
					(lemma 'lc_chunk_none 'local '((e l I class) (bound j set)) "(ws_isSet l ∧ pNat I) ∧ (¬ paLT (x_len e) I ∧ paLT (x_addr I) elf_codeEnd) → rbe_Chunk e l I sx_Nil I"
						'(p "ws_isSet l → ws_isSet sx_Nil → ab_puts sx_Nil l sx_Nil = sx_Nil" abs_oxPutsN) '(ns "ws_isSet sx_Nil" sx_Nil_set)
						'(z "natv (list_len sx_Nil) = mz" rl_len_none) '(c "natv (list_len sx_Nil) = mz → (pAdd (pAdd I mz) (natv (list_len sx_Nil)) = I ↔ pAdd (pAdd I mz) mz = I)" (by congr)) '(ad "pNat I → pAdd (pAdd I mz) mz = I" (by lia))
						'(lb "sx_isList abs_byte sx_Nil" sx_isList_Nil) '(li "sx_isList abs_ins sx_Nil" sx_isList_Nil) '(w "abs_win e I mz sx_Nil" (!! lc_win_none j))
						'(t "sx_isList abs_byte sx_Nil ∧ (abs_win e I mz sx_Nil ∧ pAdd (pAdd I mz) (natv (list_len sx_Nil)) = I) → abl_text e I sx_Nil I mz" Lid)
						'(te "ab_puts sx_Nil l sx_Nil = sx_Nil → (abl_text e I (ab_puts sx_Nil l sx_Nil) I mz ↔ abl_text e I sx_Nil I mz)" abl_textEq) '(ir "pNat I → ¬ paLT I I" ordIrrefl)
						'(y "((pNat I ∧ pNat I) ∧ (¬ paLT I I ∧ ¬ paLT (x_len e) I) ∧ paLT (x_addr I) elf_codeEnd) ∧ (sx_isList abs_ins sx_Nil ∧ abl_text e I (ab_puts sx_Nil l sx_Nil) I mz) → rbe_Chunk e l I sx_Nil I" Lid)
						'(e1 "pNat I → pAdd (pAdd I mz) (natv (list_len sx_Nil)) = I" (by taut z c ad)) '(e2 "ws_isSet l → ab_puts sx_Nil l sx_Nil = sx_Nil" (by taut p ns))
						'(a1 "pNat I → abl_text e I sx_Nil I mz" (by taut lb w e1 t)) '(a2 "ws_isSet l ∧ pNat I → abl_text e I (ab_puts sx_Nil l sx_Nil) I mz" (by taut e2 te a1))
						'(by taut a2 li ir y))
					(lemma 'lc_low_len 'local '((H I L class)) "((pNat H ∧ pNat I) ∧ pNat L) ∧ ¬ paLT (pAdd H L) (pAdd H I) → ¬ paLT L I" '(by lia :cert ((0 1))))
					(lemma 'lc_code_none 'local '((Q wff) (N R A H B C Z I class) (bound e l u v x t j set) (n "Q → pNat H ∧ pNat I") (p "Q → yp_field N A blf_pos = pAdd H I")) "Q → lc_code N R A H B C Z I sx_Nil I"
						(list 'd (cat file-of " → " file-parts) 'Lid) '(ln "x_seq e → pNat (x_len e)" lc_len_nat) '(ls "sx_isLabels l → ws_isSet l" sx_indSet)
						'(c "yp_field N A blf_pos = pAdd H I → (paLT (pAdd H (x_len e)) (yp_field N A blf_pos) ↔ paLT (pAdd H (x_len e)) (pAdd H I))" (by congr))
						'(l1 "((pNat H ∧ pNat I) ∧ pNat (x_len e)) ∧ ¬ paLT (pAdd H (x_len e)) (pAdd H I) → ¬ paLT (x_len e) I" lc_low_len)
						(list 'nb "pNat u400000" (bkM-nat 4194304)) (list 'ne "pNat elf_codeEnd" (bkM-nat 2147483648))
						'(l2 "((pNat I ∧ pNat (x_len e)) ∧ (pNat u400000 ∧ pNat elf_codeEnd)) ∧ (¬ paLT (x_len e) I ∧ paLT (x_addr (x_len e)) elf_codeEnd) → paLT (x_addr I) elf_codeEnd" lc_low_2)
						'(k "(ws_isSet l ∧ pNat I) ∧ (¬ paLT (x_len e) I ∧ paLT (x_addr I) elf_codeEnd) → rbe_Chunk e l I sx_Nil I" (!! lc_chunk_none j))
						(list 'q0 (cat "Q ∧ " file-of " → (pNat (x_len e) ∧ ws_isSet l) ∧ (¬ paLT (pAdd H (x_len e)) (yp_field N A blf_pos) ∧ paLT (x_addr (x_len e)) elf_codeEnd)") '(by taut d ln ls))
						(list 'q1 (cat "Q ∧ " file-of " → ¬ paLT (x_len e) I") '(by taut q0 n p c l1)) (list 'q2 (cat "Q ∧ " file-of " → paLT (x_addr I) elf_codeEnd") '(by taut q0 n q1 nb ne l2))
						(list 'g (cat "Q → " file-of " → rbe_Chunk e l I sx_Nil I") '(by taut n q0 q1 q2 k))
						(list 'a (cat "Q → ∀ e ∀ l (" file-of " → rbe_Chunk e l I sx_Nil I)") '(!! iald e (!! iald l g))) '(y "Q → lc_code N R A H B C Z I sx_Nil I" a) 'y)

					# --The open statement
					(same-wff 'lc_open_cg '((W M A H B C U Z S V D T X class)) "T = X" "lc_open W M A H B C U Z S V D T" "lc_open W M A H B C U Z S V D X")
					(same-wff 'lc_code_cg '((N R A H B C Z I G X J K class)) "G = X ∧ J = K" "lc_code N R A H B C Z I G J" "lc_code N R A H B C Z I X K")
					(same-wff 'lc_fit_cg '((Z D F V class)) "F = V" "rbe_fit Z D F" "rbe_fit Z D V")
					(same-wff 'lc_four_cg '((Ls V X T class)) "V = X" "abl_fourI Ls V T" "abl_fourI Ls X T")
					(lemma 'lc_quad_cg 'local '((Ls X Y class)) "X = Y → ab_quad_at Ls X = ab_quad_at Ls Y" '(by congr))
					(lemma 'lc_address_cg 'local '((V X T class)) "V = X → (natv (bl_address V) = T ↔ natv (bl_address X) = T)" '(a "V = X → bl_address V = bl_address X" bl_addressEq) '(Lsyl Teqeq1 (Lsyl natvEq a)))
					(lemma 'lc_target_cg 'local '((W L Ls Z X Y T class) (bound b set)) "X = Y → (rbe_target W L Ls Z X T ↔ rbe_target W L Ls Z Y T)"
						'(n "X = Y → natv X = natv Y" natvEq) '(t1 "X = Y → (sx_isNat X ↔ sx_isNat Y)" (by congr)) '(t2 "natv X = natv Y → (paLT (natv X) (natv Z) ↔ paLT (natv Y) (natv Z))" (by congr)) '(t3 "natv X = natv Y → (pr (natv X) b ∈ W ↔ pr (natv Y) b ∈ W)" (by congr))
						'(t4 "natv X = natv Y → (pr (natv X) T ∈ L ↔ pr (natv Y) T ∈ L)" (by congr)) '(t5 "X = Y → sx_iLab X = sx_iLab Y" (by congr))
						'(aneqd (aneqd (aneqd (aneqd t1 (Lsyl t2 n)) (!! exeqd b (Lsyl t3 n))) (Lsyl t4 n)) (aneqd (Lsyl lc_address_cg lc_quad_cg) (Lsyl lc_four_cg t5))))
					(lemma 'lc_op_cg 'local '((W L Ls Z D F0 G0 F G class) (bound t a k l o s b set)) "F = F0 ∧ G = G0 → (rbe_letOp W L Ls Z D F G ↔ rbe_letOp W L Ls Z D F0 G0)"
						'(c1 "F = F0 ∧ G = G0 → (G = sxd_op F ↔ G0 = sxd_op F0)" (by congr)) '(c2 "F = F0 ∧ G = G0 → (rbe_plain (sx_head F) ↔ rbe_plain (sx_head F0))" (by congr)) '(c3 "F = F0 ∧ G = G0 → (sx_head F = sym_bAddr ↔ sx_head F0 = sym_bAddr)" (by congr))
						'(a1 "F = F0 → sx_arg1 F = sx_arg1 F0" (by congr)) '(c4 "F = F0 ∧ G = G0 → (rbe_target W L Ls Z (sx_arg1 F) t ↔ rbe_target W L Ls Z (sx_arg1 F0) t)" (Lsyl (Lsyl (!! lc_target_cg b) a1) anl))
						'(c5 "F = F0 ∧ G = G0 → (F = sx_bLoad a k ∧ G = ym_load (natv a) (natv k) l o ↔ F0 = sx_bLoad a k ∧ G0 = ym_load (natv a) (natv k) l o)" (by congr))
						'(c6 "F = F0 ∧ G = G0 → (F = sx_bCode t a ∧ G = code_ptr_code s (natv a) ↔ F0 = sx_bCode t a ∧ G0 = code_ptr_code s (natv a))" (by congr))
						'(aneqd (Lsyl lc_fit_cg anl) (oreqd (oreqd (aneqd c1 (oreqd c2 (aneqd c3 (!! exeqd t c4)))) (!! exeqd a (!! exeqd k (!! exeqd l (!! exeqd o (aneq1d c5)))))) (!! exeqd t (!! exeqd a (!! exeqd s c6))))))
					(lemma 'lc_node_cg 'local '((K R S X Y I J class)) "(R = S ∧ X = Y) ∧ I = J → single_class (rbe_node K R X I) = single_class (rbe_node K S Y J)" '(by congr))
					(lemma 'lc_node_rest 'local '((K L R X I class)) "K = L → single_class (rbe_node K R X I) = single_class (rbe_node L R X I)" '(by congr))
					(lemma 'lc_bind_cg 'local '((Y T V X class)) "T = V → sx_Cons (sx_bind Y T) X = sx_Cons (sx_bind Y V) X" '(by congr))
					(lemma 'lc_let_cg 'local '((Y G V H class)) "G = V → yb_let Y G H = yb_let Y V H" '(by congr))
					(lemma 'lc_op_open 'local
						(list '(W M N A H B C U Z S R V D P F0 G0 O0 T2 J0 class) '(r x i set) '(bound y h set) '(R2 (class y)) '(Q (wff y h)) '(bound f g j e l t a k p m n b set) '(fs "Q → is_set F0") '(gs "Q → is_set G0") '(js "Q → is_set J0")
							(list 'o (cat "Q → lc_open W M A H B C U Z S V D " (node let-node "r" "x" "i"))) '(le "Q → lc_less N R M S A H B C Z") '(q "Q → lc_waiting V P ∧ lc_quads N M U P") '(cd "Q → lc_code N R A H B C Z i O0 J0")
							'(s "Q → (rbe_Regs r ∧ sx_isList sxt_Bind x) ∧ rbe_name y") '(oe "Q → bl_op r F0 = O0") '(ae "Q → bl_after r y F0 = R2") '(te "Q → ab_ty F0 x = T2")
							(list 'op (cat "Q ∧ " file-of " → rbe_letOp W (lc_layout l Z) l Z x F0 G0")))
						(cat "Q → lc_open W N A H B C U Z R V D " (node "h" "R2" new-types "J0"))
						(list 'ef (cat in-use " → f = F0") '(Lsyl (Lsyl anr anl) anl)) (list 'eg (cat in-use " → g = G0") '(Lsyl anr anl)) (list 'ej (cat in-use " → j = J0") 'anr) (list 'up (cat in-use " → Q") '(Lsyl (Lsyl anl anl) anl))
						(list 'c1 (cat "g = G0 → " (node "(yb_let (natv y) g h)" "r" "x" "i") " = " (node let-node "r" "x" "i")) '(Lsyl lc_node_rest lc_let_cg))
						(list 'c2 (cat (node "(yb_let (natv y) g h)" "r" "x" "i") " = " (node let-node "r" "x" "i") " → (lc_open W M A H B C U Z S V D " (node "(yb_let (natv y) g h)" "r" "x" "i") " ↔ lc_open W M A H B C U Z S V D " (node let-node "r" "x" "i") ")") 'lc_open_cg)
						(list 'o1 (cat in-use " → lc_open W M A H B C U Z S V D " (node "(yb_let (natv y) g h)" "r" "x" "i")) '(by taut up o eg c1 c2))
						(list 'd1 "f = F0 → bl_op r f = bl_op r F0" '(ax_mp mEqId bl_opEq)) (list 'd2 (cat in-use " → bl_op r f = O0") '(mEqTrd (Lsyl d1 ef) (Lsyl oe up)))
						'(d3 "bl_op r f = O0 ∧ j = J0 → (lc_code N R A H B C Z i (bl_op r f) j ↔ lc_code N R A H B C Z i O0 J0)" lc_code_cg)
						(list 'w1 (cat in-use " → lc_code N R A H B C Z i (bl_op r f) j") '(by taut up cd d2 ej d3))
						'(p1 "f = F0 ∧ g = G0 → (rbe_letOp W (lc_layout l Z) l Z x f g ↔ rbe_letOp W (lc_layout l Z) l Z x F0 G0)" (!! lc_op_cg t a k p m n b))
						(list 'op1 (cat in-use " ∧ " file-of " → rbe_letOp W (lc_layout l Z) l Z x f g") '(by taut up op ef eg p1))
						(list 'z (cat in-use " → lc_open W N A H B C U Z R V D " (node "h" "(bl_after r y f)" "(sx_Cons (sx_bind y (ab_ty f x)) x)" "j"))
							'(!! lc_open_let y f g h j e l o1 (Lsyl le up) (Lsyl q up) w1 (Lsyl s up) op1))
						(list 'a1 "f = F0 → bl_after r y f = bl_after r y F0" '(ax_mp mEqId (ax_mp mEqId bl_afterEq))) (list 'a2 (cat in-use " → bl_after r y f = R2") '(mEqTrd (Lsyl a1 ef) (Lsyl ae up)))
						(list 'b1 "f = F0 → ab_ty f x = ab_ty F0 x" '(sylc ab_tyEq Lid (La1i mEqId))) (list 'b2 (cat in-use " → ab_ty f x = T2") '(mEqTrd (Lsyl b1 ef) (Lsyl te up)))
						(list 'e1 (cat "(bl_after r y f = R2 ∧ ab_ty f x = T2) ∧ j = J0 → " (node "h" "(bl_after r y f)" "(sx_Cons (sx_bind y (ab_ty f x)) x)" "j") " = " (node "h" "R2" new-types "J0")) '(Lsyl lc_node_cg (iand (iand (Lsyl anl anl) (Lsyl lc_bind_cg (Lsyl anr anl))) anr)))
						(list 'e2 (cat in-use " → lc_open W N A H B C U Z R V D " (node "h" "R2" new-types "J0")) '(mpbid (Lsyl lc_open_cg (Lsyl e1 (iand (iand a2 b2) ej))) z))
						(list 'u1 (cat "((Q ∧ f = F0) ∧ g = G0) → lc_open W N A H B C U Z R V D " (node "h" "R2" new-types "J0")) '(!! lc_use j (yz_lift (yz_lift js)) e2))
						(list 'u2 (cat "(Q ∧ f = F0) → lc_open W N A H B C U Z R V D " (node "h" "R2" new-types "J0")) '(!! lc_use g (yz_lift gs) u1))
						'(!! lc_use f fs u2))

					# --The state
					(lemma 'lc_waiting_nat_1 'local '((V N class) (bound i y z k g r x p d set)) "lc_waiting V N → pNat N"
						'(u "lc_waiting V N → (is_set V ∧ pNat N) ∧ (∀ i ∀ y (pair i y ∈ V → word_below N i ∧ ∀ z (pair i z ∈ V → z = y)) ∧ ∀ i (word_below N i → ∃ k ∃ g ∃ r ∃ x ∃ p ∃ d pair i (lc_arm k g r x p d) ∈ V))" Lid) '(Lsyl (Lsyl anr anl) u))
					(closed 'lc_waiting_nat '((V N class)) "lc_waiting V N → pNat N" '(z1 z2 z3 z4 z5 z6 z7 z8 z9) 'lc_waiting_nat_1)
					(lemma 'lc_state_step 'local
						'((Q wff) (O W Y F Z B A In Stop C U J H End Source M N V K S R D P I L X class) (bound l v x y p k i g r d q t j s f w set)
							(m "Q → yi_memory M") (b "Q → yb_bits u40 A") (a "Q → yv_state M A In Stop C (natv Z) U J H End Source") (mk "Q → yj_branches M U (lc_record_at U K) J (yp_field M A blf_change) H End")
							(c "Q → lc_calm M N A C U Z K") (pa "Q → lc_past M N A J") (bl "Q → pr l x ∈ W → word_below (natv Z) l") (pl "Q → (pNat P ∧ pNat L) ∧ ¬ paLT L P") (iy "Q → (pNat I ∧ pNat X) ∧ ¬ paLT X I")
							(s1 "Q → S ⊆ R") (s2 "Q → pair p (pair l k) ∈ R → pair p (pair l k) ∈ S ∨ paLT l (natv Z)") (st "Q → lc_state O W Y F Z In A H B C U J M V K S D P I u1")
							(nx "Q → yp_field N A blf_next = pAdd In L") (px "Q → yp_field N A blf_pos = pAdd H X") (ls "Q → ll_state N A H B C (natv Z) R"))
						"Q → lc_state O W Y F Z In A H B C U J N V K R D L X u1"
						(list 'wh "Q → (pNat A ∧ (pNat In ∧ (pNat Stop ∧ (pNat C ∧ pNat (natv Z))))) ∧ ((pNat U ∧ (pNat J ∧ (pNat H ∧ (pNat End ∧ (pNat (yp_field M A blf_change) ∧ pNat (yp_field M A blf_pos)))))) ∧ ((¬ paLT C (pAdd A blc_size_arena) ∧ ¬ paLT U (pAdd C (pMul (natv Z) #8))) ∧ ((¬ paLT (yp_field M A blf_change) J ∧ ¬ paLT H (yp_field M A blf_change)) ∧ ((¬ paLT J (yp_field M A blf_open) ∧ ¬ paLT End (pAdd H #64)) ∧ ((¬ paLT (yp_field M A blf_pos) (pAdd H #64) ∧ ¬ paLT End (yp_field M A blf_pos)) ∧ ((yp_field M A blf_opens = U ∧ (yp_field M A blf_out = H ∧ yp_field M A blf_blocks = C)) ∧ (yl_div blc_size_change J (yp_field M A blf_change) ∧ (pNat (yp_field M A blf_last_block) ∧ ¬ paLT J U))))))))"
							'(lc_laid_where m b a))
						'(o "lc_state O W Y F Z In A H B C U J M V K S D P I u1 → ((pNat P ∧ yp_field M A blf_next = pAdd In P) ∧ (pNat I ∧ yp_field M A blf_pos = pAdd H I)) ∧ (ll_state M A H B C (natv Z) S ∧ lc_rest O W Y F Z A C U J M V K S D P I u1)" Lid)
						'(r0 "Q → lc_rest O W Y F Z A C U J M V K S D P I u1" (by taut st o))
						'(rp "lc_rest O W Y F Z A C U J M V K S D P I u1 → ((yp_field M A blf_open = lc_record_at U K ∧ yp_field M A blf_body = u1) ∧ (yp_field M A blf_entry_count = mz ∧ yp_field M A blf_longest = blc_most)) ∧ (((lc_waiting V K ∧ lc_arms_read O W Y F V) ∧ (lc_records M A U V ∧ lc_gens M A U J K P)) ∧ (lc_sites M U Z S K ∧ (lc_known W M C Z D I u1 ∧ lc_first M A C D P I u1)))" Lid)
						'(wn "lc_waiting V K → pNat K" lc_waiting_nat) '(kn "Q → pNat K" (by taut r0 rp wn))
						'(nn "Q → ((pNat A ∧ pNat U) ∧ (pNat J ∧ pNat K)) ∧ pNat (yp_field M A blf_last_block)" (by taut wh kn)) '(fo "Q → yp_field M A blf_opens = U" (by taut wh))
						'(r1 "Q → lc_rest O W Y F Z A C U J N V K R D L X u1" (!! lc_rest_step l v x y p k i g r d q t j s f w nn c pa fo mk bl pl iy s1 s2 r0))
						'(z "Q → ((pNat L ∧ yp_field N A blf_next = pAdd In L) ∧ (pNat X ∧ yp_field N A blf_pos = pAdd H X)) ∧ (ll_state N A H B C (natv Z) R ∧ lc_rest O W Y F Z A C U J N V K R D L X u1)" (by taut pl nx iy px ls r1))
						'(out "Q → lc_state O W Y F Z In A H B C U J N V K R D L X u1" z) 'out)

					# --The invariant
					(lemma 'lc_next_inside 'local
						'((O W Y F Z G A H B C U J M class) (bound k g l r x v c e d p i set) (Q (wff k g l r x v c e d p i)) (st "Q → lc_state O W Y F Z G A H B C U J M v c e d p i u1")
							(a "Q → (lc_body O W Y F v c k g p d ∧ lc_held M A k g l x) ∧ ((rl_regs M A r ∧ rbe_Regs r) ∧ lc_open W M A H B C U Z e v d (single_class (rbe_node l r x i)))"))
						"Q → lc_next O W Y F Z G A H B C U J M"
						'(b "Q → ∃ k ∃ g ∃ l ∃ r ∃ x ((lc_body O W Y F v c k g p d ∧ lc_held M A k g l x) ∧ ((rl_regs M A r ∧ rbe_Regs r) ∧ lc_open W M A H B C U Z e v d (single_class (rbe_node l r x i))))"
							(Lsyl (!! iex k) (Lsyl (!! iex g) (Lsyl (!! iex l) (Lsyl (!! iex r) (Lsyl (!! iex x) a))))))
						'(y "Q → lc_inside O W Y F Z G A H B C U J M v c e d p i" (iand st b)) '(z "Q → lc_between O W Y F Z G A H B C U J M v c e d p i ∨ lc_inside O W Y F Z G A H B C U J M v c e d p i" (Lsyl orr y))
						'(w "Q → ∃ v ∃ c ∃ e ∃ d ∃ p ∃ i (lc_between O W Y F Z G A H B C U J M v c e d p i ∨ lc_inside O W Y F Z G A H B C U J M v c e d p i)"
							(Lsyl (!! iex v) (Lsyl (!! iex c) (Lsyl (!! iex e) (Lsyl (!! iex d) (Lsyl (!! iex p) (Lsyl (!! iex i) z)))))))
						'(t "Q → lc_next O W Y F Z G A H B C U J M" w) 't)
					(lemma 'lc_held_none_1 'local '((M A K G X class) (bound x y z f set)) "yp_field M A blf_held = mz ∧ (K = K ∧ lc_types G X) → lc_held M A K G K X"
						'(u "(yp_field M A blf_held = mz ∧ (K = K ∧ lc_types G X)) ∨ ∃ x ∃ y ∃ z ∃ f ((((rbe_name x ∧ rbe_name y) ∧ rbe_name z) ∧ ((yp_field M A blf_held_x = natv x ∧ yp_field M A blf_held_y = natv y) ∧ yp_field M A blf_held_z = natv z)) ∧ (((yp_field M A blf_held = Tb1 u2 ∧ f = sx_bEq y z) ∨ (yp_field M A blf_held = Tb0 (Tb1 u1) ∧ f = sx_bLtu y z)) ∧ ((K = yb_let (natv x) (sxd_op f) K ∧ sx_isList sxt_Bind X) ∧ lc_types G (sx_Cons (sx_bind x (sx_B1 sx_Z)) X)))) → lc_held M A K G K X" Lid)
						'(Lsyl u orl))
					(closed 'lc_held_none '((M A K G X class)) "yp_field M A blf_held = mz ∧ (K = K ∧ lc_types G X) → lc_held M A K G K X" '(z1 z2 z3 z4) 'lc_held_none_1)
					(same-wff 'lc_body_cg '((O W Y F V N K P D G X class)) "G = X" "lc_body O W Y F V N K G P D" "lc_body O W Y F V N K X P D")
					(same-wff 'lc_types_cg '((G X G2 X2 class)) "G = G2 ∧ X = X2" "lc_types G X" "lc_types G2 X2")
					(same-wff 'lc_regs_cg '((M A R S class)) "R = S" "(rl_regs M A R ∧ rbe_Regs R)" "(rl_regs M A S ∧ rbe_Regs S)")
					(let ((in "(((Q ∧ g = G2) ∧ r = R2) ∧ x = X2)"))
						(lemma 'lc_next_let 'local
							'((O W Y F Z G A H B C U J M G2 R2 X2 class) (bound h v c e d p i set) (Q (wff h v c e d p i)) (bound g r x l set) (gs "Q → is_set G2") (rs "Q → is_set R2") (xs "Q → is_set X2")
								(st "Q → lc_state O W Y F Z G A H B C U J M v c e d p i u1") (bd "Q → lc_body O W Y F v c h G2 p d") (hz "Q → yp_field M A blf_held = mz") (ty "Q → lc_types G2 X2") (rg "Q → rl_regs M A R2 ∧ rbe_Regs R2")
								(op "Q → lc_open W M A H B C U Z e v d (single_class (rbe_node h R2 X2 i))"))
							"Q → lc_next O W Y F Z G A H B C U J M"
							(list 'up (cat in " → Q") '(Lsyl (Lsyl anl anl) anl)) (list 'eg (cat in " → g = G2") '(Lsyl (Lsyl anr anl) anl)) (list 'er (cat in " → r = R2") '(Lsyl anr anl)) (list 'ex (cat in " → x = X2") 'anr)
							(list 'a1 (cat in " → lc_body O W Y F v c h g p d") '(mpbird (Lsyl lc_body_cg eg) (Lsyl bd up)))
							(list 'a2 (cat in " → lc_types g x") '(mpbird (Lsyl lc_types_cg (iand eg ex)) (Lsyl ty up)))
							(list 'hh "h = h" 'mEqId) (list 'a3 (cat in " → yp_field M A blf_held = mz ∧ (h = h ∧ lc_types g x)") '(iand (Lsyl hz up) (iand (La1i hh) a2)))
							'(hl "yp_field M A blf_held = mz ∧ (h = h ∧ lc_types g x) → lc_held M A h g h x" lc_held_none)
							(list 'a4 (cat in " → rl_regs M A r ∧ rbe_Regs r") '(mpbird (Lsyl lc_regs_cg er) (Lsyl rg up)))
							'(c1 "r = R2 ∧ x = X2 → single_class (rbe_node h r x i) = single_class (rbe_node h R2 X2 i)" (Lsyl lc_node_cg (iand Lid (La1i mEqId))))
							(list 'a5 (cat in " → lc_open W M A H B C U Z e v d (single_class (rbe_node h r x i))") '(mpbird (Lsyl lc_open_cg (Lsyl c1 (iand er ex))) (Lsyl op up)))
							# the 2nd name for the body is needed by `lc_next_inside`
							(list 'cl "l = h → (lc_held M A h g l x ↔ lc_held M A h g h x)" '(by congr))
							(list 'c3 "l = h → (lc_open W M A H B C U Z e v d (single_class (rbe_node l r x i)) ↔ lc_open W M A H B C U Z e v d (single_class (rbe_node h r x i)))" '(Lsyl lc_open_cg lc_node_rest))
							(list 'z (cat "(" in " ∧ l = h) → lc_next O W Y F Z G A H B C U J M")
								'(!! lc_next_inside h g l r x v c e d p i (yz_lift (Lsyl st up)) (iand (iand (yz_lift a1) (mpbird (Lsyl cl anr) (yz_lift (Lsyl hl a3)))) (iand (yz_lift a4) (mpbird (Lsyl c3 anr) (yz_lift a5))))))
							(list 'u0 (cat in " → lc_next O W Y F Z G A H B C U J M") '(!! lc_use l (La1i set_is_set) z))
							'(u1 "((Q ∧ g = G2) ∧ r = R2) → lc_next O W Y F Z G A H B C U J M" (!! lc_use x (yz_lift (yz_lift xs)) u0)) '(u2 "(Q ∧ g = G2) → lc_next O W Y F Z G A H B C U J M" (!! lc_use r (yz_lift rs) u1))
							'(!! lc_use g gs u2)))
					)))
		))
