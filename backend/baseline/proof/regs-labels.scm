# What the procedures of operands have in common: the place of a name, the octets for it, and the call of `emit-label`
(define-library (backend baseline proof regs-labels)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-add bkM-suc)
		(only (model yair raw bodies) stated)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (backend baseline proof regs-calls) not-below field-at place-at in-arena field-area)
		(only (backend baseline proof regs) free-in)
		(only (backend baseline proof regs-emits) literal numeral num)
		(only (backend baseline proof regs-adds) off-zero rule stated-as)
		(prefix (only (backend baseline proof regs-narrow) F) backend/baseline/proof/regs-narrow:))
	(export F part members kinds-of operand-steps about-steps chosen)
	(begin
		(define F (unit "backend/baseline/proof/regs-labels"))
		(import-unit F backend/baseline/proof/regs-narrow:F)
		(define cat string-append)
		(define arena 234752)
		(define frame 15688)
		(define pos "(yp_field M A blf_pos)")

		(def F rl_frames ((A F class)) class "ym_window (pAdd A blf_emit_label_frame) F")
		(def F rl_called ((A F V class)) class "union_class (rl_frames A F) V")
		(def F rl_holes ((K N class) (dummy a set)) class #"{a | pr a N ∈ K}")
		(def F rl_label_octets ((T X class)) class "ab_quad_put (ab_quad_at T X) sx_Nil")
		(def F rl_label_in () class "union_class (yp_in bln_emit_label) (union_class (yp_in bln_emit_label_29) (yp_in bln_emit_label_15))")
		(def F rl_ready ((P L M N A K F B class)) wff
			#"((yi_memory N ∧ ya_same_but M N (rl_adds_writes A (yp_field M A blf_pos) K (rl_frames A F))) ∧ ¬ paLT (yp_field N A blf_pos) (yp_field M A blf_pos)) ∧ (rl_room N A u8 ∧ yp_returns P L N A blf_emit_label_frame B)")
		(define post "rl_adds N n A V (rl_holes K n) u8 u4 (rl_label_octets T X) ∧ n ∈ G")
		(define back "yp_at B (yp_1 A) n H")
		(def F rl_label_post ((A N H V K G T X B class) (dummy y n set)) class (cat "{y | ∃ n (y = " back " ∧ (" post "))}"))
		(def F rl_gives ((T X O class)) wff #"sx_isList abs_ins X ∧ (ws_isSet T ∧ ab_puts X T sx_Nil = O)")
		(def F rl_5 ((A B C D E class)) class "sxd_from1 (sxd_cons (yp_word A) (sxd_cons (yp_word B) (sxd_cons (yp_word C) (sxd_cons (yp_word D) (sxd_cons (yp_word E) mz)))))")

		# --Arguments
		(define (argument i)
			(define (in-list j) (if (= j 0) '(ax_mp ym_pair_set yp_cons_first) `(ax_mp ,(in-list (- j 1)) (ax_mp ym_pair_set (yp_cons_next ,(bkM-nat (- j 1)) ,(bkM-suc (- j 1)))))))
			`(ax_mp ,(in-list (- i 1)) (ax_mp ym_pair_set (yp_from1 ,(bkM-nat (- i 1)) ,(bkM-suc (- i 1))))))
		(define (set-list k) (if (= k 0) '(ax_mp pZeroNat yn_number) `(yz_set_cons ym_pair_set ,(set-list (- k 1)))))
		(define F
			(fold (λ (F i)
					(let ((x (list-ref '("A" "B" "C" "D" "E") (- i 1))))
						(stated F 'local (num "rl_5_" i) '((A B C D E class)) (cat "yb_bits u40 " x " → yz_is (rl_5 A B C D E) " (list-ref '("u1" "u2" "(Tb1 u1)" "u4" "(Tb1 u2)") (- i 1)) " u40 " x) `((ax_mp ,(argument i) yp_is)))))
				F '(1 2 3 4 5)))
		(theorem F rl_5_set ((A B C D E class)) "is_set (rl_5 A B C D E)" `(yz_set_from1 ,(set-list 5)))

		# --Unions of blocks
		# that the part I of the N parts of a union is in it
		(define (part i n)
			(define (rights k) (if (= k 1) 'yp_right `(yp_chain ,(rights (- k 1)) yp_right)))
			(cond ((= i (- n 1)) (rights i)) ((= i 0) 'yp_left) (else `(yp_chain yp_left ,(rights i)))))
		# the class rl_NAME_in of CALLEES, classes, and BLOCKS; rl_NAME_in_BLOCK for each block
		(define (members F name callees blocks)
			(define in (cat "rl_" name "_in"))
			(define n (+ (length callees) (length blocks)))
			(fold (λ (F i)
					(let ((b (list-ref blocks i)))
						(stated F 'local (string->symbol (cat in "_" b)) '((A M H class)) (cat "yp_at bln_" b #" A M H ∈ " in) `((yp_in_by ,(part (+ (length callees) i) n))))))
				F (iota 0 1 (length blocks))))
		(theorem F rl_sub_then ((Q wff) (S T U class) (s #"Q → S ⊆ T") (t #"Q → T ⊆ U")) #"Q → S ⊆ U"
			(proof (a #"S ⊆ T → x ∈ S → x ∈ T" ya_sub_at) (b #"T ⊆ U → x ∈ T → x ∈ U" ya_sub_at) (k #"Q → x ∈ S → x ∈ U" (by taut a b s t)) (!! yk_sub x k)))
		(theorem F rl_out_less ((Q wff) (S T P K class) (s #"Q → S ⊆ T") (o "Q → ya_out T P K")) "Q → ya_out S P K"
			(proof (a #"S ⊆ T → x ∈ S → x ∈ T" ya_sub_at) (b #"ya_out T P K → x ∈ T → ¬ seq_win P K x" ya_out_at) (k #"Q → x ∈ S → ¬ seq_win P K x" (by taut a b s o)) (!! ya_out_of x k)))

		# --What is written around the call of `emit-label`
		(define emit-off (list-ref (field-at frame 'b) 3))
		(define ends (list '(n #"pNat F ∧ pNat K") '(e "pAdd blf_emit_label_frame F = G")))
		(rule F rl_called_out_at ((Q wff) (A F G V K E class) (bound x1 x2 set) ,@ends (l "¬ paLT K G") (d "pAdd K u8 = E") (m "¬ paLT blc_size_arena E") (b "Q → pNat A") (v #"Q → V ⊆ rl_outer A"))
			"Q → ya_out (rl_called A F V) (pAdd A K) u8"
			(let ((nf '(anli n)) (nk '(anri n)))
				`(:steps
					(o "Q → ya_off (pAdd A K) A K K" (ya_off_add ,(off-zero nk) ,(off-zero nk) (ya_off_here b) (ya_range_num ,nk)))
					(a "Q → ya_apart (pAdd A blf_emit_label_frame) F (pAdd A K) u8" (ya_apart_off (iani ,nf ,(bkM-nat 8)) e l ,emit-off o))
					(r "Q → ya_out (rl_outer A) (pAdd A K) u8" (!! rl_outer_out x1 x2 ,(bkM-nat 8) d m o))
					(k "Q → ya_out (union_class (ym_window (pAdd A blf_emit_label_frame) F) V) (pAdd A K) u8" (ya_out_and a (rl_out_less v r)))
					k)))
		(theorem F rl_called_out ((Q wff) (A F G V K E class) (n #"pNat F ∧ pNat K") (e "pAdd blf_emit_label_frame F = G") (l "¬ paLT K G") (d "pAdd K u8 = E") (m "¬ paLT blc_size_arena E") (b "Q → pNat A") (v #"Q → V ⊆ rl_outer A"))
			"Q → ya_out (rl_called A F V) (pAdd A K) u8" (with-dummies (x1 x2) '(rl_called_out_at n e l d m b v)))
		(rule F rl_called_pos ((Q wff) (M A F G V K class) ,@ends (l "¬ paLT blc_size_arena G") (r "Q → rl_room M A K") (v ,(cat "Q → ya_out V " pos " K")))
			(cat "Q → ya_out (rl_called A F V) " pos " K")
			(let ((nf '(anli n)) (nk '(anri n)))
				`(:steps
					(a "Q → ya_area M A blc_size_arena" (by taut r (rl_room M A K)))
					(b "Q → pNat A" (Lsyl yp_base a))
					(c ,(cat "Q → ya_apart " pos " K A blc_size_arena") (by taut r (rl_room M A K)))
					(np ,(cat "Q → pNat " pos) (by taut c (ya_apart (yp_field M A blf_pos) K A blc_size_arena)))
					(w ,(cat "Q → ya_apart " pos " K (pAdd A blf_emit_label_frame) F") (ya_apart_in (iani ,nk ,nf) ,(off-zero nk) e (ordIrrefl ,nk) l c (ya_off_here np) ,emit-off))
					(k ,(cat "Q → ya_out (union_class (ym_window (pAdd A blf_emit_label_frame) F) V) " pos " K") (ya_out_and (ya_apart_swap w) v))
					k)))
		(theorem F rl_frame_nat ((A class)) "pNat A → pNat (pAdd A blf_emit_label_frame)" `(:steps (a "pNat A → pNat blf_emit_label_frame → pNat (pAdd A blf_emit_label_frame)" pAddNat) (n "pNat blf_emit_label_frame" ,(bkM-nat frame)) (by taut a n)))
		(theorem F rl_called_less ((Q wff) (A F K V W class) (n #"pNat K ∧ pNat F") (k "¬ paLT K F") (b "Q → pNat A") (v #"Q → V ⊆ W")) #"Q → rl_called A F V ⊆ rl_called A K W"
			`(:steps
				(g "Q → pNat (pAdd A blf_emit_label_frame)" (Lsyl rl_frame_nat b))
				(o #"Q → union_class (ym_window (pAdd A blf_emit_label_frame) F) V ⊆ union_class (ym_window (pAdd A blf_emit_label_frame) K) W"
					(yz_into_and (yz_into_here n ,(off-zero '(anri n)) k (ya_off_here g)) (yz_into_next v)))
				o))
		(theorem F rl_called_free_at ((Q wff) (A V class) (bound x1 x2 set) (b "Q → pNat A") (v #"Q → V ⊆ rl_outer A")) #"Q → rl_called A u100 V ⊆ rl_free A"
			`(:steps
				(o #"Q → union_class (ym_window (pAdd A blf_emit_label_frame) u100) V ⊆ rl_free A" (yz_into_and ,(free-in (list frame frame 256 emit-off)) (rl_sub_then v (rl_free_outer b))))
				o))
		(theorem F rl_called_free ((Q wff) (A V class) (b "Q → pNat A") (v #"Q → V ⊆ rl_outer A")) #"Q → rl_called A u100 V ⊆ rl_free A" (with-dummies (x1 x2) '(rl_called_free_at b v)))

		# --The call
		(define called "yp_at bln_emit_label (rl_3 A (natv X) mz) N H")
		(define goal "yk_until P L I E J")
		(define (inner q) (cat "(yk_until P L rl_label_in E " q ")"))
		(define the-post "(rl_label_post A N H V K G T X B)")
		(theorem F rl_label_post_at ((A N H V K G T X B class) (bound n set) (y set)) (cat "y ∈ " the-post #" ↔ ∃ n (y = " back #" ∧ (" post "))") (proof (by member)))
		(rule F rl_label_call ((Q wff) (P L I E J N A H V K G T X B class) (bound n y set) (i #"rl_label_in ⊆ I") (c ,(cat "Q → " called #" ∈ yk_until P L rl_label_in E " the-post))
				(h ,(cat #"Q ∧ (" post ") → " back #" ∈ " goal)))
			(cat "Q → " called #" ∈ " goal)
			`(:steps
				(m ,(cat "y ∈ " the-post #" ↔ ∃ n (y = " back #" ∧ (" post "))") rl_label_post_at)
				(s ,(cat "y = " back " → (y ∈ " goal " ↔ " back #" ∈ " goal ")") (by congr))
				(k1 ,(cat "y = " back #" ∧ (" post ") → Q → y ∈ " goal) (by taut h s))
				(k2 ,(cat "(∃ n (y = " back #" ∧ (" post "))) → Q → y ∈ " goal) (!! eex n k1))
				(k3 ,(cat "Q → y ∈ " the-post " → y ∈ " goal) (by taut m k2))
				(k ,(cat "Q → " the-post " ⊆ " goal) (!! yk_sub y k3))
				(rl #"Q → rl_label_in ⊆ rl_label_in" rl_refl)
				(re #"Q → E ⊆ E" rl_refl)
				(w ,(cat #"(rl_label_in ⊆ rl_label_in ∧ E ⊆ E) ∧ " the-post " ⊆ " goal " → " (inner the-post) " ⊆ " (inner (cat "(" goal ")"))) yk_until_more)
				(e1 ,(cat (inner the-post) " ⊆ " (inner (cat "(" goal ")")) " → " called " ∈ " (inner the-post) " → " called " ∈ " (inner (cat "(" goal ")"))) (yp_sub ym_pair_set))
				(t ,(cat #"rl_label_in ⊆ I → " (inner (cat "(" goal ")")) " ⊆ " goal) yk_until_then)
				(e2 ,(cat (inner (cat "(" goal ")")) " ⊆ " goal " → " called " ∈ " (inner (cat "(" goal ")")) " → " called " ∈ " goal) (yp_sub ym_pair_set))
				(by taut k rl re w e1 t e2 i c)))
		# the place to return to is the block that a caller put there
		(theorem F rl_put_back ((Q wff) (P L N A F S B K class) (hb "is_set B") (hk "is_set K") (l #"Q → yw_links P L ∧ yw_alone L") (p #"pr B (pr S K) ∈ P") (m #"Q → yi_memory N ∧ ya_area N (pAdd A F) u8")
				(f "Q → ya_word N (pAdd A F) u8 (yw_word L B)")) "Q → yw_target P L S B (yp_field N A F)"
			`(:steps
				(g #"yi_memory N ∧ ya_area N (pAdd A F) u8 → ya_word N (pAdd A F) u8 (yw_word L B) → yp_field N A F = yw_word L B" yp_get)
				(t #"(yw_links P L ∧ yw_alone L) ∧ pr B (pr S K) ∈ P → yw_target P L S B (yw_word L B)" (yw_target_word hb hk))
				(c "yp_field N A F = yw_word L B → (yw_target P L S B (yp_field N A F) ↔ yw_target P L S B (yw_word L B))" (by congr))
				(by taut l p m f g t c)))

		# --The end of a contract, where all octets are there
		(theorem F rl_done ((Q wff) (M N A W V R U K I Z O S X T class) (n #"pNat K ∧ pNat I") (k "¬ paLT K I") (mm "Q → yi_memory M") (c "Q → rl_room M A K") (w #"Q → W ⊆ V") (u #"Q → R ⊆ U") (f #"Q → V ⊆ rl_free A")
				(r "Q → rl_regs M A S") (s "Q → rl_adds M N A W R I Z O") (e "Q → rl_gives T X O")) #"Q → rl_added M N A V U K (ab_puts X T sx_Nil) ∧ rl_regs N A S"
			`(:steps
				(a "Q → ya_area M A blc_size_arena" (by taut c (rl_room M A K)))
				(o ,(cat "Q → ya_apart " pos " K A blc_size_arena") (by taut c (rl_room M A K)))
				(np ,(cat "Q → pNat " pos) (by taut o (ya_apart (yp_field M A blf_pos) K A blc_size_arena)))
				(d "Q → rl_adds M N A V U K Z O" (rl_adds_wider n k np w u s))
				(g #"rl_adds M N A V U K Z O ∧ ab_puts X T sx_Nil = O → rl_added M N A V U K (ab_puts X T sx_Nil)" rl_adds_added)
				(z "Q → rl_regs N A S" (rl_adds_regs (iand mm a) o f r d))
				(by taut e d g z (rl_gives T X O))))

		# --The old compiler's octets
		(theorem F rl_gives_nil ((T class)) "ws_isSet T → rl_gives T sx_Nil sx_Nil"
			`(:steps (l "sx_isList abs_ins sx_Nil" sx_isList_Nil) (n #"ws_isSet T → rl_rest sx_Nil T sx_Nil ∧ ab_puts sx_Nil T sx_Nil = sx_Nil" rl_nil_puts) (by taut l n (rl_gives T sx_Nil sx_Nil))))
		(define (given i o) (cat "sx_isList abs_ins " i #" ∧ (ws_isSet T ∧ ab_puts " i " T sx_Nil = " o ") → rl_gives T " i " " o))
		# the instruction I before J, with WHEN; OUT gives its octets from those of J
		(define (gives F name xs when i out by)
			(stated F 'local name `((,@xs J T R class)) (cat #"(" when #") ∧ rl_gives T J R → rl_gives T " i " " (out "R"))
				`((z "ws_isSet sx_Nil" sx_Nil_set)
					(p ,(cat "(" when #") ∧ rl_rest J T sx_Nil → sx_isList abs_ins " i #" ∧ ab_puts " i " T sx_Nil = " (out "(ab_puts J T sx_Nil)")) ,by)
					(c ,(cat "ab_puts J T sx_Nil = R → " (out "(ab_puts J T sx_Nil)") " = " (out "R")) (by congr))
					(t ,(cat "ab_puts " i " T sx_Nil = " (out "(ab_puts J T sx_Nil)") #" ∧ " (out "(ab_puts J T sx_Nil)") " = " (out "R") " → ab_puts " i " T sx_Nil = " (out "R")) (mEqTrd anl anr))
					(o ,(given i (out "R")) Lid)
					(by taut z p c t o (rl_gives T J R) (rl_rest J T sx_Nil)))))
		(define l81 (literal #x81))
		(define F (gives F 'rl_gives_rr '(O D E) #"(abl_num D ∧ abl_num E) ∧ O ∈ abs_byte" "(bl_rr O D E J)" (λ (r) (cat "(rl_op D O D E " r ")")) 'rl_registers_puts))
		(define F (gives F 'rl_gives_quad '(A) "sx_isNat A" "(sx_Cons (sx_iQuad A) J)" (λ (r) (cat "(rl_quad A " r ")")) 'rl_number_puts))
		(define F (gives F 'rl_gives_const '(D A) #"abl_num D ∧ sx_isNat A" "(bl_const D A J)" (λ (r) (cat "(rl_const_octets D A " r ")")) 'rl_const_puts))
		(theorem F rl_gives_cell ((O D X T class)) #"(abl_num D ∧ (O ∈ abs_byte ∧ sx_isNat X)) ∧ ws_isSet T → rl_gives T (bl_rc O D X sx_Nil) (rl_cell_octets O D X sx_Nil)"
			`(:steps
				(n #"ws_isSet T → rl_rest sx_Nil T sx_Nil ∧ ab_puts sx_Nil T sx_Nil = sx_Nil" rl_nil_puts)
				(p #"(abl_num D ∧ (O ∈ abs_byte ∧ sx_isNat X)) ∧ (sx_isList abs_ins sx_Nil ∧ (ws_isSet T ∧ ws_isSet sx_Nil)) → sx_isList abs_ins (bl_rc O D X sx_Nil) ∧ ab_puts (bl_rc O D X sx_Nil) T sx_Nil = rl_cell_octets O D X (ab_puts sx_Nil T sx_Nil)" rl_cell_puts)
				(c "ab_puts sx_Nil T sx_Nil = sx_Nil → rl_cell_octets O D X (ab_puts sx_Nil T sx_Nil) = rl_cell_octets O D X sx_Nil" (by congr))
				(t #"ab_puts (bl_rc O D X sx_Nil) T sx_Nil = rl_cell_octets O D X (ab_puts sx_Nil T sx_Nil) ∧ rl_cell_octets O D X (ab_puts sx_Nil T sx_Nil) = rl_cell_octets O D X sx_Nil → ab_puts (bl_rc O D X sx_Nil) T sx_Nil = rl_cell_octets O D X sx_Nil" (mEqTrd anl anr))
				(by taut n p c t (rl_rest sx_Nil T sx_Nil) (rl_gives T (bl_rc O D X sx_Nil) (rl_cell_octets O D X sx_Nil)))))
		# I is the number or the label that is a part of the instruction, alone at the end
		(define (gives-with F name xs when i out by)
			(stated F 'local name `((,@xs I T R class)) (cat "(" when #") ∧ rl_gives T (sx_Cons I sx_Nil) R → rl_gives T " i " " (out "R"))
				`((z "ws_isSet sx_Nil" sx_Nil_set)
					(p ,(cat "(" when #") ∧ rl_rest (sx_Cons I sx_Nil) T sx_Nil → sx_isList abs_ins " i #" ∧ ab_puts " i " T sx_Nil = " (out "(ab_puts (sx_Cons I sx_Nil) T sx_Nil)")) ,by)
					(c ,(cat "ab_puts (sx_Cons I sx_Nil) T sx_Nil = R → " (out "(ab_puts (sx_Cons I sx_Nil) T sx_Nil)") " = " (out "R")) (by congr))
					(t ,(cat "ab_puts " i " T sx_Nil = " (out "(ab_puts (sx_Cons I sx_Nil) T sx_Nil)") #" ∧ " (out "(ab_puts (sx_Cons I sx_Nil) T sx_Nil)") " = " (out "R") " → ab_puts " i " T sx_Nil = " (out "R")) (mEqTrd anl anr))
					(o ,(given i (out "R")) Lid)
					(by taut z p c t o (rl_gives T (sx_Cons I sx_Nil) R) (rl_rest (sx_Cons I sx_Nil) T sx_Nil)))))
		(define F (gives-with F 'rl_gives_ri '(G D) #"abl_num G ∧ abl_num D" "(bl_ri G D I sx_Nil)" (λ (r) (cat "(rl_op sx_Z " l81 " G D " r ")")) 'rl_group_puts))
		(define F (gives-with F 'rl_gives_low '(D) "abl_num D" "(bl_low D I sx_Nil)" (λ (r) (cat "(rl_low_head D " r ")")) 'rl_low_puts))
		(theorem F rl_gives_label ((T X class)) #"sx_isNat X ∧ ws_isSet T → rl_gives T (sx_Cons (sx_iLab X) sx_Nil) (rl_label_octets T X)"
			`(:steps
				(n #"ws_isSet T → rl_rest sx_Nil T sx_Nil ∧ ab_puts sx_Nil T sx_Nil = sx_Nil" rl_nil_puts)
				(q #"sx_isNat X → sx_iLab X ∈ abs_ins" abs_insLab)
				(l #"sx_iLab X ∈ abs_ins ∧ sx_isList abs_ins sx_Nil → sx_isList abs_ins (sx_Cons (sx_iLab X) sx_Nil)" (imp sx_isList_Cons))
				(p #"sx_iLab X ∈ abs_ins → sx_isList abs_ins sx_Nil → ws_isSet T → ws_isSet sx_Nil → ab_puts (sx_Cons (sx_iLab X) sx_Nil) T sx_Nil = ab_enc (sx_iLab X) T (ab_puts sx_Nil T sx_Nil)" abs_oxPutsC)
				(e "ab_enc (sx_iLab X) T (ab_puts sx_Nil T sx_Nil) = ab_quad_put (ab_quad_at T X) (ab_puts sx_Nil T sx_Nil)" abs_oxEncL)
				(c "ab_puts sx_Nil T sx_Nil = sx_Nil → ab_quad_put (ab_quad_at T X) (ab_puts sx_Nil T sx_Nil) = ab_quad_put (ab_quad_at T X) sx_Nil" (by congr))
				(t #"ab_puts (sx_Cons (sx_iLab X) sx_Nil) T sx_Nil = ab_enc (sx_iLab X) T (ab_puts sx_Nil T sx_Nil) ∧ ab_quad_put (ab_quad_at T X) (ab_puts sx_Nil T sx_Nil) = ab_quad_put (ab_quad_at T X) sx_Nil → ab_puts (sx_Cons (sx_iLab X) sx_Nil) T sx_Nil = rl_label_octets T X"
					(mEqTrd anl (mEqTrd (La1i e) anr)))
				(by taut n q l p c t (rl_rest sx_Nil T sx_Nil) (rl_gives T (sx_Cons (sx_iLab X) sx_Nil) (rl_label_octets T X)))))
		(theorem F rl_gives_as ((T X Y O class)) #"X = Y ∧ rl_gives T Y O → rl_gives T X O" `(:steps (c "X = Y → (rl_gives T X O ↔ rl_gives T Y O)" (by congr)) (by taut c)))

		# --Smaller steps
		(theorem F rl_window_in ((Q wff) (P N R L A B E class) (n #"pNat N ∧ pNat L") (e "pAdd B L = E") (l "¬ paLT N E") (h "Q → ya_off R P A B")) #"Q → ym_window R L ⊆ ym_window P N"
			(proof (a #"Q → ym_window R L ⊆ union_class (ym_window P N) (ym_window P N)" (yz_into_here n e l h)) (rl_sub_then a (yz_into_and rl_refl rl_refl))))
		(theorem F rl_frames_in ((Q wff) (A F V class)) #"Q → rl_frames A F ⊆ rl_called A F V" (proof (a #"rl_frames A F ⊆ union_class (rl_frames A F) V" yp_left) (yz_always a)))
		(theorem F rl_called_in ((Q wff) (A F V class)) #"Q → V ⊆ rl_called A F V" (proof (a #"V ⊆ union_class (rl_frames A F) V" yp_right) (yz_always a)))
		(theorem F rl_app_one ((B R class)) #"sx_isList abs_byte (sx_Cons B sx_Nil) ∧ ws_isSet R → list_append (sx_Cons B sx_Nil) R = sx_Cons B R"
			(proof
				(n "ws_isSet R → list_append sx_Nil R = R" abs_appNilT)
				(a #"(sx_isList abs_byte (sx_Cons B sx_Nil) ∧ ws_isSet R) ∧ list_append sx_Nil R = R → list_append (sx_Cons B sx_Nil) R = sx_Cons B R" rl_app_1)
				(by taut n a)))
		(theorem F rl_adds_is ((M N A W R K Z O S class)) #"rl_adds M N A W R K Z O ∧ O = S → rl_adds M N A W R K Z S" (proof (c "O = S → (rl_adds M N A W R K Z O ↔ rl_adds M N A W R K Z S)" (by congr)) (by taut c)))
		(theorem F rl_field_word ((Q wff) (N A F X class) (m "Q → yi_memory N") (a "Q → ya_area N (pAdd A F) u8") (e "Q → yp_field N A F = X")) "Q → ya_word N (pAdd A F) u8 X"
			(proof
				(w "Q → ya_word N (pAdd A F) u8 (yp_field N A F)" (yz_get m a))
				(c "yp_field N A F = X → (ya_word N (pAdd A F) u8 (yp_field N A F) ↔ ya_word N (pAdd A F) u8 X)" (by congr))
				(by taut w c e)))
		(theorem F rl_register_bits ((R class)) "abl_num R → yb_bits u40 (natv R)"
			(proof
				(a "sx_isNat R → pNat (natv R)" natvNat)
				(w "pNat (natv R) → paLT (natv R) u10 → paLT (natv R) u10000000000000000" rl_reg_wide)
				(c #"pNat (natv R) ∧ paLT (natv R) u10000000000000000 → yb_bits u40 (natv R)" rl_word)
				(by taut a w c (abl_num R))))
		(theorem F rl_room_same ((Q wff) (M N A K S class) (mm #"Q → yi_memory M ∧ yi_memory N") (s "Q → ya_same_but M N S") (u "Q → ya_out S (pAdd A blf_pos) u8") (r "Q → rl_room M A K"))
			(cat "Q → rl_room N A K ∧ yp_field N A blf_pos = " pos)
			`(:steps
				(a "Q → ya_area M A blc_size_arena" (by taut r (rl_room M A K)))
				(b "Q → pNat A" (Lsyl yp_base a))
				(g ,(cat "Q → yp_field N A blf_pos = " pos) (rl_get_same mm ,(field-area 'pos 'a 'b) s u))
				(a1 "Q → ya_area N A blc_size_arena" (ya_area_same s a))
				(w ,(cat "Q → ya_area M " pos " K") (by taut r (rl_room M A K)))
				(w1 ,(cat "Q → ya_area N " pos " K") (ya_area_same s w))
				(c1 ,(cat "yp_field N A blf_pos = " pos " → (ya_area N (yp_field N A blf_pos) K ↔ ya_area N " pos " K)") (by congr))
				(c2 ,(cat "yp_field N A blf_pos = " pos " → (ya_apart (yp_field N A blf_pos) K A blc_size_arena ↔ ya_apart " pos " K A blc_size_arena)") (by congr))
				(by taut r g a1 w1 c1 c2 (rl_room M A K) (rl_room N A K))))
		(theorem F rl_pos_on ((P X N class)) #"(pNat P ∧ pNat X) ∧ N = pAdd P X → ¬ paLT N P" (proof (by lia :cert ((0 -1)))))
		(theorem F rl_pos_later ((P X N O class)) #"((pNat P ∧ pNat X) ∧ pNat O) ∧ (N = pAdd P X ∧ ¬ paLT O N) → ¬ paLT O P" (proof (by lia :cert ((0 -1) (1 1)))))
		# what is ready behind X octets of more
		(theorem F rl_ready_then ((Q wff) (P L M N O A K I X E F J B class) (n #"(pNat K ∧ pNat I) ∧ (pNat X ∧ (pNat J ∧ pNat F))") (e "pAdd X I = E") (k "¬ paLT K E") (f "¬ paLT J F") (b "Q → pNat A") (np "Q → pNat (yp_field M A blf_pos)")
				(s "Q → ya_same_but M N (rl_adds_writes A (yp_field M A blf_pos) K (rl_frames A J))") (g "Q → yp_field N A blf_pos = pAdd (yp_field M A blf_pos) X") (r "Q → rl_ready P L N O A I F B"))
			"Q → rl_ready P L M O A K J B"
			(let ((open (λ (at k f) (cat "(union_class (ym_window (pAdd A blf_pos) u8) (union_class (ym_window " at " " k ") (ym_window (pAdd A blf_emit_label_frame) " f ")))"))) (px (cat "(pAdd " pos " X)")))
				`(:steps
					(fa "Q → pNat (pAdd A blf_emit_label_frame)" (Lsyl rl_frame_nat b))
					(s0 ,(cat "Q → ya_same_but M N " (open pos "K" "J")) s)
					(r1 "Q → ya_same_but N O (rl_adds_writes A (yp_field N A blf_pos) I (rl_frames A F))" (by taut r (rl_ready P L N O A I F B)))
					(cs ,(cat "yp_field N A blf_pos = " px " → (ya_same_but N O (rl_adds_writes A (yp_field N A blf_pos) I (rl_frames A F)) ↔ ya_same_but N O (rl_adds_writes A " px " I (rl_frames A F)))") (by congr))
					(r2 ,(cat "Q → ya_same_but N O (rl_adds_writes A " px " I (rl_frames A F))") (by taut g r1 cs))
					(r3 ,(cat "Q → ya_same_but N O " (open px "I" "F")) r2)
					(ox ,(cat "Q → ya_off " px " " pos " X X") (ya_off_add ,(off-zero '(anl (anri n))) ,(off-zero '(anl (anri n))) (ya_off_here np) (ya_range_num (anl (anri n)))))
					(m0 ,(cat "Q → ya_same_but M O " (open pos "K" "J"))
						(yz_same_into s0 r3 rl_refl
							(yz_into_and (yz_always yp_left) (yz_into_and (yz_into_next (yz_into_here (anli n) e k ox))
									(yz_into_next (yz_into_next (rl_window_in (anri (anri n)) ,(off-zero '(anri (anri (anri n)))) f (ya_off_here fa))))))))
					(m1 ,(cat "Q → ya_same_but M O (rl_adds_writes A " pos " K (rl_frames A J))") m0)
					(no "Q → pNat (yp_field O A blf_pos)" (by taut r (rl_ready P L N O A I F B) (rl_room O A u8) (ya_apart (yp_field O A blf_pos) u8 A blc_size_arena)))
					(l ,(cat "((pNat " pos #" ∧ pNat X) ∧ pNat (yp_field O A blf_pos)) ∧ (yp_field N A blf_pos = " px #" ∧ ¬ paLT (yp_field O A blf_pos) (yp_field N A blf_pos)) → ¬ paLT (yp_field O A blf_pos) " pos) rl_pos_later)
					(nx "pNat X" (anl (anri n)))
					(by taut r m1 no l nx np g (rl_ready P L N O A I F B) (rl_ready P L M O A K J B)))))

		# --The kinds of places
		(define heads '("pReg" "pCell" "pConst" "pLab"))
		(define codes '(1 0 2 3))
		(define pairs '((0 1) (0 2) (0 3) (1 0) (1 2) (1 3) (2 0) (2 1) (2 3) (3 0) (3 1) (3 2)))
		(define (head-is p k) (cat "sx_head " p " = sym_" k))
		(define (kinds-of w v p)
			(define k (cat "yw_trunc u40 u8 " w))
			(define (says h) (cat "(" (head-is p h) #" ∧ (sx_isNat (sx_arg1 " p #") ∧ " v " = natv (sx_arg1 " p ")))"))
			(cat "((" k " = u1 → " (head-is p "pReg") #" ∧ (abl_num (sx_arg1 " p #") ∧ " v " = natv (sx_arg1 " p #"))) ∧ (" k " = mz → " (head-is p "pCell") #")) ∧ ((" k " = u2 → " (says "pConst") #") ∧ (¬ " k " = u1 ∧ (¬ " k " = mz ∧ ¬ " k " = u2) → " k " = Tb1 u1 ∧ " (says "pLab") "))"))
		(theorem F rl_kinds ((W V P class)) (cat #"sx_isPlace P ∧ rl_place W V P → " (kinds-of "W" "V" "P"))
			(let ((k (λ (n) (cat "yw_trunc u40 u8 W = " (numeral n)))) (at (λ (l i) (list-ref l i))))
				(let ((pair-steps
							(λ (tag f)
								(foldr append '()
									(map (λ (p) (let ((i (car p)) (j (cadr p))) (f i j (string->symbol (cat tag (number->string i) (number->string j) "a")) (string->symbol (cat tag (number->string i) (number->string j) "b"))))) pairs)))))
					(let ((hs (pair-steps "h" (λ (i j a b) (let ((x (at heads i)) (y (at heads j)))
										`((,a ,(cat (head-is "P" x) " → (" (head-is "P" y) " ↔ sym_" x " = sym_" y ")") (by congr)) (,b ,(cat "¬ sym_" x " = sym_" y) ,(sx-sym-ne (string->symbol x) (string->symbol y))))))))
							(ks (pair-steps "k" (λ (i j a b) (let ((x (at codes i)) (y (at codes j)))
										`((,a ,(cat (k x) " → (" (k y) " ↔ " (numeral x) " = " (numeral y) ")") (by congr)) (,b ,(cat "¬ " (numeral x) " = " (numeral y)) (by lia))))))))
						`(:steps
							(iv ,(cat "sx_isPlace P → P = sx_pCell ∨ " (head-is "P" "pReg") #" ∧ sx_isNat (sx_arg1 P) ∨ " (head-is "P" "pConst") #" ∧ sx_isNat (sx_arg1 P) ∨ " (head-is "P" "pLab") #" ∧ sx_isNat (sx_arg1 P)") sx_isPlaceInv)
							(c0 "P = sx_pCell → sx_head P = sx_head sx_pCell" sx_headEq)
							(c1 "sx_head sx_pCell = sym_pCell" sx_headNode)
							(c2 #"sx_head P = sx_head sx_pCell ∧ sx_head sx_pCell = sym_pCell → sx_head P = sym_pCell" (mEqTrd anl anr))
							(v "natv (sx_arg1 P) = V → V = natv (sx_arg1 P)" Teqcom)
							(l "natv (sx_arg1 P) = V → (paLT (natv (sx_arg1 P)) u10 ↔ paLT V u10)" (by congr))
							,@hs ,@ks
							(by taut iv c0 c1 c2 v l ,@(map car hs) ,@(map car ks) (rl_place W V P) (abl_num (sx_arg1 P))))))))
		(define F
			(fold (λ (F h)
					(stated F 'local (string->symbol (cat "rl_no_label_" h)) '((P class)) (cat (head-is "P" h) " → ¬ " (head-is "P" "pLab"))
						`((a ,(cat (head-is "P" h) " → (" (head-is "P" "pLab") " ↔ sym_" h " = sym_pLab)") (by congr)) (b ,(cat "¬ sym_" h " = sym_pLab") ,(sx-sym-ne (string->symbol h) 'pLab)) (by taut a b))))
				F '("pReg" "pCell" "pConst")))
		# F is chosen by the head of P: ws_if's over the kinds KINDS with VALUES, the last of which is for all others. The theorem says what it is for the kind MY-SYM
		(define (chosen F name binders p kinds values f my-sym)
			(define sym (λ (s i) (string->symbol (cat s (number->string i)))))
			(define (from i) (if (= i 0) f (foldr (λ (j r) (cat "(ws_if (" (head-is p (list-ref kinds j)) ") " (list-ref values j) " " r ")")) (list-ref values (length kinds)) (iota i 1 (length kinds)))))
			(define k (let loop ((ks kinds) (i 0)) (if (or (null? ks) (string=? (car ks) my-sym)) i (loop (cdr ks) (+ i 1)))))
			(define last? (= k (length kinds)))
			(define me (head-is p my-sym))
			(define eqs (append (map (λ (j) (cat (from j) " = " (from (+ j 1)))) (iota 0 1 k)) (if last? '() (list (cat (from k) " = " (list-ref values k))))))
			(define (conj es) (if (null? (cdr es)) (car es) (cat (car es) #" ∧ (" (conj (cdr es)) ")")))
			(define (trans n base) (if (= n 1) base `(mEqTrd (yz_left ,base) ,(trans (- n 1) `(yz_right ,base)))))
			(stated F 'local name binders (cat me " → " f " = " (list-ref values k))
				`(,@(foldr append '()
						(map (λ (j)
								`((,(sym "a" j) ,(cat me " → (" (head-is p (list-ref kinds j)) " ↔ sym_" my-sym " = sym_" (list-ref kinds j) ")") (by congr))
									(,(sym "b" j) ,(cat "¬ sym_" my-sym " = sym_" (list-ref kinds j)) ,(sx-sym-ne (string->symbol my-sym) (string->symbol (list-ref kinds j))))
									(,(sym "c" j) ,(cat "¬ " (head-is p (list-ref kinds j)) " → " (list-ref eqs j)) ws_ifF)))
							(iota 0 1 k)))
					,@(if last? '() `((d ,(cat me " → " (list-ref eqs k)) ws_ifT)))
					(e ,(cat (conj eqs) " → " f " = " (list-ref values k)) ,(trans (length eqs) 'Lid))
					(by taut ,@(foldr append '() (map (λ (j) (list (sym "a" j) (sym "b" j) (sym "c" j))) (iota 0 1 k))) ,@(if last? '() '(d)) e))))

		# --The place of a name
		(define place "(bl_place (sx_arg1 S) Y)")
		(define about "(rl_about M A (natv Y))")
		(define value "(rl_value M A (natv Y))")
		(theorem F rl_kinds_at ((Q wff) (M A S Y class) (r "Q → rl_regs M A S") (y #"Q → sx_isNat Y ∧ paLT (natv Y) u1000")) (cat "Q → " (kinds-of about value place))
			`(:steps
				(s #"rl_regs M A S → (rl_places M A (sx_arg1 S) ∧ rl_ring M A (sx_arg2 S)) ∧ (sx_isList sxt_Slot (sx_arg2 S) ∧ natv (list_len (sx_arg2 S)) = Tb0 (Tb0 (Tb1 u1)))" rl_regs_parts)
				(p "Q → rl_places M A (sx_arg1 S)" (by taut r s))
				(o #"Q → sx_isPlaces (sx_arg1 S) ∧ paLT (yp_field M A blf_gen) u1000000000000" (rl_places_ok p))
				(t ,(cat "sx_isPlaces (sx_arg1 S) → sx_isNat Y → sx_isPlace " place) bl_placeTy)
				(n ,(cat "Q → rl_place " about " " value " " place) (rl_place_named_ok p y))
				(k ,(cat "sx_isPlace " place #" ∧ rl_place " about " " value " " place " → " (kinds-of about value place)) rl_kinds)
				(by taut o t n k y)))
		# from the steps a: Q → ya_area M A blc_size_arena, b: Q → pNat A, and mm, r and yn, that Y is a name, what the walks ask for
		(define word "(yw_get M (yp_place_of A (natv Y)))")
		(define (operand-steps q)
			`((ny ,(cat q #" → pNat (natv Y) ∧ (yb_bits u40 (natv Y) ∧ paLT (natv Y) u1000)") (Lsyl rl_name_nat yn))
				(px ,(cat q " → yp_place A (yp_place_of A (natv Y))") (Lsyl rl_at_place (iand b yn)))
				(pz ,(cat q #" → (yb_bits u40 A ∧ yb_bits u40 (yp_place_of A (natv Y))) ∧ (ya_area M (yp_place_of A (natv Y)) u8 ∧ ya_area M (pAdd (yp_place_of A (natv Y)) u8) u8)") (Lsyl yp_place_area (iand a px)))
				(vw ,(cat q " → ya_word M (yp_place_of A (natv Y)) u8 " word) (yz_get mm (yz_left (yz_right pz))))
				(vv ,(cat q " → ya_word M (pAdd (yp_place_of A (natv Y)) u8) u8 " value) (yz_get mm (yz_right (yz_right pz))))
				(vg ,(cat q " → ya_word M (pAdd A blf_gen) u8 (yp_field M A blf_gen)") (yz_get mm ,(field-area 'gen 'a 'b)))
				(wb ,(cat q " → yb_bits u40 " about) (Lsyl rl_about_bits (yz_word_bits vw)))
				(kd ,(cat q " → " (kinds-of about value place)) (rl_kinds_at r yn))))
		# from U, Q → (TO W) for the W that `about` says, the steps to1 and to2 for what the walk of the first block has instead
		(define (about-steps q u to)
			(define w1 (cat "(yw_trunc u40 u10 " word ")"))
			(define now (cat "yw_lshr u40 u10 " word " = yp_field M A blf_gen"))
			`((t1 ,(cat now " → " about " = " w1) ws_ifT)
				(t2 ,(cat "¬ " now " → " about " = mz") ws_ifF)
				(q1 ,(cat about " = " w1 " → (" (to about) " ↔ " (to w1) ")") (by congr))
				(q2 ,(cat about " = mz → (" (to about) " ↔ " (to "mz") ")") (by congr))
				(to1 ,(cat q #" ∧ " now " → " (to w1)) (by taut ,u t1 q1))
				(to2 ,(cat q #" ∧ ¬ " now " → " (to "mz")) (by taut ,u t2 q2))))
))
