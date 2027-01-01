(define-library (backend baseline proof elf-finish-layout)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (backend baseline proof regs-calls) field-area)
		(prefix (only (backend baseline proof members) F) backend/baseline/proof/members:)
		(prefix (only (backend baseline proof start-entry) F) backend/baseline/proof/start-entry:)
		(prefix (only (backend baseline proof regs-calls) F) backend/baseline/proof/regs-calls:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/elf-finish-layout"))
		(import-unit F backend/baseline/proof/members:F)
		(import-unit F backend/baseline/proof/start-entry:F)
		(import-unit F backend/baseline/proof/regs-calls:F)

		(def F ef_layout ((M A Blocks Out End Pos class)) wff
			#"((yi_memory M ∧ ya_area M A blc_size_arena) ∧ (ya_word M (pAdd A blf_pos) u8 Pos ∧ ya_word M (pAdd A blf_out) u8 Out)) ∧ ((yv_piece M Blocks End ∧ (¬ paLT Out Blocks ∧ ¬ paLT Out (pAdd A blc_size_arena))) ∧ (¬ paLT Pos (pAdd Out (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2))))))) ∧ ¬ paLT End Pos))")

		# The numbered facts are the conjuncts of the invariant, counted from one
		(define (fact n) (if (= n 1) 'anl `(Lsyl ,(fact (- n 1)) anr)))
		(theorem F ef_layout_le ((Q wff) (X Y R S class) (x #"Q → X = R") (y #"Q → Y = S") (l #"Q → yl_le X Y"))
			#"Q → ¬ paLT S R"
			(proof
				(c #"X = R ∧ Y = S → (¬ paLT Y X ↔ ¬ paLT S R)" (by congr))
				(mpbid (Lsyl c (iand x y)) (anrd l))))
		(theorem F ef_layout_shift ((Q wff) (X Y R class) (x #"Q → pNat X") (y #"Q → pNat Y") (r #"Q → pNat R") (l #"Q → yl_le (yl_m u1 X R) (yl_m u1 Y mz)"))
			#"Q → ¬ paLT Y (pAdd X R)"
			'(ef_layout_le (ys_m1_is x r (La1i mEqId) (La1i mEqId)) (ys_m0_is y (La1i mEqId)) l))
		(theorem F ef_layout_chain ((A B K O T X class))
			#"(((pNat A ∧ pNat B) ∧ pNat K) ∧ (pNat O ∧ (pNat T ∧ pNat X))) ∧ ((¬ paLT B (pAdd A blc_size_arena) ∧ ¬ paLT O (pAdd B K)) ∧ (¬ paLT T O ∧ ¬ paLT X T)) → ¬ paLT X B ∧ ¬ paLT X (pAdd A blc_size_arena)"
			(proof (by lia :cert (((1 1) (2 1) (3 1)) ((0 1) (1 1) (2 1) (3 1))))))
		(theorem F ef_layout_run ((A In Stop Blocks Count Opens Opens_end Out End class))
			#"yv_run A In Stop Blocks Count Opens Opens_end Out End → (pNat Out ∧ pNat End) ∧ (¬ paLT Out Blocks ∧ ¬ paLT Out (pAdd A blc_size_arena))"
			`(:steps
				(a #"yv_run A In Stop Blocks Count Opens Opens_end Out End → pNat A" (yz_nat anl))
				(b #"yv_run A In Stop Blocks Count Opens Opens_end Out End → pNat Blocks" (yz_nat ,(fact 4)))
				(k #"yv_run A In Stop Blocks Count Opens Opens_end Out End → pNat (yl_m u8 Count mz)" (La1i (ax_mp pZeroNat (ax_mp yz_nat8 yl_m_nat))))
				(o #"yv_run A In Stop Blocks Count Opens Opens_end Out End → pNat Opens" (yz_nat ,(fact 6)))
				(t #"yv_run A In Stop Blocks Count Opens Opens_end Out End → pNat Opens_end" (yz_nat ,(fact 7)))
				(x #"yv_run A In Stop Blocks Count Opens Opens_end Out End → pNat Out" (yz_nat ,(fact 8)))
				(e #"yv_run A In Stop Blocks Count Opens Opens_end Out End → pNat End" (yz_nat ,(fact 9)))
				(ab #"yv_run A In Stop Blocks Count Opens Opens_end Out End → ¬ paLT Blocks (pAdd A blc_size_arena)" (ef_layout_shift a b (La1i ,(bkM-nat 234752)) ,(fact 10)))
				(bo #"yv_run A In Stop Blocks Count Opens Opens_end Out End → ¬ paLT Opens (pAdd Blocks (yl_m u8 Count mz))" (ef_layout_shift b o k ,(fact 12)))
				(ot #"yv_run A In Stop Blocks Count Opens Opens_end Out End → ¬ paLT Opens_end Opens" (ef_layout_le (ys_m0_is o (La1i mEqId)) (ys_m0_is t (La1i mEqId)) ,(fact 13)))
				(tx #"yv_run A In Stop Blocks Count Opens Opens_end Out End → ¬ paLT Out Opens_end" (ef_layout_le (ys_m0_is t (La1i mEqId)) (ys_m0_is x (La1i mEqId)) ,(fact 14)))
				(iand (iand x e) (Lsyl ef_layout_chain (iand (iand (iand (iand a b) k) (iand o (iand t x))) (iand (iand ab bo) (iand ot tx)))))))

		(theorem F ef_layout_arena ((M A class))
			#"yv_piece M A (pAdd A blc_size_arena) ∧ pNat A → ya_area M A blc_size_arena"
			`(yv_piece_in ,(bkM-nat 234752) anl anr (Lsyl ordIrrefl anr) (Lsyl ordIrrefl (ys_nat_add anr (La1i ,(bkM-nat 234752))))))
		(theorem F ef_layout_pos ((M A class))
			#"yi_memory M ∧ ya_area M A blc_size_arena → ya_word M (pAdd A blf_pos) u8 (yw_get M (pAdd A blf_pos))"
			`(yz_get anl ,(field-area 'pos 'anr '(Lsyl yp_base anr))))
		(theorem F ef_layout_out ((M A In Stop Blocks Count Opens Opens_end Out End class))
			#"((yi_memory M ∧ ya_area M A blc_size_arena) ∧ pNat Out) ∧ yv_fixed M A In Stop Blocks Count Opens Opens_end Out End → ya_word M (pAdd A blf_out) u8 Out"
			`(:steps
				(d #"pNat A → yl_m u1 A blf_out = pAdd A blf_out" (ys_m1_is Lid (La1i ,(bkM-nat 12664)) (La1i mEqId) (La1i mEqId)))
				(c #"yl_m u1 A blf_out = pAdd A blf_out → yw_get M (yl_m u1 A blf_out) = yw_get M (pAdd A blf_out)" (by congr))
				(f #"yv_fixed M A In Stop Blocks Count Opens Opens_end Out End → yw_get M (yl_m u1 A blf_out) = yl_m u1 Out mz" ,(fact 21))
				(w #"yi_memory M ∧ ya_area M A blc_size_arena → ya_word M (pAdd A blf_out) u8 (yw_get M (pAdd A blf_out))" (yz_get anl ,(field-area 12664 'anr '(Lsyl yp_base anr))))
				(yv_word_is (mEqTrd (opsSym (Lsyl c (Lsyl d (Lsyl yp_base (Lsyl anr anll))))) (mEqTrd (Lsyl f anr) (ys_m0_is (Lsyl anr anl) (La1i mEqId)))) (Lsyl w anll))))

		(theorem F ef_layout_moving ((M A In Stop Blocks Count Opens Opens_end Out End class))
			#"((pNat A ∧ pNat (yw_get M (pAdd A blf_pos))) ∧ (pNat Out ∧ pNat End)) ∧ yv_moving M A In Stop Blocks Count Opens Opens_end Out End → ¬ paLT (yw_get M (pAdd A blf_pos)) (pAdd Out (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2))))))) ∧ ¬ paLT End (yw_get M (pAdd A blf_pos))"
			`(:steps
				(d #"pNat A → yl_m u1 A blf_pos = pAdd A blf_pos" (ys_m1_is Lid (La1i ,(bkM-nat 12672)) (La1i mEqId) (La1i mEqId)))
				(c #"yl_m u1 A blf_pos = pAdd A blf_pos → yw_get M (yl_m u1 A blf_pos) = yw_get M (pAdd A blf_pos)" (by congr))
				(p #"pNat A ∧ pNat (yw_get M (pAdd A blf_pos)) → yl_m u1 (yw_get M (yl_m u1 A blf_pos)) mz = yw_get M (pAdd A blf_pos)" (ys_m0_is anr (Lsyl c (Lsyl d anl))))
				(o #"pNat Out → yl_m u1 Out (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2)))))) = pAdd Out (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2))))))" (ys_m1_is Lid (La1i ,(bkM-nat 186)) (La1i mEqId) (La1i mEqId)))
				(l #"yv_moving M A In Stop Blocks Count Opens Opens_end Out End → yl_le (yl_m u1 Out (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2))))))) (yl_m u1 (yw_get M (yl_m u1 A blf_pos)) mz)" ,(fact 9))
				(u #"yv_moving M A In Stop Blocks Count Opens Opens_end Out End → yl_le (yl_m u1 (yw_get M (yl_m u1 A blf_pos)) mz) (yl_m u1 End mz)" ,(fact 10))
				(iand (ef_layout_le (Lsyl o (Lsyl anrl anl)) (Lsyl p anll) (Lsyl l anr)) (ef_layout_le (Lsyl p anll) (ys_m0_is (Lsyl anrr anl) (La1i mEqId)) (Lsyl u anr)))))

		(theorem F pub ef_layout_of ((L M A In Stop Blocks Count Opens Opens_end Out End Source class))
			#"yr_ok_sink_finish L M A In Stop Blocks Count Opens Opens_end Out End Source → ef_layout M A Blocks Out End (yw_get M (pAdd A blf_pos))"
			(proof
				(s #"yr_ok_sink_finish L M A In Stop Blocks Count Opens Opens_end Out End Source → yv_state M A In Stop Blocks Count Opens Opens_end Out End Source" anrl)
				(a #"yr_ok_sink_finish L M A In Stop Blocks Count Opens Opens_end Out End Source → pNat A" (yz_nat anrr))
				(r #"yr_ok_sink_finish L M A In Stop Blocks Count Opens Opens_end Out End Source → (pNat Out ∧ pNat End) ∧ (¬ paLT Out Blocks ∧ ¬ paLT Out (pAdd A blc_size_arena))" (Lsyl ef_layout_run (Lsyl anrl s)))
				(m #"yr_ok_sink_finish L M A In Stop Blocks Count Opens Opens_end Out End Source → yi_memory M ∧ ya_area M A blc_size_arena" (iand anl (Lsyl ef_layout_arena (iand (Lsyl anll s) a))))
				(p #"yr_ok_sink_finish L M A In Stop Blocks Count Opens Opens_end Out End Source → ya_word M (pAdd A blf_pos) u8 (yw_get M (pAdd A blf_pos))" (Lsyl ef_layout_pos m))
				(o #"yr_ok_sink_finish L M A In Stop Blocks Count Opens Opens_end Out End Source → ya_word M (pAdd A blf_out) u8 Out" (Lsyl ef_layout_out (iand (iand m (Lsyl anll r)) (Lsyl anl (Lsyl anrr s)))))
				(b #"yr_ok_sink_finish L M A In Stop Blocks Count Opens Opens_end Out End Source → yv_piece M Blocks End" (Lsyl anrl (anld s)))
				(v #"yr_ok_sink_finish L M A In Stop Blocks Count Opens Opens_end Out End Source → yv_moving M A In Stop Blocks Count Opens Opens_end Out End" (Lsyl anrl (Lsyl anrr s)))
				(iand (iand m (iand p o)) (iand (iand b (anrd r)) (Lsyl ef_layout_moving (iand (iand (iand a (yz_nat (yz_word_bits p))) (anld r)) v))))))
		(theorem F pub ef_entry_zero ((M A class))
			#"(yi_memory M ∧ ya_area M A blc_size_arena) ∧ yw_get M (pAdd A blf_entry_count) = mz → ya_word M (pAdd A blf_entry_count) u8 mz"
			`(yv_word_is anr (yz_get anll ,(field-area 217704 'anlr '(Lsyl yp_base anlr)))))
	))
