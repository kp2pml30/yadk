# Contracts of procedures, from the walks of their blocks
(define-library (backend baseline proof contracts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-add bkM-suc)
		(only (model yair raw bodies) stated)
		(prefix (only (backend baseline proof walk-places) F) backend/baseline/proof/walk-places:)
		(prefix (only (model yair raw compose) F) model/yair/raw/compose:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/contracts"))
		(import-unit F backend/baseline/proof/walk-places:F)
		(import-unit F model/yair/raw/compose:F)
		(define arena 234752)
		(define places 82504)
		(define places-end 148024)
		# a proof of ¬ paLT X Y
		(define (not-below x y)
			(if (= x y) `(ordIrrefl ,(bkM-nat x)) `(mt (ax_mp ,(bkM-lt y x) (ax_mp ,(bkM-nat y) ordTrans)) (ordIrrefl ,(bkM-nat y)))))

		(def F yp_word ((W class)) class #"pr (yb_bv u40) W")
		(def F yp_1 ((A class)) class #"sxd_from1 (sxd_cons (yp_word A) mz)")
		(def F yp_4 ((A B C D class)) class #"sxd_from1 (sxd_cons (yp_word A) (sxd_cons (yp_word B) (sxd_cons (yp_word C) (sxd_cons (yp_word D) mz))))")
		(def F yp_at ((B A M H class)) class #"pair B (pair A (pair M H))")
		(def F yp_in ((B class) (dummy x v set)) class #"{x | ∃ v x = pair B v}")
		(def F yp_field ((M A N class)) class #"yw_get M (pAdd A N)")
		(def F yp_place ((A X class)) wff #"ya_off X A blf_places (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u4)))))))))))))))")
		(def F yp_returns ((P L M A N B class)) wff #"yw_target P L (sxd_from1 (sxd_cons (yb_bv u40) mz)) B (yp_field M A N)")
		(def F yp_open ((M A class)) wff #"¬ yp_field M A blf_open = yp_field M A blf_opens")
		(def F yp_assign_can ((M A X W V class)) wff
			#"((ya_area M A blc_size_arena ∧ yp_place A X) ∧ (yb_bits u40 W ∧ yb_bits u40 V)) ∧ (yp_open M A → ya_area M (yp_field M A blf_change) (Tb0 (Tb0 (Tb0 (Tb1 u1)))) ∧ ya_apart (yp_field M A blf_change) (Tb0 (Tb0 (Tb0 (Tb1 u1)))) A blc_size_arena)")
		(def F yp_noted ((M N A X C class)) wff
			#"((ya_word N C u8 X ∧ ya_word N (pAdd C u8) u8 (yw_get M X)) ∧ ya_word N (pAdd C u10) u8 (yw_get M (pAdd X u8))) ∧ ya_word N (pAdd A blf_change) u8 (pAdd C (Tb0 (Tb0 (Tb0 (Tb1 u1)))))")
		(def F yp_assigned ((M N A X W V class)) wff
			#"(yi_memory N ∧ (ya_word N X u8 W ∧ ya_word N (pAdd X u8) u8 V)) ∧ ((¬ yp_open M A → ya_same_but M N (ym_window X u10)) ∧ (yp_open M A → ya_same_but M N (union_class (ym_window X u10) (union_class (ym_window (pAdd A blf_change) u8) (ym_window (yp_field M A blf_change) (Tb0 (Tb0 (Tb0 (Tb1 u1))))))) ∧ yp_noted M N A X (yp_field M A blf_change)))")

		# --Arguments
		(theorem F yp_cons_first ((V M class)) #"is_set V → pr mz V ∈ sxd_cons V M"
			(proof
				(a #"pr i w ∈ sxd_cons V M ↔ (i = mz ∧ w = V ∨ ∃ j (i = ms j ∧ pr j w ∈ M))" (!! yz_cons_in j))
				(c #"i = mz ∧ w = V → (pr i w ∈ sxd_cons V M ↔ pr mz V ∈ sxd_cons V M)" (by congr))
				(b #"w = V → i = mz → pr mz V ∈ sxd_cons V M" (by taut a c))
				(b1 #"is_set V → i = mz → pr mz V ∈ sxd_cons V M" (!! yi_val0 w b))
				(b2 #"i = mz → is_set V → pr mz V ∈ sxd_cons V M" (by taut b1))
				(ax_mp (ax_mp pZeroNat yn_number) (!! yi_val0 i b2))))
		(theorem F yp_cons_next ((U V M J I class) (n #"pNat J") (e #"ms J = I")) #"is_set V → pr J V ∈ M → pr I V ∈ sxd_cons U M"
			(proof
				(a #"pr i w ∈ sxd_cons U M ↔ (i = mz ∧ w = U ∨ ∃ j (i = ms j ∧ pr j w ∈ M))" (!! yz_cons_in j))
				(x0 #"i = ms k ∧ pr k w ∈ M → i = ms k ∧ pr k w ∈ M" Lid)
				(x #"i = ms k ∧ pr k w ∈ M → ∃ j (i = ms j ∧ pr j w ∈ M)" (by exi x0 k))
				(c1 #"k = J → ms k = ms J" (by congr))
				(c2 #"i = I ∧ (ms J = I ∧ ms k = ms J) → i = ms k" (mEqTrd anl (opsSym (mEqTrd anrr anrl))))
				(c3 #"k = J ∧ w = V → (pr k w ∈ M ↔ pr J V ∈ M)" (by congr))
				(c4 #"i = I ∧ w = V → (pr i w ∈ sxd_cons U M ↔ pr I V ∈ sxd_cons U M)" (by congr))
				(q1 #"w = V → k = J → i = I → pr J V ∈ M → pr I V ∈ sxd_cons U M" (by taut a x c1 c2 c3 c4 e))
				(q0 #"is_set V → k = J → i = I → pr J V ∈ M → pr I V ∈ sxd_cons U M" (!! yi_val0 w q1))
				(q2 #"k = J → i = I → is_set V → pr J V ∈ M → pr I V ∈ sxd_cons U M" (by taut q0))
				(q3 #"i = I → is_set V → pr J V ∈ M → pr I V ∈ sxd_cons U M" (ax_mp (ax_mp n yn_number) (!! yi_val0 k q2)))
				(m #"pNat J → pNat (ms J)" pSuccNat)
				(m1 #"ms J = I → (pNat (ms J) ↔ pNat I)" (by congr))
				(m2 #"pNat I" (by taut m m1 n e))
				(ax_mp (ax_mp m2 yn_number) (!! yi_val0 i q3))))
		(theorem F yp_from1 ((V M J I class) (n #"pNat J") (e #"ms J = I")) #"is_set V → pr J V ∈ M → pr I V ∈ sxd_from1 M"
			(proof
				(a #"pr i w ∈ sxd_from1 M ↔ ∃ j (i = ms j ∧ pr j w ∈ M)" (!! yz_from1_in j))
				(x0 #"i = ms k ∧ pr k w ∈ M → i = ms k ∧ pr k w ∈ M" Lid)
				(x #"i = ms k ∧ pr k w ∈ M → ∃ j (i = ms j ∧ pr j w ∈ M)" (by exi x0 k))
				(c1 #"k = J → ms k = ms J" (by congr))
				(c2 #"i = I ∧ (ms J = I ∧ ms k = ms J) → i = ms k" (mEqTrd anl (opsSym (mEqTrd anrr anrl))))
				(c3 #"k = J ∧ w = V → (pr k w ∈ M ↔ pr J V ∈ M)" (by congr))
				(c4 #"i = I ∧ w = V → (pr i w ∈ sxd_from1 M ↔ pr I V ∈ sxd_from1 M)" (by congr))
				(q1 #"w = V → k = J → i = I → pr J V ∈ M → pr I V ∈ sxd_from1 M" (by taut a x c1 c2 c3 c4 e))
				(q0 #"is_set V → k = J → i = I → pr J V ∈ M → pr I V ∈ sxd_from1 M" (!! yi_val0 w q1))
				(q2 #"k = J → i = I → is_set V → pr J V ∈ M → pr I V ∈ sxd_from1 M" (by taut q0))
				(q3 #"i = I → is_set V → pr J V ∈ M → pr I V ∈ sxd_from1 M" (ax_mp (ax_mp n yn_number) (!! yi_val0 k q2)))
				(m #"pNat J → pNat (ms J)" pSuccNat)
				(m1 #"ms J = I → (pNat (ms J) ↔ pNat I)" (by congr))
				(m2 #"pNat I" (by taut m m1 n e))
				(ax_mp (ax_mp m2 yn_number) (!! yi_val0 i q3))))
		# that argument I, from 1, of a list has its value
		(define (argument i)
			(define (in-list j) (if (= j 0) '(ax_mp ym_pair_set yp_cons_first) `(ax_mp ,(in-list (- j 1)) (ax_mp ym_pair_set (yp_cons_next ,(bkM-nat (- j 1)) ,(bkM-suc (- j 1)))))))
			`(ax_mp ,(in-list (- i 1)) (ax_mp ym_pair_set (yp_from1 ,(bkM-nat (- i 1)) ,(bkM-suc (- i 1))))))
		(theorem F yp_is ((G X A class)) #"pr X (yp_word A) ∈ G → yb_bits u40 A → yz_is G X u40 A"
			(proof (c #"yb_at G X (yb_bv u40) A ∧ yb_bits u40 A → yz_is G X u40 A" Lid) (d #"pr X (yp_word A) ∈ G → yb_at G X (yb_bv u40) A" Lid) (by taut c d)))
		(theorem F yp_4_1 ((A B C D class)) #"yb_bits u40 A → yz_is (yp_4 A B C D) u1 u40 A" `(ax_mp ,(argument 1) yp_is))
		(theorem F yp_4_2 ((A B C D class)) #"yb_bits u40 B → yz_is (yp_4 A B C D) u2 u40 B" `(ax_mp ,(argument 2) yp_is))
		(theorem F yp_4_3 ((A B C D class)) #"yb_bits u40 C → yz_is (yp_4 A B C D) (Tb1 u1) u40 C" `(ax_mp ,(argument 3) yp_is))
		(theorem F yp_4_4 ((A B C D class)) #"yb_bits u40 D → yz_is (yp_4 A B C D) u4 u40 D" `(ax_mp ,(argument 4) yp_is))
		(theorem F yp_4_set ((A B C D class)) #"is_set (yp_4 A B C D)"
			(proof (yz_set_from1 (yz_set_cons ym_pair_set (yz_set_cons ym_pair_set (yz_set_cons ym_pair_set (yz_set_cons ym_pair_set (ax_mp pZeroNat yn_number))))))))
		(theorem F yp_in_at ((B A M H class)) #"yp_at B A M H ∈ yp_in B"
			(proof
				(m #"x ∈ yp_in B ↔ ∃ u x = pair B u" (by member))
				(c #"v = pair A (pair M H) → pair B v = pair B (pair A (pair M H))" (by congr))
				(d #"x = pair B (pair A (pair M H)) ∧ v = pair A (pair M H) → x = pair B v" (mEqTrd anl (opsSym (Lsyl c anr))))
				(e #"x = pair B (pair A (pair M H)) ∧ v = pair A (pair M H) → ∃ u x = pair B u" (by exi d v))
				(f #"v = pair A (pair M H) → x = pair B (pair A (pair M H)) → ∃ u x = pair B u" (by taut e))
				(g #"x = pair B (pair A (pair M H)) → ∃ u x = pair B u" (ax_mp ym_pair_set (!! yi_val0 v f)))
				(c2 #"x = pair B (pair A (pair M H)) → (x ∈ yp_in B ↔ pair B (pair A (pair M H)) ∈ yp_in B)" (by congr))
				(h #"x = pair B (pair A (pair M H)) → pair B (pair A (pair M H)) ∈ yp_in B" (by taut m g c2))
				(ax_mp ym_pair_set (!! yi_val0 x h))))
		(theorem F yp_sub ((A B Z class) (hz #"is_set Z")) #"A ⊆ B → Z ∈ A → Z ∈ B"
			(proof
				(s #"A ⊆ B → z ∈ A → z ∈ B" sub_mem)
				(c1 #"z = Z → (z ∈ A ↔ Z ∈ A)" (by congr))
				(c2 #"z = Z → (z ∈ B ↔ Z ∈ B)" (by congr))
				(k #"z = Z → A ⊆ B → Z ∈ A → Z ∈ B" (by taut s c1 c2))
				(ax_mp hz (!! yi_val0 z k))))

		# --Addresses: fields of the arena, places, and an entry of `changes`
		(theorem F yp_base ((M A class)) #"ya_area M A blc_size_arena → pNat A"
			(proof (s #"ya_area M A blc_size_arena → (pNat A ∧ pNat blc_size_arena) ∧ paLT (pAdd A blc_size_arena) word_mod64" ya_area_size) (by taut s)))
		(define cat string-append)
		(define (sym . parts) (string->symbol (foldr cat "" parts)))
		(define F
			(fold
				(λ (F f)
					(define n (cdr f))
					(define at (cat "(pAdd A blf_" (car f) ")"))
					(define off (cat "ya_off " at " A blf_" (car f) " blf_" (car f)))
					(let ((F
								(stated F 'local (sym "yp_off_" (car f)) '((A class)) (cat "pNat A → " off)
									`((ya_off_add ,(bkM-add 0 n) ,(bkM-add 0 n) (ya_off_here Lid) (ya_range_num ,(bkM-nat n)))))))
						(stated F 'local (sym "yp_area_" (car f)) '((M A class)) (cat "ya_area M A blc_size_arena → ya_area M " at " u8")
							`((a #"ya_area M A blc_size_arena → pNat A" yp_base)
								(b ,(cat "pNat A → " off) ,(sym "yp_off_" (car f)))
								(o ,(cat "ya_area M A blc_size_arena → " off) (by taut a b))
								(ya_area_in ,(bkM-nat 8) ,(bkM-add n 8) ,(not-below arena (+ n 8)) Lid o)))))
				F '(("open" . 12632) ("opens" . 12624) ("change" . 12648) ("assign_frame" . 15816))))
		(define F
			(stated F 'local 'yp_change_frame '((A class)) #"pNat A → ya_apart (pAdd A blf_change) u8 (pAdd A blf_assign_frame) u8"
				`((ya_apart_off (iani ,(bkM-nat 8) ,(bkM-nat 8)) ,(bkM-add 12648 8) ,(not-below 15816 12656) yp_off_change yp_off_assign_frame))))
		(define F
			(stated F 'local 'yp_entry_frame '((A C class)) #"ya_apart C (Tb0 (Tb0 (Tb0 (Tb1 u1)))) A blc_size_arena → ya_apart C (Tb0 (Tb0 (Tb0 (Tb1 u1)))) (pAdd A blf_assign_frame) u8"
				`((s #"ya_apart C (Tb0 (Tb0 (Tb0 (Tb1 u1)))) A blc_size_arena → pNat C ∧ pNat A" (by taut (ya_apart C (Tb0 (Tb0 (Tb0 (Tb1 u1)))) A blc_size_arena)))
					(f0 #"pNat A → ya_off (pAdd A blf_assign_frame) A blf_assign_frame blf_assign_frame" yp_off_assign_frame)
					(f #"ya_apart C (Tb0 (Tb0 (Tb0 (Tb1 u1)))) A blc_size_arena → ya_off (pAdd A blf_assign_frame) A blf_assign_frame blf_assign_frame" (by taut s f0))
					(c #"ya_apart C (Tb0 (Tb0 (Tb0 (Tb1 u1)))) A blc_size_arena → pNat C" (by taut s))
					(ya_apart_in (iani ,(bkM-nat 24) ,(bkM-nat 8)) ,(bkM-add 0 24) ,(bkM-add 15816 8) ,(not-below 24 24) ,(not-below arena 15824) Lid (ya_off_here c) f))))
		(define F
			(stated F 'local 'yp_place_change '((A X class)) #"yp_place A X → ya_apart X u10 (pAdd A blf_change) u8"
				`((s #"yp_place A X → pNat A" anllr)
					(f0 #"pNat A → ya_off (pAdd A blf_change) A blf_change blf_change" yp_off_change)
					(f #"yp_place A X → ya_off (pAdd A blf_change) A blf_change blf_change" (by taut s f0))
					(d #"yp_place A X → ya_off X A blf_places (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u4)))))))))))))))" Lid)
					(ya_apart_swap (ya_apart_off (iani ,(bkM-nat 8) ,(bkM-nat 16)) ,(bkM-add 12648 8) ,(not-below places 12656) f d)))))
		# the word I behind C, where I is known, and a place
		(define F
			(fold
				(λ (F t)
					(define i (cadr t))
					(stated F 'local (sym "yp_place_entry_" (car t)) '((A X C class))
						(cat "yp_place A X ∧ ya_apart C (Tb0 (Tb0 (Tb0 (Tb1 u1)))) A blc_size_arena → ya_apart X u10 " (caddr t) " u8")
						`((s #"yp_place A X ∧ ya_apart C (Tb0 (Tb0 (Tb0 (Tb1 u1)))) A blc_size_arena → pNat C" (by taut (ya_apart C (Tb0 (Tb0 (Tb0 (Tb1 u1)))) A blc_size_arena)))
							(d #"yp_place A X ∧ ya_apart C (Tb0 (Tb0 (Tb0 (Tb1 u1)))) A blc_size_arena → ya_off X A blf_places (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u4)))))))))))))))" anl)
							(ya_apart_swap
								(ya_apart_in (iani ,(bkM-nat 8) ,(bkM-nat 16)) ,(bkM-add i 8) ,(bkM-add places-end 16) ,(not-below 24 (+ i 8)) ,(not-below arena (+ places-end 16)) anr
									,(if (= i 0) '(ya_off_here s) `(ya_off_add ,(bkM-add 0 i) ,(bkM-add 0 i) (ya_off_here s) (ya_range_num ,(bkM-nat i)))) d)))))
				F '(("0" 0 "C") ("8" 8 "(pAdd C u8)") ("16" 16 "(pAdd C u10)"))))
		(define F
			(stated F 'local 'yp_place_area '((M A X class)) #"ya_area M A blc_size_arena ∧ yp_place A X → (yb_bits u40 A ∧ yb_bits u40 X) ∧ (ya_area M X u8 ∧ ya_area M (pAdd X u8) u8)"
				`((b #"ya_area M A blc_size_arena → pNat A" yp_base)
					(b1 #"ya_area M A blc_size_arena ∧ yp_place A X → pNat A" (by taut b))
					(d #"ya_area M A blc_size_arena ∧ yp_place A X → ya_off X A blf_places (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u4)))))))))))))))" anr)
					(p #"ya_area M A blc_size_arena ∧ yp_place A X → yb_bits u40 A" (ya_area_address ,(not-below arena 0) anl (ya_off_here b1)))
					(q #"ya_area M A blc_size_arena ∧ yp_place A X → yb_bits u40 X" (ya_area_address ,(not-below arena places-end) anl d))
					(r #"ya_area M A blc_size_arena ∧ yp_place A X → ya_area M X u8" (ya_area_in ,(bkM-nat 8) ,(bkM-add places-end 8) ,(not-below arena (+ places-end 8)) anl d))
					(s #"ya_area M A blc_size_arena ∧ yp_place A X → ya_area M (pAdd X u8) u8"
						(ya_area_in ,(bkM-nat 8) ,(bkM-add (+ places-end 8) 8) ,(not-below arena (+ places-end 16)) anl
							(ya_off_add ,(bkM-add places 8) ,(bkM-add places-end 8) d (ya_range_num ,(bkM-nat 8)))))
					(by taut p q r s))))
		(theorem F yp_only ((A class)) #"union_class A empty_class ⊆ A"
			(proof (u #"x ∈ union_class A empty_class ↔ x ∈ A ∨ x ∈ empty_class" in_union) (e #"¬ x ∈ empty_class" in_empty) (b #"T. → x ∈ union_class A empty_class → x ∈ A" (by taut u e)) (ax_mp tru (!! yk_sub x b))))
		(theorem F yp_windows ((A B C class)) #"union_class (union_class B (union_class C empty_class)) (union_class A empty_class) ⊆ union_class A (union_class B C)"
			(proof
				(e #"¬ x ∈ empty_class" in_empty)
				(u1 #"x ∈ union_class (union_class B (union_class C empty_class)) (union_class A empty_class) ↔ x ∈ union_class B (union_class C empty_class) ∨ x ∈ union_class A empty_class" in_union)
				(u2 #"x ∈ union_class B (union_class C empty_class) ↔ x ∈ B ∨ x ∈ union_class C empty_class" in_union)
				(u3 #"x ∈ union_class C empty_class ↔ x ∈ C ∨ x ∈ empty_class" in_union)
				(u4 #"x ∈ union_class A empty_class ↔ x ∈ A ∨ x ∈ empty_class" in_union)
				(v1 #"x ∈ union_class A (union_class B C) ↔ x ∈ A ∨ x ∈ union_class B C" in_union)
				(v2 #"x ∈ union_class B C ↔ x ∈ B ∨ x ∈ C" in_union)
				(b #"T. → x ∈ union_class (union_class B (union_class C empty_class)) (union_class A empty_class) → x ∈ union_class A (union_class B C)" (by taut e u1 u2 u3 u4 v1 v2))
				(ax_mp tru (!! yk_sub x b))))

		(theorem F yp_left ((A B class)) #"A ⊆ union_class A B" (proof (u #"x ∈ union_class A B ↔ x ∈ A ∨ x ∈ B" in_union) (b #"T. → x ∈ A → x ∈ union_class A B" (by taut u)) (ax_mp tru (!! yk_sub x b))))
		(theorem F yp_right ((A B class)) #"B ⊆ union_class A B" (proof (u #"x ∈ union_class A B ↔ x ∈ A ∨ x ∈ B" in_union) (b #"T. → x ∈ B → x ∈ union_class A B" (by taut u)) (ax_mp tru (!! yk_sub x b))))
		(theorem F yp_4_types () #"is_set (sxd_from1 (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) mz)))))"
			(proof (yz_set_from1 (yz_set_cons ym_pair_set (yz_set_cons ym_pair_set (yz_set_cons ym_pair_set (yz_set_cons ym_pair_set (ax_mp pZeroNat yn_number))))))))
		(theorem F yp_set_assign () #"is_set bln_assign" `(ax_mp ,(bkM-nat 129) yn_number))
		(theorem F yp_set_assign_14 () #"is_set bln_assign_14" `(ax_mp ,(bkM-nat 130) yn_number))

		(theorem F yp_links ((P L class)) #"yw_links P L → yi_env P"
			(proof (d #"yw_links P L → (yi_env P ∧ yi_env L) ∧ ∀ b ∀ k (pr b k ∈ P → ∃ w (yb_bits u40 w ∧ pr b w ∈ L))" Lid) (by taut d)))

		# --The contract of `assign`
		(def F yp_assign_in () class #"union_class (yp_in bln_assign) (yp_in bln_assign_14)")
		(theorem F yp_assign_in_1 ((A M H class)) #"yp_at bln_assign A M H ∈ yp_assign_in"
			(proof
				(a #"yp_at bln_assign A M H ∈ yp_in bln_assign" yp_in_at)
				(b #"yp_in bln_assign ⊆ yp_assign_in" yp_left)
				(c #"yp_in bln_assign ⊆ yp_assign_in → yp_at bln_assign A M H ∈ yp_in bln_assign → yp_at bln_assign A M H ∈ yp_assign_in" (yp_sub ym_pair_set))
				(by taut a b c)))
		(theorem F yp_assign_in_2 ((A M H class)) #"yp_at bln_assign_14 A M H ∈ yp_assign_in"
			(proof
				(a #"yp_at bln_assign_14 A M H ∈ yp_in bln_assign_14" yp_in_at)
				(b #"yp_in bln_assign_14 ⊆ yp_assign_in" yp_right)
				(c #"yp_in bln_assign_14 ⊆ yp_assign_in → yp_at bln_assign_14 A M H ∈ yp_in bln_assign_14 → yp_at bln_assign_14 A M H ∈ yp_assign_in" (yp_sub ym_pair_set))
				(by taut a b c)))
		(theorem F yp_ends ((P L I E J X class) (hx #"is_set X")) #"X ∈ J → X ∈ yk_until P L I E J"
			(proof
				(a #"J ⊆ yk_until P L I E J" yk_until_end)
				(b #"J ⊆ yk_until P L I E J → X ∈ J → X ∈ yk_until P L I E J" (yp_sub hx))
				(by taut a b)))
		(theorem F yp_assign_tail ((D wff) (P L E J N H A X W V R B class) (bound n set) (has #"blb_has P") (l #"D → yw_links P L") (hn #"D → is_set N ∧ is_set H")
				(a #"D → ya_area N A blc_size_arena") (x #"D → yp_place A X") (w #"D → yb_bits u40 W ∧ yb_bits u40 V")
				(f #"D → ya_word N (pAdd A blf_assign_frame) u8 R") (t #"D → yw_target P L (sxd_from1 (sxd_cons (yb_bv u40) mz)) B R")
				(h #"D ∧ (yi_memory n ∧ (ya_same_but N n (union_class (ym_window X u10) empty_class) ∧ (ya_word n X u8 W ∧ ya_word n (pAdd X u8) u8 V))) → yp_at B (yp_1 A) n H ∈ J"))
			#"D → yp_at bln_assign_14 (yp_4 A X W V) N H ∈ yk_until P L yp_assign_in E J"
			(proof
				(b #"ya_area N A blc_size_arena ∧ yp_place A X → (yb_bits u40 A ∧ yb_bits u40 X) ∧ (ya_area N X u8 ∧ ya_area N (pAdd X u8) u8)" yp_place_area)
				(a1 #"yb_bits u40 A → yz_is (yp_4 A X W V) u1 u40 A" yp_4_1)
				(a2 #"yb_bits u40 X → yz_is (yp_4 A X W V) u2 u40 X" yp_4_2)
				(a3 #"yb_bits u40 W → yz_is (yp_4 A X W V) (Tb1 u1) u40 W" yp_4_3)
				(a4 #"yb_bits u40 V → yz_is (yp_4 A X W V) u4 u40 V" yp_4_4)
				(b1 #"D ∧ (yi_env (yp_4 A X W V) ∧ yi_memory N) → yz_is (yp_4 A X W V) u1 u40 A" (by taut a x b a1))
				(b2 #"D ∧ (yi_env (yp_4 A X W V) ∧ yi_memory N) → yz_is (yp_4 A X W V) u2 u40 X" (by taut a x b a2))
				(b3 #"D ∧ (yi_env (yp_4 A X W V) ∧ yi_memory N) → yz_is (yp_4 A X W V) (Tb1 u1) u40 W" (by taut w a3))
				(b4 #"D ∧ (yi_env (yp_4 A X W V) ∧ yi_memory N) → yz_is (yp_4 A X W V) u4 u40 V" (by taut w a4))
				(e #"yp_at B (yp_1 A) n H ∈ J → yp_at B (yp_1 A) n H ∈ yk_until P L yp_assign_in E J" (yp_ends ym_pair_set))
				(g #"(D ∧ (yi_env (yp_4 A X W V) ∧ yi_memory N)) ∧ (yi_memory n ∧ (ya_same_but N n (union_class (ym_window X u10) empty_class) ∧ (ya_word n X u8 W ∧ ya_word n (pAdd X u8) u8 V))) → yp_at B (yp_1 A) n H ∈ yk_until P L yp_assign_in E J" (by taut h e))
				(y #"D ∧ (yi_env (yp_4 A X W V) ∧ yi_memory N) → yi_body P L (yk_until P L yp_assign_in E J) E (yp_4 A X W V) blb_assign_14 N H"
					(!! yw_assign_14 n has anrl anrr b1 (yz_lift a) b2 b3 b4 (yz_lift x) (yz_lift f) (yz_lift t) g))
				(k #"yi_body P L (yk_until P L yp_assign_in E J) E (yp_4 A X W V) blb_assign_14 N H → yk_body P L (yk_until P L yp_assign_in E J) E (yp_4 A X W V) blb_assign_14 N H" yk_of_safe)
				(p #"blb_has P → pr bln_assign_14 (pr (sxd_from1 (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) mz))))) blb_assign_14) ∈ P" blb_at_assign_14)
				(i #"yp_at bln_assign_14 (yp_4 A X W V) N H ∈ yp_assign_in" yp_assign_in_2)
				(u #"is_set N ∧ is_set H → ((yi_env P ∧ pr bln_assign_14 (pr (sxd_from1 (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) mz))))) blb_assign_14) ∈ P) ∧ yp_at bln_assign_14 (yp_4 A X W V) N H ∈ yp_assign_in) ∧ (yi_env (yp_4 A X W V) ∧ yi_memory N → yk_body P L (yk_until P L yp_assign_in E J) E (yp_4 A X W V) blb_assign_14 N H) → yp_at bln_assign_14 (yp_4 A X W V) N H ∈ yk_until P L yp_assign_in E J"
					(yk_until_block yp_set_assign_14 yp_4_set yp_4_types ym_pair_set))
				(e1 #"yw_links P L → yi_env P" yp_links)
				(by taut has l hn y k p i u e1)))
		# the second block behind an entry of `changes`, which the first one wrote at C
		(theorem F yp_assign_open ((D wff) (P L E J M H A X W V C R B class) (n set) (bound v set) (has #"blb_has P") (l #"D → yw_links P L") (hm #"D → is_set M ∧ is_set H")
				(a #"D → ya_area M A blc_size_arena") (x #"D → yp_place A X") (w #"D → yb_bits u40 W ∧ yb_bits u40 V")
				(f #"D → ya_word M (pAdd A blf_assign_frame) u8 R") (t #"D → yw_target P L (sxd_from1 (sxd_cons (yb_bv u40) mz)) B R")
				(o #"D → ya_apart C (Tb0 (Tb0 (Tb0 (Tb1 u1)))) A blc_size_arena")
				(s #"D → ya_same_but M n (union_class (ym_window (pAdd A blf_change) u8) (union_class (ym_window C (Tb0 (Tb0 (Tb0 (Tb1 u1))))) empty_class))")
				(z #"D → ya_word n C u8 X ∧ (ya_word n (pAdd C u8) u8 (yw_get M X) ∧ (ya_word n (pAdd C u10) u8 (yw_get M (pAdd X u8)) ∧ ya_word n (pAdd A blf_change) u8 (pAdd C (Tb0 (Tb0 (Tb0 (Tb1 u1)))))))")
				(h #"D → (yi_memory v ∧ (ya_word v X u8 W ∧ ya_word v (pAdd X u8) u8 V)) ∧ (ya_same_but M v (union_class (ym_window X u10) (union_class (ym_window (pAdd A blf_change) u8) (ym_window C (Tb0 (Tb0 (Tb0 (Tb1 u1))))))) ∧ yp_noted M v A X C) → yp_at B (yp_1 A) v H ∈ J"))
			#"D → yp_at bln_assign_14 (yp_4 A X W V) n H ∈ yk_until P L yp_assign_in E J"
			(proof
				(b #"ya_area M A blc_size_arena → pNat A" yp_base)
				(c1 #"pNat A → ya_apart (pAdd A blf_change) u8 (pAdd A blf_assign_frame) u8" yp_change_frame)
				(q1 #"D → ya_apart (pAdd A blf_change) u8 (pAdd A blf_assign_frame) u8" (by taut a b c1))
				(q2 #"D → ya_apart C (Tb0 (Tb0 (Tb0 (Tb1 u1)))) (pAdd A blf_assign_frame) u8" (Lsyl yp_entry_frame o))
				(f2 #"D → ya_word n (pAdd A blf_assign_frame) u8 R" (ya_word_same s (ya_out_and q1 (ya_out_and q2 ya_out_none)) f))
				(e0 #"D → yp_place A X ∧ ya_apart C (Tb0 (Tb0 (Tb0 (Tb1 u1)))) A blc_size_arena" (iand x o))
				(m1 #"D ∧ (yi_memory v ∧ (ya_same_but n v (union_class (ym_window X u10) empty_class) ∧ (ya_word v X u8 W ∧ ya_word v (pAdd X u8) u8 V))) → ya_same_but n v (union_class (ym_window X u10) empty_class)" (yz_left anrr))
				(z1 #"D ∧ (yi_memory v ∧ (ya_same_but n v (union_class (ym_window X u10) empty_class) ∧ (ya_word v X u8 W ∧ ya_word v (pAdd X u8) u8 V))) → ya_word v C u8 X"
					(ya_word_same m1 (ya_out_and (yz_lift (Lsyl yp_place_entry_0 e0)) ya_out_none) (yz_lift (yz_left z))))
				(z2 #"D ∧ (yi_memory v ∧ (ya_same_but n v (union_class (ym_window X u10) empty_class) ∧ (ya_word v X u8 W ∧ ya_word v (pAdd X u8) u8 V))) → ya_word v (pAdd C u8) u8 (yw_get M X)"
					(ya_word_same m1 (ya_out_and (yz_lift (Lsyl yp_place_entry_8 e0)) ya_out_none) (yz_lift (yz_left (yz_right z)))))
				(z3 #"D ∧ (yi_memory v ∧ (ya_same_but n v (union_class (ym_window X u10) empty_class) ∧ (ya_word v X u8 W ∧ ya_word v (pAdd X u8) u8 V))) → ya_word v (pAdd C u10) u8 (yw_get M (pAdd X u8))"
					(ya_word_same m1 (ya_out_and (yz_lift (Lsyl yp_place_entry_16 e0)) ya_out_none) (yz_lift (yz_left (yz_right (yz_right z))))))
				(z4 #"D ∧ (yi_memory v ∧ (ya_same_but n v (union_class (ym_window X u10) empty_class) ∧ (ya_word v X u8 W ∧ ya_word v (pAdd X u8) u8 V))) → ya_word v (pAdd A blf_change) u8 (pAdd C (Tb0 (Tb0 (Tb0 (Tb1 u1)))))"
					(ya_word_same m1 (ya_out_and (yz_lift (Lsyl yp_place_change x)) ya_out_none) (yz_lift (yz_right (yz_right (yz_right z))))))
				(m2 #"D ∧ (yi_memory v ∧ (ya_same_but n v (union_class (ym_window X u10) empty_class) ∧ (ya_word v X u8 W ∧ ya_word v (pAdd X u8) u8 V))) → ya_same_but M v (union_class (ym_window X u10) (union_class (ym_window (pAdd A blf_change) u8) (ym_window C (Tb0 (Tb0 (Tb0 (Tb1 u1)))))))"
					(ya_same_wider (yz_always yp_windows) (ya_same_first (yz_lift s) m1)))
				(g #"D ∧ (yi_memory v ∧ (ya_same_but n v (union_class (ym_window X u10) empty_class) ∧ (ya_word v X u8 W ∧ ya_word v (pAdd X u8) u8 V))) → yp_at B (yp_1 A) v H ∈ J" (by taut z1 z2 z3 z4 m2 h (yp_noted M v A X C)))
				(!! yp_assign_tail v has l (iand (yz_always set_is_set) (yz_right hm)) (ya_area_same s a) x w f2 t g)))
		(theorem F pub yp_assign ((D wff) (P L E J M H A X W V B class) (bound n set) (has #"blb_has P") (l #"D → yw_links P L") (hm #"D → is_set M ∧ is_set H")
				(c #"D → yp_assign_can M A X W V") (r #"D → yp_returns P L M A blf_assign_frame B") (h #"D ∧ yp_assigned M n A X W V → yp_at B (yp_1 A) n H ∈ J"))
			#"D → yp_at bln_assign (yp_4 A X W V) M H ∈ yk_until P L yp_assign_in E J"
			(proof
				(b #"ya_area M A blc_size_arena ∧ yp_place A X → (yb_bits u40 A ∧ yb_bits u40 X) ∧ (ya_area M X u8 ∧ ya_area M (pAdd X u8) u8)" yp_place_area)
				(a0 #"D ∧ (yi_env (yp_4 A X W V) ∧ yi_memory M) → ya_area M A blc_size_arena" (by taut c (yp_assign_can M A X W V)))
				(x0 #"D ∧ (yi_env (yp_4 A X W V) ∧ yi_memory M) → yp_place A X" (by taut c (yp_assign_can M A X W V)))
				(m0 #"D ∧ (yi_env (yp_4 A X W V) ∧ yi_memory M) → yi_memory M" anrr)
				(w0 #"D → yb_bits u40 W ∧ yb_bits u40 V" (by taut c (yp_assign_can M A X W V)))
				(a1 #"yb_bits u40 A → yz_is (yp_4 A X W V) u1 u40 A" yp_4_1)
				(a2 #"yb_bits u40 X → yz_is (yp_4 A X W V) u2 u40 X" yp_4_2)
				(a3 #"yb_bits u40 W → yz_is (yp_4 A X W V) (Tb1 u1) u40 W" yp_4_3)
				(a4 #"yb_bits u40 V → yz_is (yp_4 A X W V) u4 u40 V" yp_4_4)
				(b1 #"D ∧ (yi_env (yp_4 A X W V) ∧ yi_memory M) → yz_is (yp_4 A X W V) u1 u40 A" (by taut a0 x0 b a1))
				(b2 #"D ∧ (yi_env (yp_4 A X W V) ∧ yi_memory M) → yz_is (yp_4 A X W V) u2 u40 X" (by taut a0 x0 b a2))
				(b3 #"D ∧ (yi_env (yp_4 A X W V) ∧ yi_memory M) → yz_is (yp_4 A X W V) (Tb1 u1) u40 W" (by taut w0 a3))
				(b4 #"D ∧ (yi_env (yp_4 A X W V) ∧ yi_memory M) → yz_is (yp_4 A X W V) u4 u40 V" (by taut w0 a4))
				(r1 #"D ∧ (yi_env (yp_4 A X W V) ∧ yi_memory M) → ya_area M X u8" (by taut a0 x0 b))
				(r2 #"D ∧ (yi_env (yp_4 A X W V) ∧ yi_memory M) → ya_area M (pAdd X u8) u8" (by taut a0 x0 b))
				(w1 #"D ∧ (yi_env (yp_4 A X W V) ∧ yi_memory M) → ya_word M (pAdd A blf_open) u8 (yp_field M A blf_open)" (yz_get m0 (Lsyl yp_area_open a0)))
				(w2 #"D ∧ (yi_env (yp_4 A X W V) ∧ yi_memory M) → ya_word M (pAdd A blf_opens) u8 (yp_field M A blf_opens)" (yz_get m0 (Lsyl yp_area_opens a0)))
				(w3 #"D ∧ (yi_env (yp_4 A X W V) ∧ yi_memory M) → ya_word M (pAdd A blf_change) u8 (yp_field M A blf_change)" (yz_get m0 (Lsyl yp_area_change a0)))
				(w4 #"D ∧ (yi_env (yp_4 A X W V) ∧ yi_memory M) → ya_word M (pAdd A blf_assign_frame) u8 (yp_field M A blf_assign_frame)" (yz_get m0 (Lsyl yp_area_assign_frame a0)))
				(w5 #"D ∧ (yi_env (yp_4 A X W V) ∧ yi_memory M) → ya_word M X u8 (yw_get M X)" (yz_get m0 r1))
				(w6 #"D ∧ (yi_env (yp_4 A X W V) ∧ yi_memory M) → ya_word M (pAdd X u8) u8 (yw_get M (pAdd X u8))" (yz_get m0 r2))
				# no arm is open
				(s1 #"(((D ∧ (yi_env (yp_4 A X W V) ∧ yi_memory M)) ∧ yp_field M A blf_open = yp_field M A blf_opens) ∧ (yi_memory n ∧ (ya_same_but M n (union_class (ym_window X u10) empty_class) ∧ (ya_word n X u8 W ∧ ya_word n (pAdd X u8) u8 V)))) → ya_same_but M n (ym_window X u10)" (ya_same_wider (yz_always yp_only) (yz_left anrr)))
				(g1 #"((D ∧ (yi_env (yp_4 A X W V) ∧ yi_memory M)) ∧ yp_field M A blf_open = yp_field M A blf_opens) ∧ (yi_memory n ∧ (ya_same_but M n (union_class (ym_window X u10) empty_class) ∧ (ya_word n X u8 W ∧ ya_word n (pAdd X u8) u8 V))) → yp_at B (yp_1 A) n H ∈ J"
					(by taut s1 h (yp_assigned M n A X W V) (yp_open M A)))
				(to1 #"(D ∧ (yi_env (yp_4 A X W V) ∧ yi_memory M)) ∧ yp_field M A blf_open = yp_field M A blf_opens → yp_at bln_assign_14 (yp_4 A X W V) M H ∈ yk_until P L yp_assign_in E J"
					(!! yp_assign_tail n has (yz_lift (yz_lift l)) (yz_lift (yz_lift hm)) (yz_lift a0) (yz_lift x0) (yz_lift (yz_lift w0)) (yz_lift w4) (yz_lift (yz_lift r)) g1))
				# one is
				(o1 #"(D ∧ (yi_env (yp_4 A X W V) ∧ yi_memory M)) ∧ ¬ yp_field M A blf_open = yp_field M A blf_opens → ya_area M (yp_field M A blf_change) (Tb0 (Tb0 (Tb0 (Tb1 u1))))" (by taut c (yp_assign_can M A X W V) (yp_open M A)))
				(o2 #"(D ∧ (yi_env (yp_4 A X W V) ∧ yi_memory M)) ∧ ¬ yp_field M A blf_open = yp_field M A blf_opens → ya_apart (yp_field M A blf_change) (Tb0 (Tb0 (Tb0 (Tb1 u1)))) A blc_size_arena" (by taut c (yp_assign_can M A X W V) (yp_open M A)))
				(h1 #"D → yp_assigned M n A X W V → yp_at B (yp_1 A) n H ∈ J" (exp h))
				(h2 #"D → ∀ n (yp_assigned M n A X W V → yp_at B (yp_1 A) n H ∈ J)" (!! iald n h1))
				(h3 #"D → yp_assigned M v A X W V → yp_at B (yp_1 A) v H ∈ J" (by inst h2 v))
				(h4 #"((D ∧ (yi_env (yp_4 A X W V) ∧ yi_memory M)) ∧ ¬ yp_field M A blf_open = yp_field M A blf_opens) ∧ (yi_memory n ∧ (ya_same_but M n (union_class (ym_window (pAdd A blf_change) u8) (union_class (ym_window (yp_field M A blf_change) (Tb0 (Tb0 (Tb0 (Tb1 u1))))) empty_class)) ∧ (ya_word n (yp_field M A blf_change) u8 X ∧ (ya_word n (pAdd (yp_field M A blf_change) u8) u8 (yw_get M X) ∧ (ya_word n (pAdd (yp_field M A blf_change) u10) u8 (yw_get M (pAdd X u8)) ∧ ya_word n (pAdd A blf_change) u8 (pAdd (yp_field M A blf_change) (Tb0 (Tb0 (Tb0 (Tb1 u1)))))))))) → (yi_memory v ∧ (ya_word v X u8 W ∧ ya_word v (pAdd X u8) u8 V)) ∧ (ya_same_but M v (union_class (ym_window X u10) (union_class (ym_window (pAdd A blf_change) u8) (ym_window (yp_field M A blf_change) (Tb0 (Tb0 (Tb0 (Tb1 u1))))))) ∧ yp_noted M v A X (yp_field M A blf_change)) → yp_at B (yp_1 A) v H ∈ J"
					(by taut h3 (yp_assigned M v A X W V) (yp_open M A)))
				(to2 #"((D ∧ (yi_env (yp_4 A X W V) ∧ yi_memory M)) ∧ ¬ yp_field M A blf_open = yp_field M A blf_opens) ∧ (yi_memory n ∧ (ya_same_but M n (union_class (ym_window (pAdd A blf_change) u8) (union_class (ym_window (yp_field M A blf_change) (Tb0 (Tb0 (Tb0 (Tb1 u1))))) empty_class)) ∧ (ya_word n (yp_field M A blf_change) u8 X ∧ (ya_word n (pAdd (yp_field M A blf_change) u8) u8 (yw_get M X) ∧ (ya_word n (pAdd (yp_field M A blf_change) u10) u8 (yw_get M (pAdd X u8)) ∧ ya_word n (pAdd A blf_change) u8 (pAdd (yp_field M A blf_change) (Tb0 (Tb0 (Tb0 (Tb1 u1)))))))))) → yp_at bln_assign_14 (yp_4 A X W V) n H ∈ yk_until P L yp_assign_in E J"
					(!! yp_assign_open v has (yz_lift (yz_lift (yz_lift l))) (yz_lift (yz_lift (yz_lift hm))) (yz_lift (yz_lift a0)) (yz_lift (yz_lift x0)) (yz_lift (yz_lift (yz_lift w0))) (yz_lift (yz_lift w4)) (yz_lift (yz_lift (yz_lift r))) (yz_lift o2) (yz_left anrr) (yz_right anrr) h4))
				(y #"D ∧ (yi_env (yp_4 A X W V) ∧ yi_memory M) → yi_body P L (yk_until P L yp_assign_in E J) E (yp_4 A X W V) blb_assign M H"
					(!! yw_assign n has anrl anrr b1 a0 b2 b3 b4 x0 w1 w2 to1 (yz_lift w3) o1 (yz_lift w5) o2 (yz_lift w6) to2))
				(k #"yi_body P L (yk_until P L yp_assign_in E J) E (yp_4 A X W V) blb_assign M H → yk_body P L (yk_until P L yp_assign_in E J) E (yp_4 A X W V) blb_assign M H" yk_of_safe)
				(p #"blb_has P → pr bln_assign (pr (sxd_from1 (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) mz))))) blb_assign) ∈ P" blb_at_assign)
				(i #"yp_at bln_assign (yp_4 A X W V) M H ∈ yp_assign_in" yp_assign_in_1)
				(u #"is_set M ∧ is_set H → ((yi_env P ∧ pr bln_assign (pr (sxd_from1 (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) mz))))) blb_assign) ∈ P) ∧ yp_at bln_assign (yp_4 A X W V) M H ∈ yp_assign_in) ∧ (yi_env (yp_4 A X W V) ∧ yi_memory M → yk_body P L (yk_until P L yp_assign_in E J) E (yp_4 A X W V) blb_assign M H) → yp_at bln_assign (yp_4 A X W V) M H ∈ yk_until P L yp_assign_in E J"
					(yk_until_block yp_set_assign yp_4_set yp_4_types ym_pair_set))
				(e1 #"yw_links P L → yi_env P" yp_links)
				(by taut has l hm y k p i u e1)))
		))
