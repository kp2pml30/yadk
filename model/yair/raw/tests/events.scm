(define-library (model yair raw tests events)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model amd64 mem sem) bkM-nat bkM-suc bkM-lt bkM-mul)
		(prefix (only (model yair raw tests raw) F) model/yair/raw/tests/raw:)
		(prefix (only (model memory exec finite_graph) F) model/memory/exec/finite_graph:)
		(prefix (only (model memory single raw) F) model/memory/single/raw:))
	(export F event-puts field-of put-sets succ-set)
	(begin
		(define F (unit "model/yair/raw/tests/events"))
		(import-unit F model/yair/raw/tests/raw:F)
		(import-unit F model/memory/exec/finite_graph:F)
		(import-unit F model/memory/single/raw:F)
		(def F pub raw_graph () class
			#"put_mo (put_rf (put_po (put_po (put_po (put_event (put_event (put_event empty_class mz tid_init kind_write (ym_octet u8) ord_na mz) u1 u1 kind_write (ym_octet u8) ord_na u1) u2 u1 kind_read (ym_octet u8) ord_na u1) mz u1) mz u2) u1 u2) u1 u2) mz u1")
		# From `v = A → .. → Q` for each (v . PROOF), PROOF of `is_set A`, a proof of Q
		(define (put-sets vs p) (fold (λ (p v) `(ax_mp ,(cdr v) (!! eex ,(car v) ,p))) p vs))
		# --The fields of the graph
		(theorem F rg_adjoin ((C D X class) (h #"C = D")) #"adjoin_class C X = adjoin_class D X"
			(proof
				(c #"C = D → adjoin_class C X = adjoin_class D X" (by congr))
				(ax_mp h c)))
		(theorem F rg_zero_ne ((A class) (h #"pNat A")) #"¬ mz = ms A"
			(proof
				(a #"pNat A → ¬ ms A = mz" pPeano1)
				(b #"mz = ms A → ms A = mz" Teqcom)
				(by taut h a b)))
		(theorem F rg_succ_ne ((A B class) (ha #"pNat A") (hb #"pNat B") (n #"¬ A = B")) #"¬ ms A = ms B"
			(proof
				(a #"pNat A → pNat B → (ms A = ms B ↔ A = B)" pPeano2)
				(by taut ha hb n a)))
		(theorem F rg_ne10 () #"¬ u1 = mz" (proof (by lia)))
		(theorem F rg_ne20 () #"¬ u2 = mz" (proof (by lia)))
		(theorem F rg_ne21 () #"¬ u2 = u1" (proof (by lia)))
		(define (succ-nat n) (if (= n 0) 'pZeroNat `(ax_mp ,(succ-nat (- n 1)) pSuccNat)))
		(define (succ-set n) `(raw_nat_set ,(succ-nat n)))
		(define (succ-ne n m)
			(cond ((= n 0) `(rg_zero_ne ,(succ-nat (- m 1)))) ((= m 0) `(ax_mp ,(succ-nat (- n 1)) pPeano1))
				(else `(rg_succ_ne,(succ-nat (- n 1)) ,(succ-nat (- m 1)) ,(succ-ne (- n 1) (- m 1))))))
		# The members put into a graph, the last one first: the field, and a proof that the member is a set
		(define (event-puts set) (append (map (λ (n) (cons n 'ym_pair_set)) '(10 5 4 3 2 1)) `((0 . ,set))))
		(define graph-puts
			(append (map (λ (n) (cons n 'ym_pair_set)) '(8 7 6 6 6)) (append (event-puts 'raw_set2) (append (event-puts 'raw_set1) (event-puts 'raw_set0)))))
		# A proof of `field G M = ..`, the members put into the field M
		(define (field-of m puts)
			(if (null? puts) 'field_empty
				(lets ((n (caar puts)) (set (cdar puts)) (rest (field-of m (cdr puts))))
					(if (= m n) `(Teqtr (put_field_same ,(succ-set m) ,set) (rg_adjoin ,rest))
						`(Teqtr (put_field_other ,(succ-set n) ,(succ-set m) ,set ,(succ-ne n m)) ,rest)))))
		(def F local rg_three () class #"adjoin_class (adjoin_class (adjoin_class empty_class mz) u1) u2")
		(def F local rg_table ((A B C class)) class #"adjoin_class (adjoin_class (adjoin_class empty_class (pair mz A)) (pair u1 B)) (pair u2 C)")
		(theorem F rg_E () #"ex_E raw_graph = rg_three" (field-of 0 graph-puts))
		(theorem F rg_tids () #"ex_tids raw_graph = rg_table tid_init u1 u1" (field-of 1 graph-puts))
		(theorem F rg_kinds () #"ex_kinds raw_graph = rg_table kind_write kind_write kind_read" (field-of 2 graph-puts))
		(theorem F rg_locs () #"ex_locs raw_graph = rg_table (ym_octet u8) (ym_octet u8) (ym_octet u8)" (field-of 3 graph-puts))
		(theorem F rg_ords () #"ex_ords raw_graph = rg_table ord_na ord_na ord_na" (field-of 4 graph-puts))
		(theorem F rg_vals () #"ex_vals raw_graph = rg_table mz u1 u1" (field-of 5 graph-puts))
		(theorem F rg_po () #"ex_po raw_graph = adjoin_class (adjoin_class (adjoin_class empty_class (pair mz u1)) (pair mz u2)) (pair u1 u2)" (field-of 6 graph-puts))
		(theorem F rg_rf () #"ex_rf raw_graph = adjoin_class empty_class (pair u1 u2)" (field-of 7 graph-puts))
		(theorem F rg_mo () #"ex_mo raw_graph = adjoin_class empty_class (pair mz u1)" (field-of 8 graph-puts))
		(theorem F rg_rmw () #"ex_rmw raw_graph = empty_class" (field-of 9 graph-puts))
		(theorem F rg_excls () #"ex_excls raw_graph = rg_table excl_no excl_no excl_no" (field-of 10 graph-puts))
		(theorem F rg_data () #"imm_data raw_graph = empty_class" (field-of 11 graph-puts))
		(theorem F rg_addr () #"imm_addr raw_graph = empty_class" (field-of 12 graph-puts))
		(theorem F rg_ctrl () #"imm_ctrl raw_graph = empty_class" (field-of 13 graph-puts))
		(theorem F rg_casdep () #"imm_casdep raw_graph = empty_class" (field-of 14 graph-puts))
		(theorem F rg_Wstrong () #"imm_Wstrong raw_graph = empty_class" (field-of 15 graph-puts))
		# --The labels
		(theorem F rg_new1 () #"¬ u1 ∈ adjoin_class empty_class mz"
			(proof
				(m #"u1 ∈ adjoin_class empty_class mz ↔ u1 ∈ empty_class ∨ u1 = mz" (raw_in_adjoin raw_set1))
				(n #"¬ u1 ∈ empty_class" not_in_empty)
				(e #"¬ u1 = mz" rg_ne10)
				(by taut m n e)))
		(theorem F rg_new2 () #"¬ u2 ∈ adjoin_class (adjoin_class empty_class mz) u1"
			(proof
				(m #"u2 ∈ adjoin_class (adjoin_class empty_class mz) u1 ↔ u2 ∈ adjoin_class empty_class mz ∨ u2 = u1" (raw_in_adjoin raw_set2))
				(m2 #"u2 ∈ adjoin_class empty_class mz ↔ u2 ∈ empty_class ∨ u2 = mz" (raw_in_adjoin raw_set2))
				(n #"¬ u2 ∈ empty_class" not_in_empty)
				(e #"¬ u2 = mz" rg_ne20)
				(e2 #"¬ u2 = u1" rg_ne21)
				(by taut m m2 n e e2)))
		(theorem F rg_table_ok ((A B C class) (ha #"is_set A") (hb #"is_set B") (hc #"is_set C"))
			#"function_on rg_three (rg_table A B C) ∧ domain_in rg_three (rg_table A B C)"
			'(label_put raw_set2 hc rg_new2 (label_put raw_set1 hb rg_new1 (label_put raw_set0 ha not_in_empty label_empty))))
		(theorem F rg_table0 ((A B C class) (ha #"is_set A") (hb #"is_set B") (hc #"is_set C")) #"value_defined (rg_table A B C) mz ∧ value (rg_table A B C) mz = A"
			'(label_put_other raw_set2 raw_set0 hc rg_ne20 (label_put_other raw_set1 raw_set0 hb rg_ne10 (label_put_same raw_set0 ha not_in_empty label_empty))))
		(theorem F rg_table1 ((A B C class) (ha #"is_set A") (hb #"is_set B") (hc #"is_set C")) #"value_defined (rg_table A B C) u1 ∧ value (rg_table A B C) u1 = B"
			'(label_put_other raw_set2 raw_set1 hc rg_ne21 (label_put_same raw_set1 hb rg_new1 (label_put raw_set0 ha not_in_empty label_empty))))
		(theorem F rg_table2 ((A B C class) (ha #"is_set A") (hb #"is_set B") (hc #"is_set C")) #"value_defined (rg_table A B C) u2 ∧ value (rg_table A B C) u2 = C"
			'(label_put_same raw_set2 hc rg_new2 (label_put raw_set1 hb rg_new1 (label_put raw_set0 ha not_in_empty label_empty))))
		(theorem F rg_value ((D H A V class) (e #"D = H") (v #"value_defined H A ∧ value H A = V")) #"value D A = V"
			(proof
				(c #"D = H → value D A = value H A" (by congr))
				(t #"value D A = value H A → value H A = V → value D A = V" Teqtr)
				(by taut e v c t)))
		(theorem F rg_label ((D H class) (e #"D = H") (h #"function_on rg_three H ∧ domain_in rg_three H")) #"label_on raw_graph D"
			(proof
				(q #"ex_E raw_graph = rg_three" rg_E)
				(c1 #"ex_E raw_graph = rg_three ∧ D = H → (function_on (ex_E raw_graph) D ↔ function_on rg_three H)" (by congr))
				(c2 #"ex_E raw_graph = rg_three ∧ D = H → (domain_in (ex_E raw_graph) D ↔ domain_in rg_three H)" (by congr))
				(by taut e h q c1 c2 (label_on raw_graph D))))
		(theorem F rg_oct_set () #"is_set (ym_octet u8)" (proof (s #"is_set (pair mz u8)" ym_pair_set) s))
		(theorem F rg_labels () #"wf_labels raw_graph"
			(proof
				(a #"label_on raw_graph (ex_tids raw_graph)" (rg_label rg_tids (rg_table_ok raw_set0 raw_set1 raw_set1)))
				(b #"label_on raw_graph (ex_kinds raw_graph)" (rg_label rg_kinds (rg_table_ok ym_write_set ym_write_set ym_read_set)))
				(c #"label_on raw_graph (ex_locs raw_graph)" (rg_label rg_locs (rg_table_ok rg_oct_set rg_oct_set rg_oct_set)))
				(d #"label_on raw_graph (ex_ords raw_graph)" (rg_label rg_ords (rg_table_ok raw_set0 raw_set0 raw_set0)))
				(e #"label_on raw_graph (ex_vals raw_graph)" (rg_label rg_vals (rg_table_ok raw_set0 raw_set1 raw_set1)))
				(f #"label_on raw_graph (ex_excls raw_graph)" (rg_label rg_excls (rg_table_ok raw_set0 raw_set0 raw_set0)))
				(by taut a b c d e f (wf_labels raw_graph))))
		(def F local rg_event ((X T K V class)) wff
			#"(ex_tid raw_graph X = T ∧ ex_kind raw_graph X = K) ∧ (ex_loc raw_graph X = ym_octet u8 ∧ ex_ord raw_graph X = ord_na) ∧ (ex_val raw_graph X = V ∧ ex_excl raw_graph X = excl_no)")
		(define (event-at t)
			(define (at field . sets) `(rg_value ,field (,t . ,sets)))
			`(iani (iani (iani ,(at 'rg_tids 'raw_set0 'raw_set1 'raw_set1) ,(at 'rg_kinds 'ym_write_set 'ym_write_set 'ym_read_set))
				(iani ,(at 'rg_locs 'rg_oct_set 'rg_oct_set 'rg_oct_set) ,(at 'rg_ords 'raw_set0 'raw_set0 'raw_set0)))
				(iani ,(at 'rg_vals 'raw_set0 'raw_set1 'raw_set1) ,(at 'rg_excls 'raw_set0 'raw_set0 'raw_set0))))
		(theorem F rg_event0 () #"rg_event mz tid_init kind_write mz" (event-at 'rg_table0))
		(theorem F rg_event1 () #"rg_event u1 u1 kind_write u1" (event-at 'rg_table1))
		(theorem F rg_event2 () #"rg_event u2 u1 kind_read u1" (event-at 'rg_table2))
		(theorem F rg_event_at ((A T K V class) (x set) (h #"rg_event A T K V")) #"x = A → rg_event x T K V"
			(proof
				(c #"x = A → (rg_event x T K V ↔ rg_event A T K V)" (by congr))
				(by taut c h)))
		(theorem F rg_is ((x set)) #"(x = mz → rg_event x tid_init kind_write mz) ∧ (x = u1 → rg_event x u1 kind_write u1) ∧ (x = u2 → rg_event x u1 kind_read u1)"
			'(iani (iani (rg_event_at rg_event0) (rg_event_at rg_event1)) (rg_event_at rg_event2)))
		# --The events, by their numbers
		(theorem F rg_in_E ((x set)) #"x ∈ ex_E raw_graph ↔ x = mz ∨ x = u1 ∨ x = u2"
			(proof
				(q #"ex_E raw_graph = rg_three" rg_E)
				(c #"ex_E raw_graph = rg_three → (x ∈ ex_E raw_graph ↔ x ∈ rg_three)" (by congr))
				(a #"x ∈ rg_three ↔ x ∈ adjoin_class (adjoin_class empty_class mz) u1 ∨ x = u2" in_adjoin)
				(b #"x ∈ adjoin_class (adjoin_class empty_class mz) u1 ↔ x ∈ adjoin_class empty_class mz ∨ x = u1" in_adjoin)
				(d #"x ∈ adjoin_class empty_class mz ↔ x ∈ empty_class ∨ x = mz" in_adjoin)
				(n #"¬ x ∈ empty_class" in_empty)
				(by taut q c a b d n)))
		(theorem F rg_differ ((A B class) (x set) (h #"¬ A = B")) #"x = A → ¬ x = B"
			(proof
				(t #"x = A → x = B → A = B" Teqtr3)
				(by taut t h)))
		(theorem F rg_numbers ((x set)) #"(x = mz → ¬ x = u1) ∧ (x = mz → ¬ x = u2) ∧ (x = u1 → ¬ x = u2)"
			'(iani (iani (rg_differ raw_ne01) (rg_differ raw_ne02)) (rg_differ raw_ne12)))
		(theorem F rg_in_init ((x set)) #"x ∈ ex_init raw_graph ↔ x = mz"
			(proof
				(m #"x ∈ ex_init raw_graph ↔ x ∈ ex_E raw_graph ∧ ex_tid raw_graph x = tid_init" in_ex_init)
				(e #"x ∈ ex_E raw_graph ↔ x = mz ∨ x = u1 ∨ x = u2" rg_in_E)
				(i #"(x = mz → rg_event x tid_init kind_write mz) ∧ (x = u1 → rg_event x u1 kind_write u1) ∧ (x = u2 → rg_event x u1 kind_read u1)" rg_is)
				(t #"ex_tid raw_graph x = u1 → ex_tid raw_graph x = tid_init → u1 = tid_init" Teqtr3)
				(n #"¬ u1 = tid_init" rg_ne10)
				(by taut m e i t n (rg_event x tid_init kind_write mz) (rg_event x u1 kind_write u1) (rg_event x u1 kind_read u1))))
		(theorem F rg_in_kinds ((x set)) #"(x ∈ ex_W raw_graph ↔ x = mz ∨ x = u1) ∧ (x ∈ ex_R raw_graph ↔ x = u2) ∧ ¬ x ∈ ex_F raw_graph"
			(proof
				(w #"x ∈ ex_W raw_graph ↔ x ∈ ex_E raw_graph ∧ ex_kind raw_graph x = kind_write" in_ex_W)
				(r #"x ∈ ex_R raw_graph ↔ x ∈ ex_E raw_graph ∧ ex_kind raw_graph x = kind_read" in_ex_R)
				(f #"x ∈ ex_F raw_graph ↔ x ∈ ex_E raw_graph ∧ ex_kind raw_graph x = kind_fence" in_ex_F)
				(e #"x ∈ ex_E raw_graph ↔ x = mz ∨ x = u1 ∨ x = u2" rg_in_E)
				(i #"(x = mz → rg_event x tid_init kind_write mz) ∧ (x = u1 → rg_event x u1 kind_write u1) ∧ (x = u2 → rg_event x u1 kind_read u1)" rg_is)
				(t1 #"ex_kind raw_graph x = kind_read → ex_kind raw_graph x = kind_write → kind_read = kind_write" Teqtr3)
				(t2 #"ex_kind raw_graph x = kind_read → ex_kind raw_graph x = kind_fence → kind_read = kind_fence" Teqtr3)
				(t3 #"ex_kind raw_graph x = kind_write → ex_kind raw_graph x = kind_fence → kind_write = kind_fence" Teqtr3)
				(k #"¬ kind_read = kind_write ∧ ¬ kind_read = kind_fence ∧ ¬ kind_write = kind_fence" kinds_differ)
				(n #"(x = mz → ¬ x = u1) ∧ (x = mz → ¬ x = u2) ∧ (x = u1 → ¬ x = u2)" rg_numbers)
				(by taut w r f e i t1 t2 t3 k n (rg_event x tid_init kind_write mz) (rg_event x u1 kind_write u1) (rg_event x u1 kind_read u1))))
		(theorem F rg_same_loc ((x y set)) #"x ∈ ex_E raw_graph ∧ y ∈ ex_E raw_graph → ex_loc raw_graph x = ex_loc raw_graph y"
			(proof
				(ex #"x ∈ ex_E raw_graph ↔ x = mz ∨ x = u1 ∨ x = u2" rg_in_E)
				(ey #"y ∈ ex_E raw_graph ↔ y = mz ∨ y = u1 ∨ y = u2" rg_in_E)
				(ix #"(x = mz → rg_event x tid_init kind_write mz) ∧ (x = u1 → rg_event x u1 kind_write u1) ∧ (x = u2 → rg_event x u1 kind_read u1)" rg_is)
				(iy #"(y = mz → rg_event y tid_init kind_write mz) ∧ (y = u1 → rg_event y u1 kind_write u1) ∧ (y = u2 → rg_event y u1 kind_read u1)" rg_is)
				(lx #"x ∈ ex_E raw_graph → ex_loc raw_graph x = ym_octet u8" (by taut ex ix (rg_event x tid_init kind_write mz) (rg_event x u1 kind_write u1) (rg_event x u1 kind_read u1)))
				(ly #"y ∈ ex_E raw_graph → ex_loc raw_graph y = ym_octet u8" (by taut ey iy (rg_event y tid_init kind_write mz) (rg_event y u1 kind_write u1) (rg_event y u1 kind_read u1)))
				(t #"ex_loc raw_graph x = ym_octet u8 → ex_loc raw_graph y = ym_octet u8 → ex_loc raw_graph x = ex_loc raw_graph y" (exp (mEqTrd anl (opsSym anr))))
				(by taut lx ly t)))
		(theorem F rg_related ((R S class) (a b set) (e #"R = S")) #"related R a b ↔ related S a b"
			(proof
				(c #"R = S → (related R a b ↔ related S a b)" (by congr))
				(ax_mp e c)))
		(theorem F rg_none ((R class) (a b set) (e #"R = empty_class")) #"¬ related R a b"
			(proof
				(c #"related R a b ↔ related empty_class a b" (rg_related e))
				(d #"related empty_class a b ↔ pair a b ∈ empty_class" Lbiid)
				(n #"¬ pair a b ∈ empty_class" not_in_empty)
				(by taut c d n)))
		(theorem F rg_po_at ((a b set)) #"related (ex_po raw_graph) a b ↔ (a = mz ∧ b = u1) ∨ (a = mz ∧ b = u2) ∨ (a = u1 ∧ b = u2)"
			(proof
				(e #"related (ex_po raw_graph) a b ↔ related (adjoin_class (adjoin_class (adjoin_class empty_class (pair mz u1)) (pair mz u2)) (pair u1 u2)) a b" (rg_related rg_po))
				(c #"related (adjoin_class (adjoin_class (adjoin_class empty_class (pair mz u1)) (pair mz u2)) (pair u1 u2)) a b ↔ related (adjoin_class (adjoin_class empty_class (pair mz u1)) (pair mz u2)) a b ∨ (a = u1 ∧ b = u2)" (related_adjoin raw_set1 raw_set2))
				(d #"related (adjoin_class (adjoin_class empty_class (pair mz u1)) (pair mz u2)) a b ↔ related (adjoin_class empty_class (pair mz u1)) a b ∨ (a = mz ∧ b = u2)" (related_adjoin raw_set0 raw_set2))
				(f #"related (adjoin_class empty_class (pair mz u1)) a b ↔ related empty_class a b ∨ (a = mz ∧ b = u1)" (related_adjoin raw_set0 raw_set1))
				(n #"¬ related empty_class a b" (rg_none mEqId))
				(by taut e c d f n)))
		(theorem F rg_rf_at ((a b set)) #"related (ex_rf raw_graph) a b ↔ a = u1 ∧ b = u2"
			(proof
				(e #"related (ex_rf raw_graph) a b ↔ related (adjoin_class empty_class (pair u1 u2)) a b" (rg_related rg_rf))
				(f #"related (adjoin_class empty_class (pair u1 u2)) a b ↔ related empty_class a b ∨ (a = u1 ∧ b = u2)" (related_adjoin raw_set1 raw_set2))
				(n #"¬ related empty_class a b" (rg_none mEqId))
				(by taut e f n)))
		(theorem F rg_mo_at ((a b set)) #"related (ex_mo raw_graph) a b ↔ a = mz ∧ b = u1"
			(proof
				(e #"related (ex_mo raw_graph) a b ↔ related (adjoin_class empty_class (pair mz u1)) a b" (rg_related rg_mo))
				(f #"related (adjoin_class empty_class (pair mz u1)) a b ↔ related empty_class a b ∨ (a = mz ∧ b = u1)" (related_adjoin raw_set0 raw_set1))
				(n #"¬ related empty_class a b" (rg_none mEqId))
				(by taut e f n)))
		# --The graph is well formed
		(theorem F rg_of_event ((A class) (ha #"is_set A") (h #"A = mz ∨ A = u1 ∨ A = u2")) #"A ∈ ex_E raw_graph"
			(proof
				(m #"x ∈ ex_E raw_graph ↔ x = mz ∨ x = u1 ∨ x = u2" rg_in_E)
				(c #"x = A → (x ∈ ex_E raw_graph ↔ A ∈ ex_E raw_graph)" (by congr))
				(c0 #"x = A → (x = mz ↔ A = mz)" (by congr))
				(c1 #"x = A → (x = u1 ↔ A = u1)" (by congr))
				(c2 #"x = A → (x = u2 ↔ A = u2)" (by congr))
				(k #"x = A → A ∈ ex_E raw_graph" (by taut m c c0 c1 c2 h))
				(ax_mp ha (!! eex x k))))
		(theorem F rg_of_write ((A class) (ha #"is_set A") (h #"A = mz ∨ A = u1")) #"A ∈ ex_W raw_graph"
			(proof
				(m #"(x ∈ ex_W raw_graph ↔ x = mz ∨ x = u1) ∧ (x ∈ ex_R raw_graph ↔ x = u2) ∧ ¬ x ∈ ex_F raw_graph" rg_in_kinds)
				(c #"x = A → (x ∈ ex_W raw_graph ↔ A ∈ ex_W raw_graph)" (by congr))
				(c0 #"x = A → (x = mz ↔ A = mz)" (by congr))
				(c1 #"x = A → (x = u1 ↔ A = u1)" (by congr))
				(k #"x = A → A ∈ ex_W raw_graph" (by taut m c c0 c1 h))
				(ax_mp ha (!! eex x k))))
		(theorem F rg_in0 () #"mz ∈ ex_E raw_graph" (proof (e #"mz = mz" mEqId) (h #"mz = mz ∨ mz = u1 ∨ mz = u2" (by taut e)) (rg_of_event raw_set0 h)))
		(theorem F rg_in1 () #"u1 ∈ ex_E raw_graph" (proof (e #"u1 = u1" mEqId) (h #"u1 = mz ∨ u1 = u1 ∨ u1 = u2" (by taut e)) (rg_of_event raw_set1 h)))
		(theorem F rg_in2 () #"u2 ∈ ex_E raw_graph" (proof (e #"u2 = u2" mEqId) (h #"u2 = mz ∨ u2 = u1 ∨ u2 = u2" (by taut e)) (rg_of_event raw_set2 h)))
		(theorem F rg_write0 () #"mz ∈ ex_W raw_graph" (proof (e #"mz = mz" mEqId) (h #"mz = mz ∨ mz = u1" (by taut e)) (rg_of_write raw_set0 h)))
		(theorem F rg_write1 () #"u1 ∈ ex_W raw_graph" (proof (e #"u1 = u1" mEqId) (h #"u1 = mz ∨ u1 = u1" (by taut e)) (rg_of_write raw_set1 h)))
		(theorem F rg_on ((C R S class) (e #"R = S") (h #"relation_on C S")) #"relation_on C R"
			(proof
				(c #"R = S → (relation_on C R ↔ relation_on C S)" (by congr))
				(by taut e h c)))
		(theorem F rg_wf_finite () #"finite (ex_E raw_graph)"
			(proof
				(f #"finite rg_three" (finite_put raw_set2 (finite_put raw_set1 (finite_put raw_set0 finite_empty))))
				(q #"ex_E raw_graph = rg_three" rg_E)
				(c #"ex_E raw_graph = rg_three → (finite (ex_E raw_graph) ↔ finite rg_three)" (by congr))
				(by taut f q c)))
		(theorem F rg_po_order () #"strict_order (ex_E raw_graph) (ex_po raw_graph)"
			(proof
				(o #"relation_on (ex_E raw_graph) (ex_po raw_graph)"
					(rg_on rg_po (relation_on_adjoin raw_set1 raw_set2 rg_in1 rg_in2 (relation_on_adjoin raw_set0 raw_set2 rg_in0 rg_in2 (relation_on_adjoin raw_set0 raw_set1 rg_in0 rg_in1 relation_on_empty)))))
				(p0 #"related (ex_po raw_graph) x x ↔ (x = mz ∧ x = u1) ∨ (x = mz ∧ x = u2) ∨ (x = u1 ∧ x = u2)" rg_po_at)
				(p1 #"related (ex_po raw_graph) x y ↔ (x = mz ∧ y = u1) ∨ (x = mz ∧ y = u2) ∨ (x = u1 ∧ y = u2)" rg_po_at)
				(p2 #"related (ex_po raw_graph) y z ↔ (y = mz ∧ z = u1) ∨ (y = mz ∧ z = u2) ∨ (y = u1 ∧ z = u2)" rg_po_at)
				(p3 #"related (ex_po raw_graph) x z ↔ (x = mz ∧ z = u1) ∨ (x = mz ∧ z = u2) ∨ (x = u1 ∧ z = u2)" rg_po_at)
				(nx #"(x = mz → ¬ x = u1) ∧ (x = mz → ¬ x = u2) ∧ (x = u1 → ¬ x = u2)" rg_numbers)
				(ny #"(y = mz → ¬ y = u1) ∧ (y = mz → ¬ y = u2) ∧ (y = u1 → ¬ y = u2)" rg_numbers)
				(i #"¬ related (ex_po raw_graph) x x" (by taut p0 nx))
				(i2 #"irreflexive (ex_po raw_graph)" (!! ax_gen x i))
				(t #"related (ex_po raw_graph) x y ∧ related (ex_po raw_graph) y z → related (ex_po raw_graph) x z" (by taut p1 p2 p3 ny))
				(t2 #"transitive (ex_po raw_graph)" (!! ax_gen x (!! ax_gen y (!! ax_gen z t))))
				(by taut o i2 t2 (strict_order (ex_E raw_graph) (ex_po raw_graph)))))
		(theorem F rg_in_thread ((x t set)) #"x ∈ ex_thread raw_graph t ∧ ¬ t = tid_init → (x = u1 ∨ x = u2) ∧ t = u1"
			(proof
				(m #"x ∈ ex_thread raw_graph t ↔ x ∈ ex_E raw_graph ∧ ex_tid raw_graph x = t" in_ex_thread)
				(e #"x ∈ ex_E raw_graph ↔ x = mz ∨ x = u1 ∨ x = u2" rg_in_E)
				(i #"(x = mz → rg_event x tid_init kind_write mz) ∧ (x = u1 → rg_event x u1 kind_write u1) ∧ (x = u2 → rg_event x u1 kind_read u1)" rg_is)
				(t0 #"ex_tid raw_graph x = t → ex_tid raw_graph x = tid_init → t = tid_init" Teqtr3)
				(t1 #"ex_tid raw_graph x = t → ex_tid raw_graph x = u1 → t = u1" Teqtr3)
				(by taut m e i t0 t1 (rg_event x tid_init kind_write mz) (rg_event x u1 kind_write u1) (rg_event x u1 kind_read u1))))
		(theorem F rg_wf_po () #"wf_po raw_graph"
			(proof
				(o #"strict_order (ex_E raw_graph) (ex_po raw_graph)" rg_po_order)
				(p #"related (ex_po raw_graph) x y ↔ (x = mz ∧ y = u1) ∨ (x = mz ∧ y = u2) ∨ (x = u1 ∧ y = u2)" rg_po_at)
				(p2 #"related (ex_po raw_graph) y x ↔ (y = mz ∧ x = u1) ∨ (y = mz ∧ x = u2) ∨ (y = u1 ∧ x = u2)" rg_po_at)
				(hx #"x ∈ ex_thread raw_graph t ∧ ¬ t = tid_init → (x = u1 ∨ x = u2) ∧ t = u1" rg_in_thread)
				(hy #"y ∈ ex_thread raw_graph t ∧ ¬ t = tid_init → (y = u1 ∨ y = u2) ∧ t = u1" rg_in_thread)
				(s1 #"x = u1 → y = u1 → x = y" (exp (mEqTrd anl (opsSym anr))))
				(s2 #"x = u2 → y = u2 → x = y" (exp (mEqTrd anl (opsSym anr))))
				(a #"¬ t = tid_init → (x ∈ ex_thread raw_graph t ∧ y ∈ ex_thread raw_graph t ∧ ¬ x = y → related (ex_po raw_graph) x y ∨ related (ex_po raw_graph) y x)" (by taut p p2 hx hy s1 s2))
				(a2 #"¬ t = tid_init → total_on (ex_thread raw_graph t) (ex_po raw_graph)" (!! iald x (!! iald y a)))
				(a3 #"∀ t (¬ t = tid_init → total_on (ex_thread raw_graph t) (ex_po raw_graph))" (!! ax_gen t a2))
				(ix #"x ∈ ex_init raw_graph ↔ x = mz" rg_in_init)
				(iy #"y ∈ ex_init raw_graph ↔ y = mz" rg_in_init)
				(ey #"y ∈ ex_E raw_graph ↔ y = mz ∨ y = u1 ∨ y = u2" rg_in_E)
				(b #"x ∈ ex_init raw_graph ∧ y ∈ ex_E raw_graph ∧ ¬ y ∈ ex_init raw_graph → related (ex_po raw_graph) x y" (by taut p ix iy ey))
				(b2 #"∀ x ∀ y (x ∈ ex_init raw_graph ∧ y ∈ ex_E raw_graph ∧ ¬ y ∈ ex_init raw_graph → related (ex_po raw_graph) x y)" (!! ax_gen x (!! ax_gen y b)))
				(vx #"(x = mz → rg_event x tid_init kind_write mz) ∧ (x = u1 → rg_event x u1 kind_write u1) ∧ (x = u2 → rg_event x u1 kind_read u1)" rg_is)
				(vy #"(y = mz → rg_event y tid_init kind_write mz) ∧ (y = u1 → rg_event y u1 kind_write u1) ∧ (y = u2 → rg_event y u1 kind_read u1)" rg_is)
				(ny #"(y = mz → ¬ y = u1) ∧ (y = mz → ¬ y = u2) ∧ (y = u1 → ¬ y = u2)" rg_numbers)
				(st #"ex_tid raw_graph x = u1 → ex_tid raw_graph y = u1 → ex_tid raw_graph x = ex_tid raw_graph y" (exp (mEqTrd anl (opsSym anr))))
				(d #"related (ex_po raw_graph) x y → (x ∈ ex_init raw_graph ∧ ¬ y ∈ ex_init raw_graph) ∨ ex_tid raw_graph x = ex_tid raw_graph y"
					(by taut p ix iy vx vy ny st (rg_event x u1 kind_write u1) (rg_event y u1 kind_read u1)))
				(d2 #"∀ x ∀ y (related (ex_po raw_graph) x y → (x ∈ ex_init raw_graph ∧ ¬ y ∈ ex_init raw_graph) ∨ ex_tid raw_graph x = ex_tid raw_graph y)" (!! ax_gen x (!! ax_gen y d)))
				(iani (iani (iani o a3) b2) d2)))
		(theorem F rg_wf_init () #"wf_init raw_graph"
			(proof
				(ix #"x ∈ ex_init raw_graph ↔ x = mz" rg_in_init)
				(iy #"y ∈ ex_init raw_graph ↔ y = mz" rg_in_init)
				(k #"(x ∈ ex_W raw_graph ↔ x = mz ∨ x = u1) ∧ (x ∈ ex_R raw_graph ↔ x = u2) ∧ ¬ x ∈ ex_F raw_graph" rg_in_kinds)
				(a #"x ∈ ex_init raw_graph → x ∈ ex_W raw_graph" (by taut ix k))
				(a2 #"ex_init raw_graph ⊆ ex_W raw_graph" (!! ax_gen x a))
				(s #"x = mz → y = mz → x = y" (exp (mEqTrd anl (opsSym anr))))
				(b #"x ∈ ex_init raw_graph ∧ y ∈ ex_init raw_graph ∧ ex_loc raw_graph x = ex_loc raw_graph y → x = y" (by taut ix iy s))
				(b2 #"∀ x ∀ y (x ∈ ex_init raw_graph ∧ y ∈ ex_init raw_graph ∧ ex_loc raw_graph x = ex_loc raw_graph y → x = y)" (!! ax_gen x (!! ax_gen y b)))
				(iani a2 b2)))
		(theorem F rg_wf_rf () #"wf_rf raw_graph"
			(proof
				(o #"relation_on (ex_E raw_graph) (ex_rf raw_graph)" (rg_on rg_rf (relation_on_adjoin raw_set1 raw_set2 rg_in1 rg_in2 relation_on_empty)))
				(r #"related (ex_rf raw_graph) x y ↔ x = u1 ∧ y = u2" rg_rf_at)
				(rx #"related (ex_rf raw_graph) x z ↔ x = u1 ∧ z = u2" rg_rf_at)
				(ry #"related (ex_rf raw_graph) y z ↔ y = u1 ∧ z = u2" rg_rf_at)
				(p #"related (ex_po raw_graph) x y ↔ (x = mz ∧ y = u1) ∨ (x = mz ∧ y = u2) ∨ (x = u1 ∧ y = u2)" rg_po_at)
				(kx #"(x ∈ ex_W raw_graph ↔ x = mz ∨ x = u1) ∧ (x ∈ ex_R raw_graph ↔ x = u2) ∧ ¬ x ∈ ex_F raw_graph" rg_in_kinds)
				(ky #"(y ∈ ex_W raw_graph ↔ y = mz ∨ y = u1) ∧ (y ∈ ex_R raw_graph ↔ y = u2) ∧ ¬ y ∈ ex_F raw_graph" rg_in_kinds)
				(ex #"x ∈ ex_E raw_graph ↔ x = mz ∨ x = u1 ∨ x = u2" rg_in_E)
				(ey #"y ∈ ex_E raw_graph ↔ y = mz ∨ y = u1 ∨ y = u2" rg_in_E)
				(l #"x ∈ ex_E raw_graph ∧ y ∈ ex_E raw_graph → ex_loc raw_graph x = ex_loc raw_graph y" rg_same_loc)
				(vx #"(x = mz → rg_event x tid_init kind_write mz) ∧ (x = u1 → rg_event x u1 kind_write u1) ∧ (x = u2 → rg_event x u1 kind_read u1)" rg_is)
				(vy #"(y = mz → rg_event y tid_init kind_write mz) ∧ (y = u1 → rg_event y u1 kind_write u1) ∧ (y = u2 → rg_event y u1 kind_read u1)" rg_is)
				(sv #"ex_val raw_graph x = u1 → ex_val raw_graph y = u1 → ex_val raw_graph x = ex_val raw_graph y" (exp (mEqTrd anl (opsSym anr))))
				(a #"related (ex_rf raw_graph) x y → (x ∈ ex_W raw_graph ∧ y ∈ ex_R raw_graph) ∧ (ex_loc raw_graph x = ex_loc raw_graph y ∧ ex_val raw_graph x = ex_val raw_graph y)"
					(by taut r kx ky ex ey l vx vy sv (rg_event x u1 kind_write u1) (rg_event y u1 kind_read u1)))
				(a2 #"∀ x ∀ y (related (ex_rf raw_graph) x y → (x ∈ ex_W raw_graph ∧ y ∈ ex_R raw_graph) ∧ (ex_loc raw_graph x = ex_loc raw_graph y ∧ ex_val raw_graph x = ex_val raw_graph y))" (!! ax_gen x (!! ax_gen y a)))
				(s #"x = u1 → y = u1 → x = y" (exp (mEqTrd anl (opsSym anr))))
				(b #"related (ex_rf raw_graph) x z ∧ related (ex_rf raw_graph) y z → x = y" (by taut rx ry s))
				(b2 #"∀ x ∀ y ∀ z (related (ex_rf raw_graph) x z ∧ related (ex_rf raw_graph) y z → x = y)" (!! ax_gen x (!! ax_gen y (!! ax_gen z b))))
				(c #"related (ex_rf raw_graph) x y ∧ ex_tid raw_graph x = ex_tid raw_graph y → related (ex_po raw_graph) x y" (by taut r p))
				(c2 #"∀ x ∀ y (related (ex_rf raw_graph) x y ∧ ex_tid raw_graph x = ex_tid raw_graph y → related (ex_po raw_graph) x y)" (!! ax_gen x (!! ax_gen y c)))
				(iani (iani (iani o a2) b2) c2)))
		(theorem F rg_wf_mo () #"wf_mo raw_graph"
			(proof
				(o #"relation_on (ex_W raw_graph) (ex_mo raw_graph)" (rg_on rg_mo (relation_on_adjoin raw_set0 raw_set1 rg_write0 rg_write1 relation_on_empty)))
				(m0 #"related (ex_mo raw_graph) x x ↔ x = mz ∧ x = u1" rg_mo_at)
				(m #"related (ex_mo raw_graph) x y ↔ x = mz ∧ y = u1" rg_mo_at)
				(m2 #"related (ex_mo raw_graph) y z ↔ y = mz ∧ z = u1" rg_mo_at)
				(m3 #"related (ex_mo raw_graph) y x ↔ y = mz ∧ x = u1" rg_mo_at)
				(nx #"(x = mz → ¬ x = u1) ∧ (x = mz → ¬ x = u2) ∧ (x = u1 → ¬ x = u2)" rg_numbers)
				(ny #"(y = mz → ¬ y = u1) ∧ (y = mz → ¬ y = u2) ∧ (y = u1 → ¬ y = u2)" rg_numbers)
				(i #"¬ related (ex_mo raw_graph) x x" (by taut m0 nx))
				(i2 #"irreflexive (ex_mo raw_graph)" (!! ax_gen x i))
				(t #"related (ex_mo raw_graph) x y ∧ related (ex_mo raw_graph) y z → related (ex_mo raw_graph) x z" (by taut m m2 ny))
				(t2 #"transitive (ex_mo raw_graph)" (!! ax_gen x (!! ax_gen y (!! ax_gen z t))))
				(s #"strict_order (ex_W raw_graph) (ex_mo raw_graph)" (iani (iani o i2) t2))
				(ex #"x ∈ ex_E raw_graph ↔ x = mz ∨ x = u1 ∨ x = u2" rg_in_E)
				(ey #"y ∈ ex_E raw_graph ↔ y = mz ∨ y = u1 ∨ y = u2" rg_in_E)
				(l #"x ∈ ex_E raw_graph ∧ y ∈ ex_E raw_graph → ex_loc raw_graph x = ex_loc raw_graph y" rg_same_loc)
				(a #"related (ex_mo raw_graph) x y → ex_loc raw_graph x = ex_loc raw_graph y" (by taut m ex ey l))
				(a2 #"∀ x ∀ y (related (ex_mo raw_graph) x y → ex_loc raw_graph x = ex_loc raw_graph y)" (!! ax_gen x (!! ax_gen y a)))
				(kx #"(x ∈ ex_W raw_graph ↔ x = mz ∨ x = u1) ∧ (x ∈ ex_R raw_graph ↔ x = u2) ∧ ¬ x ∈ ex_F raw_graph" rg_in_kinds)
				(ky #"(y ∈ ex_W raw_graph ↔ y = mz ∨ y = u1) ∧ (y ∈ ex_R raw_graph ↔ y = u2) ∧ ¬ y ∈ ex_F raw_graph" rg_in_kinds)
				(s0 #"x = mz → y = mz → x = y" (exp (mEqTrd anl (opsSym anr))))
				(s1 #"x = u1 → y = u1 → x = y" (exp (mEqTrd anl (opsSym anr))))
				(b #"x ∈ ex_W raw_graph ∧ y ∈ ex_W raw_graph ∧ ex_loc raw_graph x = ex_loc raw_graph y ∧ ¬ x = y → related (ex_mo raw_graph) x y ∨ related (ex_mo raw_graph) y x" (by taut m m3 kx ky s0 s1))
				(b2 #"∀ x ∀ y (x ∈ ex_W raw_graph ∧ y ∈ ex_W raw_graph ∧ ex_loc raw_graph x = ex_loc raw_graph y ∧ ¬ x = y → related (ex_mo raw_graph) x y ∨ related (ex_mo raw_graph) y x)" (!! ax_gen x (!! ax_gen y b)))
				(iani (iani s a2) b2)))
		(theorem F rg_excl ((x set)) #"x ∈ ex_E raw_graph → ex_excl raw_graph x = excl_no ∧ ex_ord raw_graph x = ord_na"
			(proof
				(ex #"x ∈ ex_E raw_graph ↔ x = mz ∨ x = u1 ∨ x = u2" rg_in_E)
				(vx #"(x = mz → rg_event x tid_init kind_write mz) ∧ (x = u1 → rg_event x u1 kind_write u1) ∧ (x = u2 → rg_event x u1 kind_read u1)" rg_is)
				(by taut ex vx (rg_event x tid_init kind_write mz) (rg_event x u1 kind_write u1) (rg_event x u1 kind_read u1))))
		(theorem F rg_wf_rmw () #"wf_rmw raw_graph"
			(proof
				(o #"relation_on (ex_E raw_graph) (ex_rmw raw_graph)" (rg_on rg_rmw relation_on_empty))
				(n #"¬ related (ex_rmw raw_graph) x y" (rg_none rg_rmw))
				(a #"related (ex_rmw raw_graph) x y → (x ∈ ex_Rex raw_graph ∧ y ∈ ex_Wex raw_graph) ∧ (related (immediate (ex_po raw_graph)) x y ∧ ex_loc raw_graph x = ex_loc raw_graph y)" (by taut n))
				(a2 #"∀ x ∀ y (related (ex_rmw raw_graph) x y → (x ∈ ex_Rex raw_graph ∧ y ∈ ex_Wex raw_graph) ∧ (related (immediate (ex_po raw_graph)) x y ∧ ex_loc raw_graph x = ex_loc raw_graph y))" (!! ax_gen x (!! ax_gen y a)))
				(w #"y ∈ ex_Wex raw_graph ↔ y ∈ ex_W raw_graph ∧ ex_excl raw_graph y = excl_yes" in_ex_Wex)
				(w2 #"y ∈ ex_W raw_graph ↔ y ∈ ex_E raw_graph ∧ ex_kind raw_graph y = kind_write" in_ex_W)
				(e #"y ∈ ex_E raw_graph → ex_excl raw_graph y = excl_no ∧ ex_ord raw_graph y = ord_na" rg_excl)
				(t #"ex_excl raw_graph y = excl_no → ex_excl raw_graph y = excl_yes → excl_no = excl_yes" Teqtr3)
				(ne #"¬ excl_no = excl_yes" excl_differ)
				(b #"y ∈ ex_Wex raw_graph → ∃ x related (ex_rmw raw_graph) x y" (by taut w w2 e t ne))
				(b2 #"∀ y (y ∈ ex_Wex raw_graph → ∃ x related (ex_rmw raw_graph) x y)" (!! ax_gen y b))
				(ex #"x ∈ ex_E raw_graph → ex_excl raw_graph x = excl_no ∧ ex_ord raw_graph x = ord_na" rg_excl)
				(c #"x ∈ ex_E raw_graph → ex_excl raw_graph x = excl_no ∨ (ex_excl raw_graph x = excl_yes ∧ x ∈ ex_access raw_graph)" (by taut ex))
				(c2 #"∀ x (x ∈ ex_E raw_graph → ex_excl raw_graph x = excl_no ∨ (ex_excl raw_graph x = excl_yes ∧ x ∈ ex_access raw_graph))" (!! ax_gen x c))
				(iani (iani (iani o a2) b2) c2)))
		(theorem F rg_wf_orders () #"wf_orders raw_graph"
			(proof
				(e #"x ∈ ex_E raw_graph → ex_excl raw_graph x = excl_no ∧ ex_ord raw_graph x = ord_na" rg_excl)
				(t #"ex_ord raw_graph x = ord_na → ex_ord raw_graph x = ord_sc → ord_na = ord_sc" Teqtr3)
				(n #"¬ ord_na = ord_sc" (by lia))
				(a #"x ∈ ex_E raw_graph → is_order (ex_ord raw_graph x) ∧ (x ∈ ex_access raw_graph → ¬ ex_ord raw_graph x = ord_sc)" (by taut e t n (is_order (ex_ord raw_graph x))))
				(!! ax_gen x a)))
		(theorem F rg_wf () #"ex_wf raw_graph"
			'(iani (iani (iani (iani (iani (iani (iani rg_wf_finite rg_labels) rg_wf_po) rg_wf_init) rg_wf_rf) rg_wf_mo) rg_wf_rmw) rg_wf_orders))
		(theorem F rg_complete () #"ex_complete raw_graph"
			(proof
				(k #"(x ∈ ex_W raw_graph ↔ x = mz ∨ x = u1) ∧ (x ∈ ex_R raw_graph ↔ x = u2) ∧ ¬ x ∈ ex_F raw_graph" rg_in_kinds)
				(r #"related (ex_rf raw_graph) z x ↔ z = u1 ∧ x = u2" rg_rf_at)
				(a #"z = u1 ∧ x ∈ ex_R raw_graph → related (ex_rf raw_graph) z x" (by taut k r))
				(b #"z = u1 ∧ x ∈ ex_R raw_graph → ∃ y related (ex_rf raw_graph) y x" (by exi a z))
				(c #"z = u1 → x ∈ ex_R raw_graph → ∃ y related (ex_rf raw_graph) y x" (by taut b))
				(d #"x ∈ ex_R raw_graph → ∃ y related (ex_rf raw_graph) y x" (ax_mp raw_set1 (!! eex z c)))
				(!! ax_gen x d)))
		# --It is a graph of 1 thread
		(theorem F rg_no_fr ((a b set)) #"¬ related (ex_fr raw_graph) a b"
			(proof
				(f #"related (ex_fr raw_graph) a b ↔ ∃ z (related (ex_rf raw_graph) z a ∧ related (ex_mo raw_graph) z b)" (!! related_ex_fr z))
				(r #"related (ex_rf raw_graph) z a ↔ z = u1 ∧ a = u2" rg_rf_at)
				(m #"related (ex_mo raw_graph) z b ↔ z = mz ∧ b = u1" rg_mo_at)
				(n #"(z = mz → ¬ z = u1) ∧ (z = mz → ¬ z = u2) ∧ (z = u1 → ¬ z = u2)" rg_numbers)
				(k #"related (ex_rf raw_graph) z a ∧ related (ex_mo raw_graph) z b → ¬ T." (by taut r m n))
				(k2 #"∃ z (related (ex_rf raw_graph) z a ∧ related (ex_mo raw_graph) z b) → ¬ T." (!! eex z k))
				(by taut f k2)))
		(theorem F rg_single () #"single_consistent raw_graph"
			(proof
				(w #"ex_wf raw_graph" rg_wf)
				(o1 #"ex_wf raw_graph → relation_on (ex_E raw_graph) (ex_rf raw_graph)" ex_rf_on)
				(o2 #"ex_wf raw_graph → relation_on (ex_E raw_graph) (ex_mo raw_graph)" ex_mo_on)
				(o3 #"ex_wf raw_graph → relation_on (ex_E raw_graph) (ex_fr raw_graph)" ex_fr_on)
				(o0 #"strict_order (ex_E raw_graph) (ex_po raw_graph)" rg_po_order)
				(u1 #"relation_on (ex_E raw_graph) (ex_po raw_graph) ∧ relation_on (ex_E raw_graph) (ex_rf raw_graph) → relation_on (ex_E raw_graph) (union_class (ex_po raw_graph) (ex_rf raw_graph))" relation_on_union)
				(u2 #"relation_on (ex_E raw_graph) (union_class (ex_po raw_graph) (ex_rf raw_graph)) ∧ relation_on (ex_E raw_graph) (ex_mo raw_graph) → relation_on (ex_E raw_graph) (union_class (union_class (ex_po raw_graph) (ex_rf raw_graph)) (ex_mo raw_graph))" relation_on_union)
				(u3 #"relation_on (ex_E raw_graph) (union_class (union_class (ex_po raw_graph) (ex_rf raw_graph)) (ex_mo raw_graph)) ∧ relation_on (ex_E raw_graph) (ex_fr raw_graph) → relation_on (ex_E raw_graph) (single_order raw_graph)" relation_on_union)
				(on #"relation_on (ex_E raw_graph) (single_order raw_graph)" (by taut w o1 o2 o3 o0 u1 u2 u3 (strict_order (ex_E raw_graph) (ex_po raw_graph))))
				(s #"related (single_order raw_graph) x y ↔ related (ex_po raw_graph) x y ∨ related (ex_rf raw_graph) x y ∨ related (ex_mo raw_graph) x y ∨ related (ex_fr raw_graph) x y" related_single_order)
				(p #"related (ex_po raw_graph) x y ↔ (x = mz ∧ y = u1) ∨ (x = mz ∧ y = u2) ∨ (x = u1 ∧ y = u2)" rg_po_at)
				(r #"related (ex_rf raw_graph) x y ↔ x = u1 ∧ y = u2" rg_rf_at)
				(m #"related (ex_mo raw_graph) x y ↔ x = mz ∧ y = u1" rg_mo_at)
				(f #"¬ related (ex_fr raw_graph) x y" rg_no_fr)
				(k #"related (single_order raw_graph) x y → related (ex_po raw_graph) x y" (by taut s p r m f))
				(k2 #"∀ x ∀ y (related (single_order raw_graph) x y → related (ex_po raw_graph) x y)" (!! ax_gen x (!! ax_gen y k)))
				(sb #"relation_on (ex_E raw_graph) (single_order raw_graph) → ∀ x ∀ y (related (single_order raw_graph) x y → related (ex_po raw_graph) x y) → single_order raw_graph ⊆ ex_po raw_graph" (!! sub_of_related x y))
				(ap #"strict_order (ex_E raw_graph) (ex_po raw_graph) → acyclic (ex_po raw_graph) ∧ closure (ex_po raw_graph) = ex_po raw_graph" strict_order_acyclic)
				(as #"single_order raw_graph ⊆ ex_po raw_graph → acyclic (ex_po raw_graph) → acyclic (single_order raw_graph)" acyclic_sub)
				(ac #"acyclic (single_order raw_graph)" (by taut on k2 sb ap as o0))
				(e #"x ∈ ex_E raw_graph ↔ x = mz ∨ x = u1 ∨ x = u2" rg_in_E)
				(v #"(x = mz → rg_event x tid_init kind_write mz) ∧ (x = u1 → rg_event x u1 kind_write u1) ∧ (x = u2 → rg_event x u1 kind_read u1)" rg_is)
				(tt #"ex_tid raw_graph x = u1 → t = u1 → ex_tid raw_graph x = t" (exp (mEqTrd anl (opsSym anr))))
				(t1 #"t = u1 → (x ∈ ex_E raw_graph → ex_tid raw_graph x = tid_init ∨ ex_tid raw_graph x = t)" (by taut e v tt (rg_event x tid_init kind_write mz) (rg_event x u1 kind_write u1) (rg_event x u1 kind_read u1)))
				(t2 #"t = u1 → ∀ x (x ∈ ex_E raw_graph → ex_tid raw_graph x = tid_init ∨ ex_tid raw_graph x = t)" (!! iald x t1))
				(t3 #"t = u1 → ∃ q ∀ x (x ∈ ex_E raw_graph → ex_tid raw_graph x = tid_init ∨ ex_tid raw_graph x = q)" (by exi t2 t))
				(t4 #"single_thread raw_graph" (ax_mp raw_set1 (!! eex t t3)))
				(iani (iani (iani w rg_complete) t4) ac)))
		(theorem F rg_none_sub ((R C class) (e #"R = empty_class")) #"R ⊆ C"
			(proof
				(a #"R = empty_class → R ⊆ empty_class" sub_of_eq)
				(b #"empty_class ⊆ C" empty_sub)
				(c #"R ⊆ empty_class ∧ empty_class ⊆ C → R ⊆ C" sub_trans)
				(by taut e a b c)))
		(theorem F rg_imm_wf () #"imm_wf raw_graph"
			(proof
				(a #"imm_data raw_graph ⊆ compose (identity_on (ex_R raw_graph)) (compose (ex_po raw_graph) (identity_on (ex_W raw_graph)))" (rg_none_sub rg_data))
				(b #"imm_addr raw_graph ⊆ compose (identity_on (ex_R raw_graph)) (compose (ex_po raw_graph) (identity_on (ex_access raw_graph)))" (rg_none_sub rg_addr))
				(c #"imm_ctrl raw_graph ⊆ compose (identity_on (ex_R raw_graph)) (ex_po raw_graph)" (rg_none_sub rg_ctrl))
				(d #"imm_casdep raw_graph ⊆ compose (identity_on (ex_R raw_graph)) (compose (ex_po raw_graph) (identity_on (ex_Rex raw_graph)))" (rg_none_sub rg_casdep))
				(f #"related (compose (imm_ctrl raw_graph) (ex_po raw_graph)) x y ↔ ∃ z (related (imm_ctrl raw_graph) x z ∧ related (ex_po raw_graph) z y)" (!! related_compose z))
				(n #"¬ related (imm_ctrl raw_graph) x z" (rg_none rg_ctrl))
				(g #"related (imm_ctrl raw_graph) x z ∧ related (ex_po raw_graph) z y → related (imm_ctrl raw_graph) x y" (by taut n))
				(g2 #"∃ z (related (imm_ctrl raw_graph) x z ∧ related (ex_po raw_graph) z y) → related (imm_ctrl raw_graph) x y" (!! eex z g))
				(g3 #"related (compose (imm_ctrl raw_graph) (ex_po raw_graph)) x y → related (imm_ctrl raw_graph) x y" (by taut f g2))
				(g4 #"compose (imm_ctrl raw_graph) (ex_po raw_graph) ⊆ imm_ctrl raw_graph" (ax_mp (!! ax_gen x (!! ax_gen y g3)) (!! compose_sub x y)))
				(e1 #"imm_wf_deps raw_graph" (iani (iani (iani a b) (iani c g4)) d))
				(q #"imm_Wstrong raw_graph = empty_class" rg_Wstrong)
				(q1 #"imm_Wstrong raw_graph = empty_class → (x ∈ imm_Wstrong raw_graph ↔ x ∈ empty_class)" (by congr))
				(q2 #"¬ x ∈ empty_class" in_empty)
				(h #"x ∈ imm_Wstrong raw_graph → ∃ y related (ex_rmw raw_graph) y x" (by taut q q1 q2))
				(e2 #"imm_wf_strong raw_graph" (!! ax_gen x h))
				(ix #"x ∈ ex_init raw_graph ↔ x = mz" rg_in_init)
				(ex #"x ∈ ex_E raw_graph ↔ x = mz ∨ x = u1 ∨ x = u2" rg_in_E)
				(ox #"x ∈ ex_E raw_graph → ex_excl raw_graph x = excl_no ∧ ex_ord raw_graph x = ord_na" rg_excl)
				(i #"x ∈ ex_init raw_graph → ex_ord raw_graph x = ord_na ∨ ex_ord raw_graph x = ord_rlx" (by taut ix ex ox))
				(k #"(x ∈ ex_W raw_graph ↔ x = mz ∨ x = u1) ∧ (x ∈ ex_R raw_graph ↔ x = u2) ∧ ¬ x ∈ ex_F raw_graph" rg_in_kinds)
				(j #"x ∈ ex_F raw_graph → at_least_acq (ex_ord raw_graph x) ∨ at_least_rel (ex_ord raw_graph x)" (by taut k))
				(i2 #"∀ x (x ∈ ex_init raw_graph → ex_ord raw_graph x = ord_na ∨ ex_ord raw_graph x = ord_rlx)" (!! ax_gen x i))
				(j2 #"∀ x (x ∈ ex_F raw_graph → at_least_acq (ex_ord raw_graph x) ∨ at_least_rel (ex_ord raw_graph x))" (!! ax_gen x j))
				(e3 #"imm_wf_modes raw_graph" (iani i2 j2))
				(iani (iani (iani rg_wf e1) e2) e3)))
		(theorem F pub raw_graph_is_set () #"is_set raw_graph"
			(foldr (λ (put rest) `(ax_mp ,rest (put_field_is_set ,(succ-set (car put)) ,(cdr put)))) 'empty_is_set graph-puts))
		(theorem F pub raw_graph_consistent () #"single_consistent raw_graph ∧ raw_consistent raw_graph"
			(proof
				(s #"single_consistent raw_graph" rg_single)
				(w #"imm_wf raw_graph" rg_imm_wf)
				(r #"single_consistent raw_graph ∧ imm_wf raw_graph → raw_consistent raw_graph" single_raw)
				(by taut s w r)))
		(theorem F pub raw_graph_no_race () #"¬ raw_ub raw_graph" '(ax_mp rg_single single_no_ub))
		# --A program of 1 block
		(def F pub raw_prog ((K class)) class #"adjoin_class empty_class (pr mz (pr mz K))")
		(def F pub raw_layout () class #"adjoin_class empty_class (pr mz mz)")
		(def F pub raw_threads () class #"adjoin_class empty_class (pair u1 mz)")
		(def F pub raw_mem () class #"adjoin_class empty_class (pair u8 mz)")
		(theorem F rg_one ((A B class) (a b set) (h #"is_set B")) #"pair a b ∈ adjoin_class empty_class (pair A B) ↔ a = A ∧ b = B"
			(proof
				(m #"pair a b ∈ adjoin_class empty_class (pair A B) ↔ pair a b ∈ empty_class ∨ pair a b = pair A B" (raw_in_adjoin ym_pair_set))
				(n #"¬ pair a b ∈ empty_class" not_in_empty)
				(e #"pair a b = pair A B ↔ a = A ∧ b = B" (raw_pair_iff h))
				(by taut m n e)))
		(theorem F rg_in_prog ((K class) (b d set)) #"pr b d ∈ raw_prog K ↔ b = mz ∧ d = pr mz K"
			(proof
				(a #"pair b d ∈ adjoin_class empty_class (pair mz (pr mz K)) ↔ b = mz ∧ d = pr mz K" (rg_one raw_pr_set))
				a))
		(theorem F rg_in_layout ((b d set)) #"pr b d ∈ raw_layout ↔ b = mz ∧ d = mz"
			(proof
				(a #"pair b d ∈ adjoin_class empty_class (pair mz mz) ↔ b = mz ∧ d = mz" (rg_one raw_set0))
				a))
		(theorem F rg_below ((A N class) (x set) (h #"pNat A") (l #"paLT A N")) #"x = A → word_below N x"
			(proof
				(c #"x = A → (pNat x ↔ pNat A)" (by congr))
				(c2 #"x = A → (paLT x N ↔ paLT A N)" (by congr))
				(f #"pNat x → finiteNat x" lit_fin)
				(b #"finiteNat x ∧ paLT x N → word_below N x" Lid)
				(by taut h l c c2 f b)))
		(theorem F pub raw_prog_layout ((K class)) #"yb_layout (raw_prog K) raw_layout"
			(proof
				(p1 #"pr b d ∈ raw_prog K ↔ b = mz ∧ d = pr mz K" rg_in_prog)
				(p2 #"pr c e ∈ raw_prog K ↔ c = mz ∧ e = pr mz K" rg_in_prog)
				(l1 #"pr b w ∈ raw_layout ↔ b = mz ∧ w = mz" rg_in_layout)
				(l2 #"pr b c ∈ raw_layout ↔ b = mz ∧ c = mz" rg_in_layout)
				(l3 #"pr b d ∈ raw_layout ↔ b = mz ∧ d = mz" rg_in_layout)
				(lt #"paLT mz word_mod64" (by lia))
				(l4 #"pr b v ∈ raw_layout ↔ b = mz ∧ v = mz" rg_in_layout)
				(w0 #"v = mz → word_below word_mod64 v" (rg_below pZeroNat lt))
				(a #"v = mz ∧ pr b d ∈ raw_prog K → pr b v ∈ raw_layout ∧ word_below word_mod64 v" (by taut p1 l4 w0))
				(a2 #"v = mz ∧ pr b d ∈ raw_prog K → ∃ w (pr b w ∈ raw_layout ∧ word_below word_mod64 w)" (by exi a v))
				(a3 #"v = mz → pr b d ∈ raw_prog K → ∃ w (pr b w ∈ raw_layout ∧ word_below word_mod64 w)" (by taut a2))
				(a4 #"pr b d ∈ raw_prog K → ∃ w (pr b w ∈ raw_layout ∧ word_below word_mod64 w)" (ax_mp raw_set0 (!! eex v a3)))
				(a5 #"∀ b ∀ d (pr b d ∈ raw_prog K → ∃ w (pr b w ∈ raw_layout ∧ word_below word_mod64 w))" (!! ax_gen b (!! ax_gen d a4)))
				(s1 #"c = mz → d = mz → c = d" (exp (mEqTrd anl (opsSym anr))))
				(f #"pr b c ∈ raw_layout → pr b d ∈ raw_layout → c = d" (by taut l2 l3 s1))
				(f2 #"∀ b ∀ c ∀ d (pr b c ∈ raw_layout → pr b d ∈ raw_layout → c = d)" (!! ax_gen b (!! ax_gen c (!! ax_gen d f))))
				(s2 #"d = pr mz K → e = pr mz K → d = e" (exp (mEqTrd anl (opsSym anr))))
				(g #"pr b w ∈ raw_layout → pr c w ∈ raw_layout → pr b d ∈ raw_prog K → pr c e ∈ raw_prog K → d = e" (by taut p1 p2 s2))
				(g2 #"∀ b ∀ c ∀ w ∀ d ∀ e (pr b w ∈ raw_layout → pr c w ∈ raw_layout → pr b d ∈ raw_prog K → pr c e ∈ raw_prog K → d = e)" (!! ax_gen b (!! ax_gen c (!! ax_gen w (!! ax_gen d (!! ax_gen e g))))))
				(r #"∀ b ∀ d (pr b d ∈ raw_prog K → ∃ w (pr b w ∈ raw_layout ∧ word_below word_mod64 w)) ∧ ∀ b ∀ c ∀ d (pr b c ∈ raw_layout → pr b d ∈ raw_layout → c = d) ∧ ∀ b ∀ c ∀ w ∀ d ∀ e (pr b w ∈ raw_layout → pr c w ∈ raw_layout → pr b d ∈ raw_prog K → pr c e ∈ raw_prog K → d = e) → yb_layout (raw_prog K) raw_layout" Lid)
				(by taut a5 f2 g2 r)))
		(theorem F rg_layout_set () #"is_set raw_layout" '(ax_mp empty_is_set ym_adjoin_set))
		(theorem F rg_thread_value () #"value_defined raw_threads u1 ∧ value raw_threads u1 = mz" '(label_put_same raw_set1 raw_set0 not_in_empty label_empty))
		(theorem F rg_mem_value () #"value_defined raw_mem u8 ∧ value raw_mem u8 = mz" '(label_put_same raw_set8 raw_set0 not_in_empty label_empty))
		(theorem F rg_wf_thread ((K class) (p t b k set) (bound t1 b1 k1 set)) #"t = u1 → b = mz → k = K → p ∈ raw_threads → ∃ t1 ∃ b1 (p = pair t1 b1 ∧ ¬ t1 = tid_init ∧ value raw_threads t1 = b1 ∧ value_defined raw_threads t1 ∧ ∃ k1 pr b1 (pr mz k1) ∈ raw_prog K)"
			(proof
				(m #"p ∈ raw_threads ↔ p ∈ empty_class ∨ p = pair u1 mz" in_adjoin)
				(n #"¬ p ∈ empty_class" in_empty)
				(e #"t = u1 ∧ b = mz → pair t b = pair u1 mz" (by congr))
				(s #"p = pair u1 mz → pair t b = pair u1 mz → p = pair t b" (exp (mEqTrd anl (opsSym anr))))
				(ne #"t = u1 → ¬ t = tid_init" (rg_differ rg_ne10))
				(v #"value_defined raw_threads u1 ∧ value raw_threads u1 = mz" rg_thread_value)
				(c1 #"t = u1 → (value_defined raw_threads t ↔ value_defined raw_threads u1)" (by congr))
				(c2 #"t = u1 ∧ b = mz → (value raw_threads t = b ↔ value raw_threads u1 = mz)" (by congr))
				(q #"pr b d ∈ raw_prog K ↔ b = mz ∧ d = pr mz K" rg_in_prog)
				(q1 #"d = pr mz k → (pr b d ∈ raw_prog K ↔ pr b (pr mz k) ∈ raw_prog K)" (by congr))
				(q2 #"k = K → pr mz k = pr mz K" (by congr))
				(q3 #"d = pr mz k → pr mz k = pr mz K → d = pr mz K" Teqtr)
				(q4 #"d = pr mz k → b = mz ∧ k = K → pr b (pr mz k) ∈ raw_prog K" (by taut q q1 q2 q3))
				(q5 #"b = mz ∧ k = K → pr b (pr mz k) ∈ raw_prog K" (ax_mp raw_pr_set (!! eex d q4)))
				(q6 #"b = mz ∧ k = K → ∃ k1 pr b (pr mz k1) ∈ raw_prog K" (by exi q5 k))
				(a #"((t = u1 ∧ b = mz) ∧ k = K) ∧ p ∈ raw_threads → p = pair t b ∧ ¬ t = tid_init ∧ value raw_threads t = b ∧ value_defined raw_threads t ∧ ∃ k1 pr b (pr mz k1) ∈ raw_prog K" (by taut m n e s ne v c1 c2 q6))
				(a2 #"((t = u1 ∧ b = mz) ∧ k = K) ∧ p ∈ raw_threads → ∃ t1 ∃ b1 (p = pair t1 b1 ∧ ¬ t1 = tid_init ∧ value raw_threads t1 = b1 ∧ value_defined raw_threads t1 ∧ ∃ k1 pr b1 (pr mz k1) ∈ raw_prog K)" (by exi a t b))
				(by taut a2)))
		(theorem F rg_wf_mem ((K M class) (bound p a v set) (hk #"is_set K")
				(h #"p ∈ M → ∃ a ∃ v (p = pair a v ∧ word_below word_mod64 a ∧ word_below word_mod8 v ∧ value_defined M a)"))
			#"ym_wf (raw_prog K) raw_threads M"
			(proof
				(s1 #"t = u1 → b = mz → k = K → p ∈ raw_threads → ∃ t1 ∃ b1 (p = pair t1 b1 ∧ ¬ t1 = tid_init ∧ value raw_threads t1 = b1 ∧ value_defined raw_threads t1 ∧ ∃ k1 pr b1 (pr mz k1) ∈ raw_prog K)" (!! rg_wf_thread t1 b1 k1))
				(t2 #"b = mz → k = K → p ∈ raw_threads → ∃ t1 ∃ b1 (p = pair t1 b1 ∧ ¬ t1 = tid_init ∧ value raw_threads t1 = b1 ∧ value_defined raw_threads t1 ∧ ∃ k1 pr b1 (pr mz k1) ∈ raw_prog K)" (ax_mp raw_set1 (!! eex t s1)))
				(t3 #"k = K → p ∈ raw_threads → ∃ t1 ∃ b1 (p = pair t1 b1 ∧ ¬ t1 = tid_init ∧ value raw_threads t1 = b1 ∧ value_defined raw_threads t1 ∧ ∃ k1 pr b1 (pr mz k1) ∈ raw_prog K)" (ax_mp raw_set0 (!! eex b t2)))
				(t4 #"∀ p (p ∈ raw_threads → ∃ t1 ∃ b1 (p = pair t1 b1 ∧ ¬ t1 = tid_init ∧ value raw_threads t1 = b1 ∧ value_defined raw_threads t1 ∧ ∃ k1 pr b1 (pr mz k1) ∈ raw_prog K))" (!! ax_gen p (ax_mp hk (!! eex k t3))))
				(m #"∀ p (p ∈ M → ∃ a ∃ v (p = pair a v ∧ word_below word_mod64 a ∧ word_below word_mod8 v ∧ value_defined M a))" (!! ax_gen p h))
				(y #"yb_layout (raw_prog K) raw_layout" raw_prog_layout)
				(c #"l = raw_layout → (yb_layout (raw_prog K) l ↔ yb_layout (raw_prog K) raw_layout)" (by congr))
				(y1 #"l = raw_layout → yb_layout (raw_prog K) l" (by taut y c))
				(y2 #"l = raw_layout → ∃ l1 yb_layout (raw_prog K) l1" (by exi y1 l))
				(y3 #"∃ l1 yb_layout (raw_prog K) l1" (ax_mp rg_layout_set (!! eex l y2)))
				(r #"∀ p (p ∈ raw_threads → ∃ t1 ∃ b1 (p = pair t1 b1 ∧ ¬ t1 = tid_init ∧ value raw_threads t1 = b1 ∧ value_defined raw_threads t1 ∧ ∃ k1 pr b1 (pr mz k1) ∈ raw_prog K)) ∧ ∀ p (p ∈ M → ∃ a ∃ v (p = pair a v ∧ word_below word_mod64 a ∧ word_below word_mod8 v ∧ value_defined M a)) ∧ ∃ l1 yb_layout (raw_prog K) l1 → ym_wf (raw_prog K) raw_threads M" Lid)
				(ax_mp (iani (iani t4 m) y3) r)))
		(theorem F rg_mem_pair ((p a v set) (bound a1 v1 set)) #"a = u8 → v = mz → p ∈ raw_mem → ∃ a1 ∃ v1 (p = pair a1 v1 ∧ word_below word_mod64 a1 ∧ word_below word_mod8 v1 ∧ value_defined raw_mem a1)"
			(proof
				(m #"p ∈ raw_mem ↔ p ∈ empty_class ∨ p = pair u8 mz" in_adjoin)
				(n #"¬ p ∈ empty_class" in_empty)
				(e #"a = u8 ∧ v = mz → pair a v = pair u8 mz" (by congr))
				(s #"p = pair u8 mz → pair a v = pair u8 mz → p = pair a v" (exp (mEqTrd anl (opsSym anr))))
				(d #"value_defined raw_mem u8 ∧ value raw_mem u8 = mz" rg_mem_value)
				(c #"a = u8 → (value_defined raw_mem a ↔ value_defined raw_mem u8)" (by congr))
				(l1 #"paLT u8 word_mod64" (by lia))
				(l2 #"paLT mz word_mod8" (by lia))
				(b1 #"a = u8 → word_below word_mod64 a" (rg_below tu8 l1))
				(b2 #"v = mz → word_below word_mod8 v" (rg_below pZeroNat l2))
				(k #"(a = u8 ∧ v = mz) ∧ p ∈ raw_mem → p = pair a v ∧ word_below word_mod64 a ∧ word_below word_mod8 v ∧ value_defined raw_mem a" (by taut m n e s d c b1 b2))
				(k2 #"(a = u8 ∧ v = mz) ∧ p ∈ raw_mem → ∃ a1 ∃ v1 (p = pair a1 v1 ∧ word_below word_mod64 a1 ∧ word_below word_mod8 v1 ∧ value_defined raw_mem a1)" (by exi k a v))
				(by taut k2)))
		(theorem F pub raw_prog_wf ((K class) (h #"is_set K")) #"ym_wf (raw_prog K) raw_threads raw_mem"
			`(!! rg_wf_mem p a1 v1 h ,(put-sets '((a . raw_set8) (v . raw_set0)) '(!! rg_mem_pair a1 v1))))
		# --The thread in the graph
		(def F local rg_numbered () class #"adjoin_class (adjoin_class empty_class (pair mz u1)) (pair u1 u2)")
		(theorem F rg_numbered_at ((i a set)) #"bytes_at rg_numbered i a ↔ (i = mz ∧ a = u1) ∨ (i = u1 ∧ a = u2)"
			(proof
				(s #"bytes_at rg_numbered i a ↔ pair i a ∈ rg_numbered" raw_at_pair)
				(d #"related rg_numbered i a ↔ pair i a ∈ rg_numbered" Lbiid)
				(c #"related (adjoin_class (adjoin_class empty_class (pair mz u1)) (pair u1 u2)) i a ↔ related (adjoin_class empty_class (pair mz u1)) i a ∨ (i = u1 ∧ a = u2)" (related_adjoin raw_set1 raw_set2))
				(c2 #"related rg_numbered i a ↔ related (adjoin_class empty_class (pair mz u1)) i a ∨ (i = u1 ∧ a = u2)" c)
				(f #"related (adjoin_class empty_class (pair mz u1)) i a ↔ related empty_class i a ∨ (i = mz ∧ a = u1)" (related_adjoin raw_set0 raw_set1))
				(n #"¬ related empty_class i a" (rg_none mEqId))
				(by taut s d c2 f n)))
		(theorem F rg_one_seq ((X class) (h #"is_set X")) #"bytes_one X = adjoin_class empty_class (pair mz X)"
			(proof
				(o #"bytes_at (bytes_one X) i b ↔ i = mz ∧ b = X" bytes_oneAt)
				(s #"bytes_at (bytes_one X) i b ↔ pair i b ∈ bytes_one X" raw_at_pair)
				(m #"pair i b ∈ adjoin_class empty_class (pair mz X) ↔ i = mz ∧ b = X" (rg_one h))
				(k #"pair i b ∈ bytes_one X ↔ pair i b ∈ adjoin_class empty_class (pair mz X)" (by taut o s m))
				(!! raw_same_pairs i b (!! raw_rel_all b1 w1) (raw_pairs_adjoin raw_set0 h raw_pairs_none) k)))
		(theorem F rg_numbered_seq ((V class) (x y set)) #"x = u1 → y = u2 → x ∈ V → y ∈ V → seq_of rg_numbered u2 V"
			(proof
				(q1 #"x ∈ V ↔ x ∈_class V" set_mem)
				(q2 #"y ∈ V ↔ y ∈_class V" set_mem)
				(o1 #"x ∈_class V → seq_of (bytes_one x) (ms mz) V" seq_oneSeq)
				(o2 #"y ∈_class V → seq_of (bytes_one y) (ms mz) V" seq_oneSeq)
				(c #"seq_of (bytes_one x) (ms mz) V → seq_of (bytes_one y) (ms mz) V → seq_of (bytes_cat (bytes_one x) (ms mz) (bytes_one y)) (pAdd (ms mz) (ms mz)) V" seq_catSeq)
				(e1 #"bytes_one u1 = adjoin_class empty_class (pair mz u1)" (rg_one_seq raw_set1))
				(e2 #"bytes_cat (adjoin_class empty_class (pair mz u1)) u1 (bytes_one u2) = rg_numbered" (raw_cat_one tu1 raw_set2 (raw_pairs_adjoin raw_set0 raw_set1 raw_pairs_none)))
				(n1 #"ms mz = u1" (by lia))
				(n2 #"pAdd (ms mz) (ms mz) = u2" (by lia))
				(f1 #"x = u1 → bytes_one x = bytes_one u1" (by congr))
				(f2 #"bytes_one x = bytes_one u1 → bytes_one u1 = adjoin_class empty_class (pair mz u1) → bytes_one x = adjoin_class empty_class (pair mz u1)" Teqtr)
				(f3 #"(bytes_one x = adjoin_class empty_class (pair mz u1) ∧ ms mz = u1) ∧ y = u2 → bytes_cat (bytes_one x) (ms mz) (bytes_one y) = bytes_cat (adjoin_class empty_class (pair mz u1)) u1 (bytes_one u2)" (by congr))
				(f4 #"bytes_cat (bytes_one x) (ms mz) (bytes_one y) = bytes_cat (adjoin_class empty_class (pair mz u1)) u1 (bytes_one u2) → bytes_cat (adjoin_class empty_class (pair mz u1)) u1 (bytes_one u2) = rg_numbered → bytes_cat (bytes_one x) (ms mz) (bytes_one y) = rg_numbered" Teqtr)
				(f5 #"bytes_cat (bytes_one x) (ms mz) (bytes_one y) = rg_numbered ∧ pAdd (ms mz) (ms mz) = u2 → (seq_of (bytes_cat (bytes_one x) (ms mz) (bytes_one y)) (pAdd (ms mz) (ms mz)) V ↔ seq_of rg_numbered u2 V)" (by congr))
				(by taut q1 q2 o1 o2 c e1 e2 n1 n2 f1 f2 f3 f4 f5)))
		(theorem F rg_thread_in ((x set)) #"x = u1 ∨ x = u2 → x ∈ ex_thread raw_graph u1"
			(proof
				(m #"x ∈ ex_thread raw_graph u1 ↔ x ∈ ex_E raw_graph ∧ ex_tid raw_graph x = u1" in_ex_thread)
				(e #"x ∈ ex_E raw_graph ↔ x = mz ∨ x = u1 ∨ x = u2" rg_in_E)
				(i #"(x = mz → rg_event x tid_init kind_write mz) ∧ (x = u1 → rg_event x u1 kind_write u1) ∧ (x = u2 → rg_event x u1 kind_read u1)" rg_is)
				(by taut m e i (rg_event x u1 kind_write u1) (rg_event x u1 kind_read u1))))
		(theorem F rg_thread_of ((x set)) #"x ∈ ex_thread raw_graph u1 → x = u1 ∨ x = u2"
			(proof
				(a #"x ∈ ex_thread raw_graph t ∧ ¬ t = tid_init → (x = u1 ∨ x = u2) ∧ t = u1" rg_in_thread)
				(c #"t = u1 → (x ∈ ex_thread raw_graph t ↔ x ∈ ex_thread raw_graph u1)" (by congr))
				(n #"t = u1 → ¬ t = tid_init" (rg_differ rg_ne10))
				(k #"t = u1 → x ∈ ex_thread raw_graph u1 → x = u1 ∨ x = u2" (by taut a c n))
				(ax_mp raw_set1 (!! eex t k))))
		(theorem F rg_fits_seq () #"seq_of rg_numbered u2 (ex_thread raw_graph u1)"
			(proof
				(a #"x = u1 → y = u2 → x ∈ ex_thread raw_graph u1 → y ∈ ex_thread raw_graph u1 → seq_of rg_numbered u2 (ex_thread raw_graph u1)" rg_numbered_seq)
				(ix #"x = u1 ∨ x = u2 → x ∈ ex_thread raw_graph u1" rg_thread_in)
				(iy #"y = u1 ∨ y = u2 → y ∈ ex_thread raw_graph u1" rg_thread_in)
				(k #"x = u1 → y = u2 → seq_of rg_numbered u2 (ex_thread raw_graph u1)" (by taut a ix iy))
				(ax_mp raw_set2 (!! eex y (ax_mp raw_set1 (!! eex x k))))))
		(theorem F rg_fits_all ((a set) (bound i set)) #"a ∈ ex_thread raw_graph u1 → ∃ i bytes_at rg_numbered i a"
			(proof
				(m #"bytes_at rg_numbered j a ↔ (j = mz ∧ a = u1) ∨ (j = u1 ∧ a = u2)" rg_numbered_at)
				(f #"a ∈ ex_thread raw_graph u1 → a = u1 ∨ a = u2" rg_thread_of)
				(k #"j = mz ∧ a = u1 → bytes_at rg_numbered j a" (by taut m))
				(k2 #"j = mz ∧ a = u1 → ∃ i bytes_at rg_numbered i a" (by exi k j))
				(k3 #"j = mz → a = u1 → ∃ i bytes_at rg_numbered i a" (by taut k2))
				(k4 #"a = u1 → ∃ i bytes_at rg_numbered i a" (ax_mp raw_set0 (!! eex j k3)))
				(l #"j = u1 ∧ a = u2 → bytes_at rg_numbered j a" (by taut m))
				(l2 #"j = u1 ∧ a = u2 → ∃ i bytes_at rg_numbered i a" (by exi l j))
				(l3 #"j = u1 → a = u2 → ∃ i bytes_at rg_numbered i a" (by taut l2))
				(l4 #"a = u2 → ∃ i bytes_at rg_numbered i a" (ax_mp raw_set1 (!! eex j l3)))
				(by taut f k4 l4)))
		(theorem F rg_fits_po ((i j a b set)) #"bytes_at rg_numbered i a ∧ bytes_at rg_numbered j b → (paLT i j ↔ related (ex_po raw_graph) a b)"
			(proof
				(ma #"bytes_at rg_numbered i a ↔ (i = mz ∧ a = u1) ∨ (i = u1 ∧ a = u2)" rg_numbered_at)
				(mb #"bytes_at rg_numbered j b ↔ (j = mz ∧ b = u1) ∨ (j = u1 ∧ b = u2)" rg_numbered_at)
				(p #"related (ex_po raw_graph) a b ↔ (a = mz ∧ b = u1) ∨ (a = mz ∧ b = u2) ∨ (a = u1 ∧ b = u2)" rg_po_at)
				(na #"(a = mz → ¬ a = u1) ∧ (a = mz → ¬ a = u2) ∧ (a = u1 → ¬ a = u2)" rg_numbers)
				(nb #"(b = mz → ¬ b = u1) ∧ (b = mz → ¬ b = u2) ∧ (b = u1 → ¬ b = u2)" rg_numbers)
				(c00 #"i = mz ∧ j = mz → (paLT i j ↔ paLT mz mz)" (by congr))
				(c01 #"i = mz ∧ j = u1 → (paLT i j ↔ paLT mz u1)" (by congr))
				(c10 #"i = u1 ∧ j = mz → (paLT i j ↔ paLT u1 mz)" (by congr))
				(c11 #"i = u1 ∧ j = u1 → (paLT i j ↔ paLT u1 u1)" (by congr))
				(l00 #"¬ paLT mz mz" (by lia))
				(l01 #"paLT mz u1" (by lia))
				(l10 #"¬ paLT u1 mz" (by lia))
				(l11 #"¬ paLT u1 u1" (by lia))
				(by taut ma mb p na nb c00 c01 c10 c11 l00 l01 l10 l11)))
		(def F local rg_action ((K V class)) class #"ym_action (ym_label K (ym_octet u8) ord_na V) empty_class empty_class empty_class")
		# The event `A` of the graph and the action `I` of the thread
		(theorem F rg_fits_event0 ((K V class) (i a z l o set) (bound z1 l1 d1 q1 c1 j b set))
			#"z = rg_action K V → l = ym_label K (ym_octet u8) ord_na V → o = empty_class → bytes_at raw_actions i z ∧ rg_event a u1 K V → ∃ z1 ∃ l1 ∃ d1 ∃ q1 ∃ c1 ((bytes_at raw_actions i z1 ∧ z1 = ym_action l1 d1 q1 c1) ∧ l1 = ex_label raw_graph a ∧ ∀ j ∀ b (bytes_at rg_numbered j b → ((related (imm_data raw_graph) b a ↔ j ∈ d1 ∧ ¬ a ∈ ex_R raw_graph) ∧ (related (imm_casdep raw_graph) b a ↔ j ∈ d1 ∧ a ∈ ex_R raw_graph)) ∧ (related (imm_addr raw_graph) b a ↔ j ∈ q1) ∧ (related (imm_ctrl raw_graph) b a ↔ j ∈ c1)))"
			(proof
				(e0 #"l = ym_label K (ym_octet u8) ord_na V ∧ o = empty_class → ym_action l o o o = ym_action (ym_label K (ym_octet u8) ord_na V) empty_class empty_class empty_class" (by congr))
				(e1 #"l = ym_label K (ym_octet u8) ord_na V ∧ o = empty_class → ym_action l o o o = rg_action K V" e0)
				(e2 #"z = rg_action K V → ym_action l o o o = rg_action K V → z = ym_action l o o o" (exp (mEqTrd anl (opsSym anr))))
				(g0 #"((ex_kind raw_graph a = K ∧ ex_loc raw_graph a = ym_octet u8) ∧ (ex_ord raw_graph a = ord_na ∧ ex_val raw_graph a = V)) ∧ ex_excl raw_graph a = excl_no → pair (ex_kind raw_graph a) (pair (ex_loc raw_graph a) (pair (ex_ord raw_graph a) (pair (ex_val raw_graph a) (ex_excl raw_graph a)))) = pair K (pair (ym_octet u8) (pair ord_na (pair V excl_no)))" (by congr))
				(g1 #"((ex_kind raw_graph a = K ∧ ex_loc raw_graph a = ym_octet u8) ∧ (ex_ord raw_graph a = ord_na ∧ ex_val raw_graph a = V)) ∧ ex_excl raw_graph a = excl_no → ex_label raw_graph a = ym_label K (ym_octet u8) ord_na V" g0)
				(g2 #"l = ym_label K (ym_octet u8) ord_na V → ex_label raw_graph a = ym_label K (ym_octet u8) ord_na V → l = ex_label raw_graph a" (exp (mEqTrd anl (opsSym anr))))
				(n1 #"¬ related (imm_data raw_graph) b a" (rg_none rg_data))
				(n4 #"¬ related (imm_casdep raw_graph) b a" (rg_none rg_casdep))
				(n2 #"¬ related (imm_addr raw_graph) b a" (rg_none rg_addr))
				(n3 #"¬ related (imm_ctrl raw_graph) b a" (rg_none rg_ctrl))
				(m1 #"o = empty_class → (j ∈ o ↔ j ∈ empty_class)" (by congr))
				(m2 #"¬ j ∈ empty_class" in_empty)
				(d #"o = empty_class → (bytes_at rg_numbered j b → ((related (imm_data raw_graph) b a ↔ j ∈ o ∧ ¬ a ∈ ex_R raw_graph) ∧ (related (imm_casdep raw_graph) b a ↔ j ∈ o ∧ a ∈ ex_R raw_graph)) ∧ (related (imm_addr raw_graph) b a ↔ j ∈ o) ∧ (related (imm_ctrl raw_graph) b a ↔ j ∈ o))" (by taut n1 n4 n2 n3 m1 m2))
				(d2 #"o = empty_class → ∀ j ∀ b (bytes_at rg_numbered j b → ((related (imm_data raw_graph) b a ↔ j ∈ o ∧ ¬ a ∈ ex_R raw_graph) ∧ (related (imm_casdep raw_graph) b a ↔ j ∈ o ∧ a ∈ ex_R raw_graph)) ∧ (related (imm_addr raw_graph) b a ↔ j ∈ o) ∧ (related (imm_ctrl raw_graph) b a ↔ j ∈ o))" (!! iald j (!! iald b d)))
				(k #"((z = rg_action K V ∧ l = ym_label K (ym_octet u8) ord_na V) ∧ o = empty_class) ∧ (bytes_at raw_actions i z ∧ rg_event a u1 K V) → (bytes_at raw_actions i z ∧ z = ym_action l o o o) ∧ l = ex_label raw_graph a ∧ ∀ j ∀ b (bytes_at rg_numbered j b → ((related (imm_data raw_graph) b a ↔ j ∈ o ∧ ¬ a ∈ ex_R raw_graph) ∧ (related (imm_casdep raw_graph) b a ↔ j ∈ o ∧ a ∈ ex_R raw_graph)) ∧ (related (imm_addr raw_graph) b a ↔ j ∈ o) ∧ (related (imm_ctrl raw_graph) b a ↔ j ∈ o))"
					(by taut e1 e2 g1 g2 d2 (rg_event a u1 K V)))
				(k2 #"((z = rg_action K V ∧ l = ym_label K (ym_octet u8) ord_na V) ∧ o = empty_class) ∧ (bytes_at raw_actions i z ∧ rg_event a u1 K V) → ∃ z1 ∃ l1 ∃ d1 ∃ q1 ∃ c1 ((bytes_at raw_actions i z1 ∧ z1 = ym_action l1 d1 q1 c1) ∧ l1 = ex_label raw_graph a ∧ ∀ j ∀ b (bytes_at rg_numbered j b → ((related (imm_data raw_graph) b a ↔ j ∈ d1 ∧ ¬ a ∈ ex_R raw_graph) ∧ (related (imm_casdep raw_graph) b a ↔ j ∈ d1 ∧ a ∈ ex_R raw_graph)) ∧ (related (imm_addr raw_graph) b a ↔ j ∈ q1) ∧ (related (imm_ctrl raw_graph) b a ↔ j ∈ c1)))" (by exi k z l o o o))
				(by taut k2)))
		(theorem F rg_actions_at ((i z set)) #"bytes_at raw_actions i z ↔ (i = mz ∧ z = rg_action kind_write u1) ∨ (i = u1 ∧ z = rg_action kind_read u1)"
			(proof
				(s #"bytes_at raw_actions i z ↔ pair i z ∈ raw_actions" raw_at_pair)
				(c0 #"related (adjoin_class (adjoin_class empty_class (pair mz (rg_action kind_write u1))) (pair u1 (rg_action kind_read u1))) i z ↔ related (adjoin_class empty_class (pair mz (rg_action kind_write u1))) i z ∨ (i = u1 ∧ z = rg_action kind_read u1)" (related_adjoin raw_set1 ym_pair_set))
				(c #"pair i z ∈ raw_actions ↔ related (adjoin_class empty_class (pair mz (rg_action kind_write u1))) i z ∨ (i = u1 ∧ z = rg_action kind_read u1)" c0)
				(f #"related (adjoin_class empty_class (pair mz (rg_action kind_write u1))) i z ↔ related empty_class i z ∨ (i = mz ∧ z = rg_action kind_write u1)" (related_adjoin raw_set0 ym_pair_set))
				(n #"¬ related empty_class i z" (rg_none mEqId))
				(by taut s c f n)))
		(theorem F rg_fits_labels ((i a set) (bound z1 l1 d1 q1 c1 j b set))
			#"bytes_at rg_numbered i a → ∃ z1 ∃ l1 ∃ d1 ∃ q1 ∃ c1 ((bytes_at raw_actions i z1 ∧ z1 = ym_action l1 d1 q1 c1) ∧ l1 = ex_label raw_graph a ∧ ∀ j ∀ b (bytes_at rg_numbered j b → ((related (imm_data raw_graph) b a ↔ j ∈ d1 ∧ ¬ a ∈ ex_R raw_graph) ∧ (related (imm_casdep raw_graph) b a ↔ j ∈ d1 ∧ a ∈ ex_R raw_graph)) ∧ (related (imm_addr raw_graph) b a ↔ j ∈ q1) ∧ (related (imm_ctrl raw_graph) b a ↔ j ∈ c1)))"
			(proof
				(m #"bytes_at rg_numbered i a ↔ (i = mz ∧ a = u1) ∨ (i = u1 ∧ a = u2)" rg_numbered_at)
				(v #"(a = mz → rg_event a tid_init kind_write mz) ∧ (a = u1 → rg_event a u1 kind_write u1) ∧ (a = u2 → rg_event a u1 kind_read u1)" rg_is)
				(s #"bytes_at raw_actions i z ↔ (i = mz ∧ z = rg_action kind_write u1) ∨ (i = u1 ∧ z = rg_action kind_read u1)" rg_actions_at)
				(w #"z = rg_action kind_write u1 → l = ym_label kind_write (ym_octet u8) ord_na u1 → o = empty_class → bytes_at raw_actions i z ∧ rg_event a u1 kind_write u1 → ∃ z1 ∃ l1 ∃ d1 ∃ q1 ∃ c1 ((bytes_at raw_actions i z1 ∧ z1 = ym_action l1 d1 q1 c1) ∧ l1 = ex_label raw_graph a ∧ ∀ j ∀ b (bytes_at rg_numbered j b → ((related (imm_data raw_graph) b a ↔ j ∈ d1 ∧ ¬ a ∈ ex_R raw_graph) ∧ (related (imm_casdep raw_graph) b a ↔ j ∈ d1 ∧ a ∈ ex_R raw_graph)) ∧ (related (imm_addr raw_graph) b a ↔ j ∈ q1) ∧ (related (imm_ctrl raw_graph) b a ↔ j ∈ c1)))" (!! rg_fits_event0 z1 l1 d1 q1 c1 j b))
				(r #"z = rg_action kind_read u1 → l = ym_label kind_read (ym_octet u8) ord_na u1 → o = empty_class → bytes_at raw_actions i z ∧ rg_event a u1 kind_read u1 → ∃ z1 ∃ l1 ∃ d1 ∃ q1 ∃ c1 ((bytes_at raw_actions i z1 ∧ z1 = ym_action l1 d1 q1 c1) ∧ l1 = ex_label raw_graph a ∧ ∀ j ∀ b (bytes_at rg_numbered j b → ((related (imm_data raw_graph) b a ↔ j ∈ d1 ∧ ¬ a ∈ ex_R raw_graph) ∧ (related (imm_casdep raw_graph) b a ↔ j ∈ d1 ∧ a ∈ ex_R raw_graph)) ∧ (related (imm_addr raw_graph) b a ↔ j ∈ q1) ∧ (related (imm_ctrl raw_graph) b a ↔ j ∈ c1)))" (!! rg_fits_event0 z1 l1 d1 q1 c1 j b))
				(w1 #"z = rg_action kind_write u1 → l = ym_label kind_write (ym_octet u8) ord_na u1 → o = empty_class → i = mz ∧ a = u1 → ∃ z1 ∃ l1 ∃ d1 ∃ q1 ∃ c1 ((bytes_at raw_actions i z1 ∧ z1 = ym_action l1 d1 q1 c1) ∧ l1 = ex_label raw_graph a ∧ ∀ j ∀ b (bytes_at rg_numbered j b → ((related (imm_data raw_graph) b a ↔ j ∈ d1 ∧ ¬ a ∈ ex_R raw_graph) ∧ (related (imm_casdep raw_graph) b a ↔ j ∈ d1 ∧ a ∈ ex_R raw_graph)) ∧ (related (imm_addr raw_graph) b a ↔ j ∈ q1) ∧ (related (imm_ctrl raw_graph) b a ↔ j ∈ c1)))" (by taut v s w))
				(r1 #"z = rg_action kind_read u1 → l = ym_label kind_read (ym_octet u8) ord_na u1 → o = empty_class → i = u1 ∧ a = u2 → ∃ z1 ∃ l1 ∃ d1 ∃ q1 ∃ c1 ((bytes_at raw_actions i z1 ∧ z1 = ym_action l1 d1 q1 c1) ∧ l1 = ex_label raw_graph a ∧ ∀ j ∀ b (bytes_at rg_numbered j b → ((related (imm_data raw_graph) b a ↔ j ∈ d1 ∧ ¬ a ∈ ex_R raw_graph) ∧ (related (imm_casdep raw_graph) b a ↔ j ∈ d1 ∧ a ∈ ex_R raw_graph)) ∧ (related (imm_addr raw_graph) b a ↔ j ∈ q1) ∧ (related (imm_ctrl raw_graph) b a ↔ j ∈ c1)))" (by taut v s r))
				(w2 #"i = mz ∧ a = u1 → ∃ z1 ∃ l1 ∃ d1 ∃ q1 ∃ c1 ((bytes_at raw_actions i z1 ∧ z1 = ym_action l1 d1 q1 c1) ∧ l1 = ex_label raw_graph a ∧ ∀ j ∀ b (bytes_at rg_numbered j b → ((related (imm_data raw_graph) b a ↔ j ∈ d1 ∧ ¬ a ∈ ex_R raw_graph) ∧ (related (imm_casdep raw_graph) b a ↔ j ∈ d1 ∧ a ∈ ex_R raw_graph)) ∧ (related (imm_addr raw_graph) b a ↔ j ∈ q1) ∧ (related (imm_ctrl raw_graph) b a ↔ j ∈ c1)))"
					(ax_mp empty_is_set (!! eex o (ax_mp ym_pair_set (!! eex l (ax_mp ym_pair_set (!! eex z w1)))))))
				(r2 #"i = u1 ∧ a = u2 → ∃ z1 ∃ l1 ∃ d1 ∃ q1 ∃ c1 ((bytes_at raw_actions i z1 ∧ z1 = ym_action l1 d1 q1 c1) ∧ l1 = ex_label raw_graph a ∧ ∀ j ∀ b (bytes_at rg_numbered j b → ((related (imm_data raw_graph) b a ↔ j ∈ d1 ∧ ¬ a ∈ ex_R raw_graph) ∧ (related (imm_casdep raw_graph) b a ↔ j ∈ d1 ∧ a ∈ ex_R raw_graph)) ∧ (related (imm_addr raw_graph) b a ↔ j ∈ q1) ∧ (related (imm_ctrl raw_graph) b a ↔ j ∈ c1)))"
					(ax_mp empty_is_set (!! eex o (ax_mp ym_pair_set (!! eex l (ax_mp ym_pair_set (!! eex z r1)))))))
				(by taut m w2 r2)))
		(theorem F rg_fits () #"ym_fits raw_graph u1 raw_actions u2 rg_numbered"
			(proof
				(q2 #"a ∈ ex_thread raw_graph u1 → ∃ i bytes_at rg_numbered i a" (!! rg_fits_all i))
				(q3 #"bytes_at rg_numbered i a ∧ bytes_at rg_numbered j b → (paLT i j ↔ related (ex_po raw_graph) a b)" rg_fits_po)
				(q4 #"bytes_at rg_numbered i a → ∃ z ∃ l ∃ d ∃ q ∃ c ((bytes_at raw_actions i z ∧ z = ym_action l d q c) ∧ l = ex_label raw_graph a ∧ ∀ j ∀ b (bytes_at rg_numbered j b → ((related (imm_data raw_graph) b a ↔ j ∈ d ∧ ¬ a ∈ ex_R raw_graph) ∧ (related (imm_casdep raw_graph) b a ↔ j ∈ d ∧ a ∈ ex_R raw_graph)) ∧ (related (imm_addr raw_graph) b a ↔ j ∈ q) ∧ (related (imm_ctrl raw_graph) b a ↔ j ∈ c)))" (!! rg_fits_labels z l d q c j b))
				(r1 #"seq_of rg_numbered u2 (ex_thread raw_graph u1)" rg_fits_seq)
				(r2 #"∀ a (a ∈ ex_thread raw_graph u1 → ∃ i bytes_at rg_numbered i a)" (!! ax_gen a q2))
				(r3 #"∀ i ∀ j ∀ a ∀ b (bytes_at rg_numbered i a ∧ bytes_at rg_numbered j b → (paLT i j ↔ related (ex_po raw_graph) a b))" (!! ax_gen i (!! ax_gen j (!! ax_gen a (!! ax_gen b q3)))))
				(r4 #"∀ i ∀ a (bytes_at rg_numbered i a → ∃ z ∃ l ∃ d ∃ q ∃ c ((bytes_at raw_actions i z ∧ z = ym_action l d q c) ∧ l = ex_label raw_graph a ∧ ∀ j ∀ b (bytes_at rg_numbered j b → ((related (imm_data raw_graph) b a ↔ j ∈ d ∧ ¬ a ∈ ex_R raw_graph) ∧ (related (imm_casdep raw_graph) b a ↔ j ∈ d ∧ a ∈ ex_R raw_graph)) ∧ (related (imm_addr raw_graph) b a ↔ j ∈ q) ∧ (related (imm_ctrl raw_graph) b a ↔ j ∈ c))))" (!! ax_gen i (!! ax_gen a q4)))
				(r #"seq_of rg_numbered u2 (ex_thread raw_graph u1) ∧ ∀ a (a ∈ ex_thread raw_graph u1 → ∃ i bytes_at rg_numbered i a) ∧ ∀ i ∀ j ∀ a ∀ b (bytes_at rg_numbered i a ∧ bytes_at rg_numbered j b → (paLT i j ↔ related (ex_po raw_graph) a b)) ∧ ∀ i ∀ a (bytes_at rg_numbered i a → ∃ z ∃ l ∃ d ∃ q ∃ c ((bytes_at raw_actions i z ∧ z = ym_action l d q c) ∧ l = ex_label raw_graph a ∧ ∀ j ∀ b (bytes_at rg_numbered j b → ((related (imm_data raw_graph) b a ↔ j ∈ d ∧ ¬ a ∈ ex_R raw_graph) ∧ (related (imm_casdep raw_graph) b a ↔ j ∈ d ∧ a ∈ ex_R raw_graph)) ∧ (related (imm_addr raw_graph) b a ↔ j ∈ q) ∧ (related (imm_ctrl raw_graph) b a ↔ j ∈ c)))) → ym_fits raw_graph u1 raw_actions u2 rg_numbered" Lid)
				(ax_mp (iani (iani (iani r1 r2) r3) r4) r)))
		# A thread that is in the state of the classes `G2 ..`, at the end of the graph `G`
		(theorem F rg_thread0 ((P L M G T B G2 D C E S N K I class) (s g d c e w n k f set))
			#"g = G2 → d = D → c = C → e = E → w = S → n = N → k = K → f = I → ym_fits G T S N I → s = ym_state G2 D C E S N K ∧ ym_at P L M B s → ym_thread_at P L M G T B s"
			(proof
				(c1 #"((g = G2 ∧ d = D) ∧ (c = C ∧ e = E)) ∧ ((w = S ∧ n = N) ∧ k = K) → ym_state g d c e w n k = ym_state G2 D C E S N K" (by congr))
				(c2 #"(w = S ∧ n = N) ∧ f = I → (ym_fits G T w n f ↔ ym_fits G T S N I)" (by congr))
				(t #"s = ym_state G2 D C E S N K → ym_state g d c e w n k = ym_state G2 D C E S N K → s = ym_state g d c e w n k" (exp (mEqTrd anl (opsSym anr))))
				(r #"ym_at P L M B s → s = ym_state g d c e w n k ∧ ym_fits G T w n f → ym_thread_at P L M G T B s" raw_thread_of)
				(by taut c1 c2 t r)))
		(theorem F rg_thread ((P L M G T B G2 D C E S N K I class) (s set) (hg #"is_set G2") (hd #"is_set D") (hc #"is_set C") (he #"is_set E")
				(hw #"is_set S") (hn #"is_set N") (hk #"is_set K") (hf #"is_set I") (h #"ym_fits G T S N I"))
			#"s = ym_state G2 D C E S N K ∧ ym_at P L M B s → ym_thread_at P L M G T B s"
			`(ax_mp h ,(put-sets '((g . hg) (d . hd) (c . hc) (e . he) (w . hw) (n . hn) (k . hk) (f . hf)) 'rg_thread0)))
		(theorem F rg_prog_has ((K class)) #"pr mz (pr mz K) ∈ raw_prog K" (proof (a #"pr mz (pr mz K) ∈ adjoin_class empty_class (pr mz (pr mz K))" (raw_last raw_pr_set)) a))
		(theorem F pub raw_events_end ((bound s set))
			#"∃ s (s = ym_state raw_names raw_deps (single_class u1) mz raw_actions u2 mz ∧ ym_thread_at (raw_prog raw_block) raw_layout raw_mem raw_graph u1 mz s)"
			(proof
				(p #"pr mz (pr mz raw_block) ∈ raw_prog raw_block" rg_prog_has)
				(v #"value_defined raw_mem u8 ∧ value raw_mem u8 = mz" rg_mem_value)
				(e #"pr mz (pr mz raw_block) ∈ raw_prog raw_block ∧ value_defined raw_mem u8 → ∃ s (s = ym_state raw_names raw_deps (single_class u1) mz raw_actions u2 mz ∧ ym_at (raw_prog raw_block) raw_layout raw_mem mz s)" (!! raw_block_ends s))
				(t #"s = ym_state raw_names raw_deps (single_class u1) mz raw_actions u2 mz ∧ ym_at (raw_prog raw_block) raw_layout raw_mem mz s → ym_thread_at (raw_prog raw_block) raw_layout raw_mem raw_graph u1 mz s"
					(rg_thread raw_is4 raw_isd raw_single_set raw_set0 raw_isa raw_set2 raw_set0 (ax_mp (ax_mp empty_is_set ym_adjoin_set) ym_adjoin_set) rg_fits))
				(k #"s = ym_state raw_names raw_deps (single_class u1) mz raw_actions u2 mz ∧ ym_at (raw_prog raw_block) raw_layout raw_mem mz s → s = ym_state raw_names raw_deps (single_class u1) mz raw_actions u2 mz ∧ ym_thread_at (raw_prog raw_block) raw_layout raw_mem raw_graph u1 mz s" (by taut t))
				(k2 #"∃ s (s = ym_state raw_names raw_deps (single_class u1) mz raw_actions u2 mz ∧ ym_at (raw_prog raw_block) raw_layout raw_mem mz s) → ∃ s (s = ym_state raw_names raw_deps (single_class u1) mz raw_actions u2 mz ∧ ym_thread_at (raw_prog raw_block) raw_layout raw_mem raw_graph u1 mz s)" (!! eximi s k))
				(by taut p v e k2)))
		# --The graph is a run
		(theorem F rg_no_space ((A B class) (n #"¬ A = ms (ms mz)")) #"¬ pair A B = ym_space"
			(proof
				(k #"¬ pr A B = pr (ms (ms mz)) mz" (raw_kinds (raw_nat_set (ax_mp (ax_mp pZeroNat pSuccNat) pSuccNat)) n))
				(k2 #"¬ pair A B = pair (ms (ms mz)) mz" k)
				k2))
		(theorem F rg_octet_no_space ((A class)) #"¬ ym_octet A = ym_space"
			(proof (n #"¬ mz = ms (ms mz)" (by lia)) (k #"¬ pair mz A = ym_space" (rg_no_space n)) k))
		(theorem F rg_ever () #"ym_ever raw_graph raw_mem = raw_mem"
			(proof
				(w #"x ∈ ex_W raw_graph ↔ x ∈ ex_E raw_graph ∧ ex_kind raw_graph x = kind_write" in_ex_W)
				(e #"x ∈ ex_E raw_graph ↔ x = mz ∨ x = u1 ∨ x = u2" rg_in_E)
				(i #"(x = mz → rg_event x tid_init kind_write mz) ∧ (x = u1 → rg_event x u1 kind_write u1) ∧ (x = u2 → rg_event x u1 kind_read u1)" rg_is)
				(t #"ex_loc raw_graph x = ym_octet u8 → ex_loc raw_graph x = ym_space → ym_octet u8 = ym_space" Teqtr3)
				(n #"¬ ym_octet u8 = ym_space" rg_octet_no_space)
				(k #"x ∈ ex_W raw_graph → ¬ ex_loc raw_graph x = ym_space" (by taut w e i t n (rg_event x tid_init kind_write mz) (rg_event x u1 kind_write u1) (rg_event x u1 kind_read u1)))
				(ax_mp (!! ax_gen x k) (!! ym_ever_same x))))
		(theorem F rg_ever_empty ((M class)) #"ym_ever empty_class M = M"
			(proof
				(w #"x ∈ ex_W empty_class ↔ x ∈ ex_E empty_class ∧ ex_kind empty_class x = kind_write" in_ex_W)
				(f #"ex_E empty_class = empty_class" field_empty)
				(q #"x ∈ ex_E empty_class ↔ x ∈_class ex_E empty_class" set_mem)
				(q2 #"x ∈ empty_class ↔ x ∈_class empty_class" set_mem)
				(c #"ex_E empty_class = empty_class → (x ∈_class ex_E empty_class ↔ x ∈_class empty_class)" bCEval)
				(n #"¬ x ∈ empty_class" in_empty)
				(k #"x ∈ ex_W empty_class → ¬ ex_loc empty_class x = ym_space" (by taut w f q q2 c n))
				(ax_mp (!! ax_gen x k) (!! ym_ever_same x))))
		(theorem F rg_init0 ((x a v set) (bound a1 v1 k1 i1 b1 set))
			#"a = u8 → v = mz → x ∈ ex_init raw_graph → ∃ v1 (ex_val raw_graph x = v1 ∧ (∃ a1 (ex_loc raw_graph x = ym_octet a1 ∧ (bytes_at raw_mem a1 v1 ∨ (¬ value_defined raw_mem a1 ∧ word_below word_mod8 v1))) ∨ ∃ a1 ∃ k1 (ex_loc raw_graph x = ym_word a1 k1 ∧ yb_bits (pMul u8 k1) v1 ∧ ∀ i1 ∀ b1 (word_below k1 i1 ∧ pair (pAdd a1 i1) b1 ∈ raw_mem → word_octet v1 i1 b1)) ∨ (ex_loc raw_graph x = ym_space ∧ v1 = ym_domain raw_mem) ∨ (ex_loc raw_graph x = ym_io ∧ v1 = mz)))"
			(proof
				(i #"x ∈ ex_init raw_graph ↔ x = mz" rg_in_init)
				(e #"(x = mz → rg_event x tid_init kind_write mz) ∧ (x = u1 → rg_event x u1 kind_write u1) ∧ (x = u2 → rg_event x u1 kind_read u1)" rg_is)
				(c #"a = u8 → ym_octet a = ym_octet u8" (by congr))
				(t1 #"ex_loc raw_graph x = ym_octet u8 → ym_octet a = ym_octet u8 → ex_loc raw_graph x = ym_octet a" (exp (mEqTrd anl (opsSym anr))))
				(t2 #"ex_val raw_graph x = mz → v = mz → ex_val raw_graph x = v" (exp (mEqTrd anl (opsSym anr))))
				(b #"bytes_at raw_mem a v ↔ pair a v ∈ raw_mem" raw_at_pair)
				(b2 #"pair a v ∈ raw_mem ↔ a = u8 ∧ v = mz" (rg_one raw_set0))
				(k #"(a = u8 ∧ v = mz) ∧ x ∈ ex_init raw_graph → ex_loc raw_graph x = ym_octet a ∧ (bytes_at raw_mem a v ∨ (¬ value_defined raw_mem a ∧ word_below word_mod8 v))" (by taut i e c t1 b b2 (rg_event x tid_init kind_write mz)))
				(k1a #"(a = u8 ∧ v = mz) ∧ x ∈ ex_init raw_graph → ∃ a1 (ex_loc raw_graph x = ym_octet a1 ∧ (bytes_at raw_mem a1 v ∨ (¬ value_defined raw_mem a1 ∧ word_below word_mod8 v)))" (by exi k a))
				(k1b #"(a = u8 ∧ v = mz) ∧ x ∈ ex_init raw_graph → ex_val raw_graph x = v ∧ (∃ a1 (ex_loc raw_graph x = ym_octet a1 ∧ (bytes_at raw_mem a1 v ∨ (¬ value_defined raw_mem a1 ∧ word_below word_mod8 v))) ∨ ∃ a1 ∃ k1 (ex_loc raw_graph x = ym_word a1 k1 ∧ yb_bits (pMul u8 k1) v ∧ ∀ i1 ∀ b1 (word_below k1 i1 ∧ pair (pAdd a1 i1) b1 ∈ raw_mem → word_octet v i1 b1)) ∨ (ex_loc raw_graph x = ym_space ∧ v = ym_domain raw_mem) ∨ (ex_loc raw_graph x = ym_io ∧ v = mz))" (by taut i e t2 k1a (rg_event x tid_init kind_write mz)))
				(k2 #"(a = u8 ∧ v = mz) ∧ x ∈ ex_init raw_graph → ∃ v1 (ex_val raw_graph x = v1 ∧ (∃ a1 (ex_loc raw_graph x = ym_octet a1 ∧ (bytes_at raw_mem a1 v1 ∨ (¬ value_defined raw_mem a1 ∧ word_below word_mod8 v1))) ∨ ∃ a1 ∃ k1 (ex_loc raw_graph x = ym_word a1 k1 ∧ yb_bits (pMul u8 k1) v1 ∧ ∀ i1 ∀ b1 (word_below k1 i1 ∧ pair (pAdd a1 i1) b1 ∈ raw_mem → word_octet v1 i1 b1)) ∨ (ex_loc raw_graph x = ym_space ∧ v1 = ym_domain raw_mem) ∨ (ex_loc raw_graph x = ym_io ∧ v1 = mz)))" (by exi k1b v))
				(by taut k2)))
		(theorem F rg_init () #"ym_init raw_graph raw_mem"
			`(!! ax_gen x ,(put-sets '((a . raw_set8) (v . raw_set0)) '(!! rg_init0 a1 v1 k1 i1 b1))))
		# A run from a memory where no call maps
		(theorem F rg_runs_same ((P L T M G class) (bound t b s set))
			#"ym_ever G M = M → (∀ t ∀ b (pair t b ∈ T → ¬ t = tid_init ∧ ∃ s ym_thread_at P L (ym_ever G M) G t b s) ↔ ∀ t ∀ b (pair t b ∈ T → ¬ t = tid_init ∧ ∃ s ym_thread_at P L M G t b s))"
			(proof (by congr)))
		(theorem F rg_runs_of ((P L T M G class) (bound t x b s set))
			#"ym_ever G M = M → (raw_consistent G ∧ ym_init G M) ∧ ym_no_strong G ∧ ∀ t (¬ t = tid_init ∧ (∃ x x ∈ ex_thread G t) → ∃ b pair t b ∈ T) ∧ ∀ t ∀ b (pair t b ∈ T → ¬ t = tid_init ∧ ∃ s ym_thread_at P L M G t b s) → ym_runs P L T M G"
			(proof
				(c #"ym_ever G M = M → (∀ t ∀ b (pair t b ∈ T → ¬ t = tid_init ∧ ∃ s ym_thread_at P L (ym_ever G M) G t b s) ↔ ∀ t ∀ b (pair t b ∈ T → ¬ t = tid_init ∧ ∃ s ym_thread_at P L M G t b s))" (!! rg_runs_same t b s))
				(l #"(raw_consistent G ∧ ym_init G M) ∧ ym_no_strong G ∧ ∀ t (¬ t = tid_init ∧ (∃ x x ∈ ex_thread G t) → ∃ b pair t b ∈ T) ∧ ∀ t ∀ b (pair t b ∈ T → ¬ t = tid_init ∧ ∃ s ym_thread_at P L (ym_ever G M) G t b s) → ym_runs P L T M G" Lid)
				(by taut c l)))
		(theorem F pub raw_events_run () #"ym_runs (raw_prog raw_block) raw_layout raw_threads raw_mem raw_graph"
			(proof
				(c #"single_consistent raw_graph ∧ raw_consistent raw_graph" raw_graph_consistent)
				(i #"ym_init raw_graph raw_mem" rg_init)
				(u #"ym_no_strong raw_graph" rg_Wstrong)
				(m #"pair t b ∈ raw_threads ↔ t = u1 ∧ b = mz" (rg_one raw_set0))
				(h #"x ∈ ex_thread raw_graph t ∧ ¬ t = tid_init → (x = u1 ∨ x = u2) ∧ t = u1" rg_in_thread)
				(md #"pair t d ∈ raw_threads ↔ t = u1 ∧ d = mz" (rg_one raw_set0))
				(a1 #"d = mz ∧ (¬ t = tid_init ∧ x ∈ ex_thread raw_graph t) → pair t d ∈ raw_threads" (by taut md h))
				(a2 #"d = mz ∧ (¬ t = tid_init ∧ x ∈ ex_thread raw_graph t) → ∃ b pair t b ∈ raw_threads" (by exi a1 d))
				(a3 #"d = mz → ¬ t = tid_init ∧ x ∈ ex_thread raw_graph t → ∃ b pair t b ∈ raw_threads" (by taut a2))
				(a4 #"¬ t = tid_init ∧ x ∈ ex_thread raw_graph t → ∃ b pair t b ∈ raw_threads" (ax_mp raw_set0 (!! eex d a3)))
				(a5 #"x ∈ ex_thread raw_graph t → ¬ t = tid_init → ∃ b pair t b ∈ raw_threads" (by taut a4))
				(a6 #"∃ x x ∈ ex_thread raw_graph t → ¬ t = tid_init → ∃ b pair t b ∈ raw_threads" (!! eex x a5))
				(a7 #"¬ t = tid_init ∧ (∃ x x ∈ ex_thread raw_graph t) → ∃ b pair t b ∈ raw_threads" (by taut a6))
				(a8 #"∀ t (¬ t = tid_init ∧ (∃ x x ∈ ex_thread raw_graph t) → ∃ b pair t b ∈ raw_threads)" (!! ax_gen t a7))
				(e #"∃ s (s = ym_state raw_names raw_deps (single_class u1) mz raw_actions u2 mz ∧ ym_thread_at (raw_prog raw_block) raw_layout raw_mem raw_graph u1 mz s)" (!! raw_events_end s))
				(q #"t = u1 ∧ b = mz → (ym_thread_at (raw_prog raw_block) raw_layout raw_mem raw_graph t b s ↔ ym_thread_at (raw_prog raw_block) raw_layout raw_mem raw_graph u1 mz s)" (by congr))
				(n #"t = u1 → ¬ t = tid_init" (rg_differ rg_ne10))
				(g #"s = ym_state raw_names raw_deps (single_class u1) mz raw_actions u2 mz ∧ ym_thread_at (raw_prog raw_block) raw_layout raw_mem raw_graph u1 mz s → ym_thread_at (raw_prog raw_block) raw_layout raw_mem raw_graph u1 mz s" anr)
				(g2 #"(t = u1 ∧ b = mz) ∧ ym_thread_at (raw_prog raw_block) raw_layout raw_mem raw_graph u1 mz s → ym_thread_at (raw_prog raw_block) raw_layout raw_mem raw_graph t b s" (by taut q))
				(g3 #"(t = u1 ∧ b = mz) ∧ ym_thread_at (raw_prog raw_block) raw_layout raw_mem raw_graph u1 mz s → ∃ s1 ym_thread_at (raw_prog raw_block) raw_layout raw_mem raw_graph t b s1" (by exi g2 s))
				(g4 #"s = ym_state raw_names raw_deps (single_class u1) mz raw_actions u2 mz ∧ ym_thread_at (raw_prog raw_block) raw_layout raw_mem raw_graph u1 mz s → t = u1 ∧ b = mz → ∃ s1 ym_thread_at (raw_prog raw_block) raw_layout raw_mem raw_graph t b s1" (by taut g3))
				(g5 #"∃ s (s = ym_state raw_names raw_deps (single_class u1) mz raw_actions u2 mz ∧ ym_thread_at (raw_prog raw_block) raw_layout raw_mem raw_graph u1 mz s) → t = u1 ∧ b = mz → ∃ s1 ym_thread_at (raw_prog raw_block) raw_layout raw_mem raw_graph t b s1" (!! eex s g4))
				(g6 #"pair t b ∈ raw_threads → ¬ t = tid_init ∧ ∃ s1 ym_thread_at (raw_prog raw_block) raw_layout raw_mem raw_graph t b s1" (by taut m n e g5))
				(g7 #"∀ t ∀ b (pair t b ∈ raw_threads → ¬ t = tid_init ∧ ∃ s1 ym_thread_at (raw_prog raw_block) raw_layout raw_mem raw_graph t b s1)" (!! ax_gen t (!! ax_gen b g6)))
				(v #"ym_ever raw_graph raw_mem = raw_mem" rg_ever)
				(r #"ym_ever raw_graph raw_mem = raw_mem → (raw_consistent raw_graph ∧ ym_init raw_graph raw_mem) ∧ ym_no_strong raw_graph ∧ ∀ t (¬ t = tid_init ∧ (∃ x x ∈ ex_thread raw_graph t) → ∃ b pair t b ∈ raw_threads) ∧ ∀ t ∀ b (pair t b ∈ raw_threads → ¬ t = tid_init ∧ ∃ s1 ym_thread_at (raw_prog raw_block) raw_layout raw_mem raw_graph t b s1) → ym_runs (raw_prog raw_block) raw_layout raw_threads raw_mem raw_graph" (!! rg_runs_of t x b s1))
				(by taut c i u a8 g7 v r)))
		# --A division by 0
		(def F pub raw_div () class #"yb_let mz (yb_const u8 u1) (yb_let u1 (yb_const u8 mz) (yb_let u2 (yb_divu mz u1) mz))")
		(def F local rg_div_names1 () class #"adjoin_class empty_class (pair mz (pr (yb_bv u8) u1))")
		(def F local rg_div_names () class #"adjoin_class rg_div_names1 (pair u1 (pr (yb_bv u8) mz))")
		(def F local rg_div_end () class #"adjoin_class rg_div_names (pair u2 (pr (yb_bv u8) mz))")
		(theorem F rg_div_set1 () #"is_set rg_div_names1" '(ax_mp empty_is_set ym_adjoin_set))
		(theorem F rg_div_set () #"is_set rg_div_names" '(ax_mp rg_div_set1 ym_adjoin_set))
		(theorem F rg_div_end_set () #"is_set rg_div_end" '(ax_mp rg_div_set ym_adjoin_set))
		(theorem F rg_div_pairs1 () #"raw_pairs rg_div_names1" '(raw_pairs_adjoin raw_set0 raw_pr_set raw_pairs_none))
		(theorem F rg_div_pairs () #"raw_pairs rg_div_names" '(raw_pairs_adjoin raw_set1 raw_pr_set rg_div_pairs1))
		(theorem F rg_div_zero ((w y set)) #"yb_at rg_div_names u1 (yb_bv w) y → y = mz"
			(proof
				(m #"pair u1 (pr (yb_bv w) y) ∈ rg_div_names ↔ pair u1 (pr (yb_bv w) y) ∈ rg_div_names1 ∨ pair u1 (pr (yb_bv w) y) = pair u1 (pr (yb_bv u8) mz)" (raw_in_adjoin ym_pair_set))
				(m1 #"pair u1 (pr (yb_bv w) y) ∈ rg_div_names1 ↔ pair u1 (pr (yb_bv w) y) ∈ empty_class ∨ pair u1 (pr (yb_bv w) y) = pair mz (pr (yb_bv u8) u1)" (raw_in_adjoin ym_pair_set))
				(n #"¬ pair u1 (pr (yb_bv w) y) ∈ empty_class" not_in_empty)
				(i1 #"pair u1 (pr (yb_bv w) y) = pair mz (pr (yb_bv u8) u1) → u1 = mz ∧ pr (yb_bv w) y = pr (yb_bv u8) u1" (pair_inj raw_set1 raw_pr_set raw_set0 raw_pr_set))
				(n1 #"¬ u1 = mz" (by lia))
				(i2 #"pair u1 (pr (yb_bv w) y) = pair u1 (pr (yb_bv u8) mz) → u1 = u1 ∧ pr (yb_bv w) y = pr (yb_bv u8) mz" (pair_inj raw_set1 raw_pr_set raw_set1 raw_pr_set))
				(i3 #"pair (yb_bv w) y = pair (yb_bv u8) mz → yb_bv w = yb_bv u8 ∧ y = mz" (pair_inj raw_pr_set set_is_set raw_pr_set raw_set0))
				(i4 #"pr (yb_bv w) y = pr (yb_bv u8) mz → yb_bv w = yb_bv u8 ∧ y = mz" i3)
				(d #"yb_at rg_div_names u1 (yb_bv w) y → pair u1 (pr (yb_bv w) y) ∈ rg_div_names" Lid)
				(by taut m m1 n i1 n1 i2 i4 d)))
		# Another op than a division
		(theorem F rg_no_op ((T X class) (ht #"is_set T") (n #"¬ Tb1 u4 = T")) #"¬ yb_divu mz u1 = pr u1 (pr T X)"
			(proof
				(i #"pair u1 (pr (Tb1 u4) (pr mz u1)) = pair u1 (pr T X) → u1 = u1 ∧ pr (Tb1 u4) (pr mz u1) = pr T X" (pair_inj raw_set1 raw_pr_set raw_set1 raw_pr_set))
				(i2 #"yb_divu mz u1 = pr u1 (pr T X) → u1 = u1 ∧ pr (Tb1 u4) (pr mz u1) = pr T X" i)
				(k #"¬ pr (Tb1 u4) (pr mz u1) = pr T X" (raw_kinds ht n))
				(by taut i2 k)))
		(theorem F rg_div_op ((a b set)) #"yb_divu mz u1 = yb_divu a b → mz = a ∧ u1 = b"
			(proof
				(i #"pair u1 (pr (Tb1 u4) (pr mz u1)) = pair u1 (pr (Tb1 u4) (pr a b)) → u1 = u1 ∧ pr (Tb1 u4) (pr mz u1) = pr (Tb1 u4) (pr a b)" (pair_inj raw_set1 raw_pr_set raw_set1 raw_pr_set))
				(i1 #"yb_divu mz u1 = yb_divu a b → u1 = u1 ∧ pr (Tb1 u4) (pr mz u1) = pr (Tb1 u4) (pr a b)" i)
				(j #"pair (Tb1 u4) (pr mz u1) = pair (Tb1 u4) (pr a b) → Tb1 u4 = Tb1 u4 ∧ pr mz u1 = pr a b" (pair_inj (raw_nat_set (gd1 tu4)) raw_pr_set (raw_nat_set (gd1 tu4)) raw_pr_set))
				(j1 #"pr (Tb1 u4) (pr mz u1) = pr (Tb1 u4) (pr a b) → Tb1 u4 = Tb1 u4 ∧ pr mz u1 = pr a b" j)
				(k #"pair mz u1 = pair a b → mz = a ∧ u1 = b" (pair_inj raw_set0 raw_set1 set_is_set set_is_set))
				(k1 #"pr mz u1 = pr a b → mz = a ∧ u1 = b" k)
				(by taut i1 j1 k1)))
		(theorem F rg_no_quotient ((X Q class) (y set)) #"word_div X y Q → ¬ y = mz"
			(proof
				(c #"y = mz → (paLT r y ↔ paLT r mz)" (by congr))
				(z #"pNat r → ¬ paLT r mz" ordZeroLeast)
				(f #"finiteNat r → pNat r" bNatCv)
				(k #"finiteNat r ∧ paLT r y ∧ pAdd (pMul Q y) r = X → ¬ y = mz" (by taut c z f))
				(k2 #"∃ r (finiteNat r ∧ paLT r y ∧ pAdd (pMul Q y) r = X) → ¬ y = mz" (!! eex r k))
				k2))
		(theorem F rg_div_int2 ((n z set)) #"¬ yb_int2 (yb_divu mz u1) rg_div_names n z"
			(proof
				(n1 #"¬ yb_divu mz u1 = yb_add a b" (rg_no_op raw_set0 (by lia)))
				(n2 #"¬ yb_divu mz u1 = yb_sub a b" (rg_no_op raw_set1 (by lia)))
				(n3 #"¬ yb_divu mz u1 = yb_eq a b" (rg_no_op raw_set2 (by lia)))
				(n4 #"¬ yb_divu mz u1 = yb_ltu a b" (rg_no_op (raw_nat_set (gd1 tu1)) (by lia)))
				(n5 #"¬ yb_divu mz u1 = yb_mul a b" (rg_no_op raw_set8 (by lia)))
				(n6 #"¬ yb_divu mz u1 = yb_remu a b" (rg_no_op (raw_nat_set (gd0 (gd1 tu2))) (by lia)))
				(i #"yb_divu mz u1 = yb_divu a b → mz = a ∧ u1 = b" rg_div_op)
				(c #"u1 = b → (yb_at rg_div_names u1 (yb_bv w) y ↔ yb_at rg_div_names b (yb_bv w) y)" (by congr))
				(v #"yb_at rg_div_names u1 (yb_bv w) y → y = mz" rg_div_zero)
				(q #"word_div x y z → ¬ y = mz" rg_no_quotient)
				(k #"(yb_at rg_div_names a (yb_bv w) x ∧ yb_at rg_div_names b (yb_bv w) y) ∧ (yb_divu mz u1 = yb_add a b ∧ (n = w ∧ paRem (pAdd x y) (pow2 w) z) ∨ yb_divu mz u1 = yb_sub a b ∧ (n = w ∧ paRem (pAdd z y) (pow2 w) x) ∨ yb_divu mz u1 = yb_eq a b ∧ (n = u1 ∧ (x = y ∧ z = u1 ∨ ¬ x = y ∧ z = mz)) ∨ yb_divu mz u1 = yb_ltu a b ∧ (n = u1 ∧ (paLT x y ∧ z = u1 ∨ ¬ paLT x y ∧ z = mz)) ∨ yb_divu mz u1 = yb_mul a b ∧ (n = w ∧ paRem (pMul x y) (pow2 w) z) ∨ yb_divu mz u1 = yb_divu a b ∧ (n = w ∧ word_div x y z) ∨ yb_divu mz u1 = yb_remu a b ∧ (n = w ∧ paRem x y z)) → ¬ T." (by taut n1 n2 n3 n4 n5 n6 i c v q))
				(k2 #"∃ a ∃ b ∃ w ∃ x ∃ y ((yb_at rg_div_names a (yb_bv w) x ∧ yb_at rg_div_names b (yb_bv w) y) ∧ (yb_divu mz u1 = yb_add a b ∧ (n = w ∧ paRem (pAdd x y) (pow2 w) z) ∨ yb_divu mz u1 = yb_sub a b ∧ (n = w ∧ paRem (pAdd z y) (pow2 w) x) ∨ yb_divu mz u1 = yb_eq a b ∧ (n = u1 ∧ (x = y ∧ z = u1 ∨ ¬ x = y ∧ z = mz)) ∨ yb_divu mz u1 = yb_ltu a b ∧ (n = u1 ∧ (paLT x y ∧ z = u1 ∨ ¬ paLT x y ∧ z = mz)) ∨ yb_divu mz u1 = yb_mul a b ∧ (n = w ∧ paRem (pMul x y) (pow2 w) z) ∨ yb_divu mz u1 = yb_divu a b ∧ (n = w ∧ word_div x y z) ∨ yb_divu mz u1 = yb_remu a b ∧ (n = w ∧ paRem x y z))) → ¬ T." (!! eex a (!! eex b (!! eex w (!! eex x (!! eex y k))))))
				(d #"yb_int2 (yb_divu mz u1) rg_div_names n z → ∃ a ∃ b ∃ w ∃ x ∃ y ((yb_at rg_div_names a (yb_bv w) x ∧ yb_at rg_div_names b (yb_bv w) y) ∧ (yb_divu mz u1 = yb_add a b ∧ (n = w ∧ paRem (pAdd x y) (pow2 w) z) ∨ yb_divu mz u1 = yb_sub a b ∧ (n = w ∧ paRem (pAdd z y) (pow2 w) x) ∨ yb_divu mz u1 = yb_eq a b ∧ (n = u1 ∧ (x = y ∧ z = u1 ∨ ¬ x = y ∧ z = mz)) ∨ yb_divu mz u1 = yb_ltu a b ∧ (n = u1 ∧ (paLT x y ∧ z = u1 ∨ ¬ paLT x y ∧ z = mz)) ∨ yb_divu mz u1 = yb_mul a b ∧ (n = w ∧ paRem (pMul x y) (pow2 w) z) ∨ yb_divu mz u1 = yb_divu a b ∧ (n = w ∧ word_div x y z) ∨ yb_divu mz u1 = yb_remu a b ∧ (n = w ∧ paRem x y z)))" Lid)
				(by taut k2 d)))
		(theorem F rg_div_int1 ((n z set)) #"¬ yb_int1 (yb_divu mz u1) rg_div_names n z"
			(proof
				(n1 #"¬ yb_divu mz u1 = yb_zext k a" (rg_no_op (raw_nat_set tu4) (by lia)))
				(n2 #"¬ yb_divu mz u1 = yb_trunc k a" (rg_no_op (raw_nat_set (gd1 tu2)) (by lia)))
				(n3 #"¬ yb_divu mz u1 = yb_shl k a" (rg_no_op (raw_nat_set (gd0 (gd1 tu1))) (by lia)))
				(n4 #"¬ yb_divu mz u1 = yb_lshr k a" (rg_no_op (raw_nat_set (gd1 (gd1 tu1))) (by lia)))
				(k0 #"yb_at rg_div_names a (yb_bv w) x ∧ (yb_divu mz u1 = yb_zext k a ∧ (n = k ∧ ¬ paLT k w ∧ z = x) ∨ yb_divu mz u1 = yb_trunc k a ∧ (n = k ∧ ¬ paLT w k ∧ paRem x (pow2 k) z) ∨ yb_divu mz u1 = yb_shl k a ∧ (n = w ∧ paRem (pMul x (pow2 k)) (pow2 w) z) ∨ yb_divu mz u1 = yb_lshr k a ∧ (n = w ∧ word_div x (pow2 k) z)) → ¬ T." (by taut n1 n2 n3 n4))
				(k2 #"∃ a ∃ k ∃ w ∃ x (yb_at rg_div_names a (yb_bv w) x ∧ (yb_divu mz u1 = yb_zext k a ∧ (n = k ∧ ¬ paLT k w ∧ z = x) ∨ yb_divu mz u1 = yb_trunc k a ∧ (n = k ∧ ¬ paLT w k ∧ paRem x (pow2 k) z) ∨ yb_divu mz u1 = yb_shl k a ∧ (n = w ∧ paRem (pMul x (pow2 k)) (pow2 w) z) ∨ yb_divu mz u1 = yb_lshr k a ∧ (n = w ∧ word_div x (pow2 k) z))) → ¬ T." (!! eex a (!! eex k (!! eex w (!! eex x k0)))))
				(d #"yb_int1 (yb_divu mz u1) rg_div_names n z → ∃ a ∃ k ∃ w ∃ x (yb_at rg_div_names a (yb_bv w) x ∧ (yb_divu mz u1 = yb_zext k a ∧ (n = k ∧ ¬ paLT k w ∧ z = x) ∨ yb_divu mz u1 = yb_trunc k a ∧ (n = k ∧ ¬ paLT w k ∧ paRem x (pow2 k) z) ∨ yb_divu mz u1 = yb_shl k a ∧ (n = w ∧ paRem (pMul x (pow2 k)) (pow2 w) z) ∨ yb_divu mz u1 = yb_lshr k a ∧ (n = w ∧ word_div x (pow2 k) z)))" Lid)
				(by taut k2 d)))
		(theorem F rg_div_wide1 ((n z set)) #"¬ yb_wide1 (yb_divu mz u1) rg_div_names n z"
			(proof
				(n1 #"¬ yb_divu mz u1 = yb_ashr k a" (rg_no_op (raw_nat_set (gd0 (gd0 (gd1 tu2)))) (by lia)))
				(n2 #"¬ yb_divu mz u1 = yb_sext k a" (rg_no_op (raw_nat_set (gd1 (gd0 (gd1 tu2)))) (by lia)))
				(k0 #"(yb_wide w ∧ yb_at rg_div_names a (yb_bv w) x) ∧ (yb_divu mz u1 = yb_ashr k a ∧ (n = w ∧ yb_sar w k x z) ∨ yb_divu mz u1 = yb_sext k a ∧ (n = k ∧ ((w = u20 ∧ k = u40) ∧ (¬ yb_neg w x ∧ z = x ∨ yb_neg w x ∧ pAdd z (pow2 w) = pAdd x (pow2 k))))) → ¬ T." (by taut n1 n2))
				(k2 #"∃ a ∃ k ∃ w ∃ x ((yb_wide w ∧ yb_at rg_div_names a (yb_bv w) x) ∧ (yb_divu mz u1 = yb_ashr k a ∧ (n = w ∧ yb_sar w k x z) ∨ yb_divu mz u1 = yb_sext k a ∧ (n = k ∧ ((w = u20 ∧ k = u40) ∧ (¬ yb_neg w x ∧ z = x ∨ yb_neg w x ∧ pAdd z (pow2 w) = pAdd x (pow2 k)))))) → ¬ T." (!! eex a (!! eex k (!! eex w (!! eex x k0)))))
				(d #"yb_wide1 (yb_divu mz u1) rg_div_names n z → ∃ a ∃ k ∃ w ∃ x ((yb_wide w ∧ yb_at rg_div_names a (yb_bv w) x) ∧ (yb_divu mz u1 = yb_ashr k a ∧ (n = w ∧ yb_sar w k x z) ∨ yb_divu mz u1 = yb_sext k a ∧ (n = k ∧ ((w = u20 ∧ k = u40) ∧ (¬ yb_neg w x ∧ z = x ∨ yb_neg w x ∧ pAdd z (pow2 w) = pAdd x (pow2 k))))))" Lid)
				(by taut k2 d)))
		(theorem F rg_div_wide2 ((n z set)) #"¬ yb_wide2 (yb_divu mz u1) rg_div_names n z"
			(proof
				(n1 #"¬ yb_divu mz u1 = yb_and a b" (rg_no_op (raw_nat_set (gd1 (gd1 tu2))) (by lia)))
				(n2 #"¬ yb_divu mz u1 = yb_or a b" (rg_no_op (raw_nat_set (gd0 (gd0 (gd1 tu1)))) (by lia)))
				(n3 #"¬ yb_divu mz u1 = yb_xor a b" (rg_no_op (raw_nat_set (gd1 (gd0 (gd1 tu1)))) (by lia)))
				(n4 #"¬ yb_divu mz u1 = yb_shlBy a b" (rg_no_op (raw_nat_set (gd0 (gd1 (gd1 tu1)))) (by lia)))
				(n5 #"¬ yb_divu mz u1 = yb_lshrBy a b" (rg_no_op (raw_nat_set (gd1 (gd1 (gd1 tu1)))) (by lia)))
				(n6 #"¬ yb_divu mz u1 = yb_ashrBy a b" (rg_no_op (raw_nat_set (gd0 tu8)) (by lia)))
				(n7 #"¬ yb_divu mz u1 = yb_lts a b" (rg_no_op (raw_nat_set (gd1 tu8)) (by lia)))
				(n8 #"¬ yb_divu mz u1 = yb_divs a b" (rg_no_op (raw_nat_set (gd0 (gd1 tu4))) (by lia)))
				(n9 #"¬ yb_divu mz u1 = yb_rems a b" (rg_no_op (raw_nat_set (gd1 (gd1 tu4))) (by lia)))
				(k0 #"(yb_wide w ∧ (yb_at rg_div_names a (yb_bv w) x ∧ yb_at rg_div_names b (yb_bv w) y)) ∧ (yb_divu mz u1 = yb_and a b ∧ (n = w ∧ ∀ i (word_below w i → (yb_bit z i ↔ yb_bit x i ∧ yb_bit y i))) ∨ yb_divu mz u1 = yb_or a b ∧ (n = w ∧ ∀ i (word_below w i → (yb_bit z i ↔ yb_bit x i ∨ yb_bit y i))) ∨ yb_divu mz u1 = yb_xor a b ∧ (n = w ∧ ∀ i (word_below w i → (yb_bit z i ↔ ¬ (yb_bit x i ↔ yb_bit y i)))) ∨ yb_divu mz u1 = yb_shlBy a b ∧ (n = w ∧ ∃ k ((pNat k ∧ paRem y w k) ∧ paRem (pMul x (pow2 k)) (pow2 w) z)) ∨ yb_divu mz u1 = yb_lshrBy a b ∧ (n = w ∧ ∃ k ((pNat k ∧ paRem y w k) ∧ word_div x (pow2 k) z)) ∨ yb_divu mz u1 = yb_ashrBy a b ∧ (n = w ∧ ∃ k ((pNat k ∧ paRem y w k) ∧ yb_sar w k x z)) ∨ yb_divu mz u1 = yb_lts a b ∧ (n = u1 ∧ (yb_below w x y ∧ z = u1 ∨ ¬ yb_below w x y ∧ z = mz)) ∨ yb_divu mz u1 = yb_divs a b ∧ (n = w ∧ (¬ yb_overflows w x y ∧ yb_quos w x y z)) ∨ yb_divu mz u1 = yb_rems a b ∧ (n = w ∧ (¬ yb_overflows w x y ∧ yb_rests w x y z))) → ¬ T." (by taut n1 n2 n3 n4 n5 n6 n7 n8 n9))
				(k2 #"∃ a ∃ b ∃ w ∃ x ∃ y ((yb_wide w ∧ (yb_at rg_div_names a (yb_bv w) x ∧ yb_at rg_div_names b (yb_bv w) y)) ∧ (yb_divu mz u1 = yb_and a b ∧ (n = w ∧ ∀ i (word_below w i → (yb_bit z i ↔ yb_bit x i ∧ yb_bit y i))) ∨ yb_divu mz u1 = yb_or a b ∧ (n = w ∧ ∀ i (word_below w i → (yb_bit z i ↔ yb_bit x i ∨ yb_bit y i))) ∨ yb_divu mz u1 = yb_xor a b ∧ (n = w ∧ ∀ i (word_below w i → (yb_bit z i ↔ ¬ (yb_bit x i ↔ yb_bit y i)))) ∨ yb_divu mz u1 = yb_shlBy a b ∧ (n = w ∧ ∃ k ((pNat k ∧ paRem y w k) ∧ paRem (pMul x (pow2 k)) (pow2 w) z)) ∨ yb_divu mz u1 = yb_lshrBy a b ∧ (n = w ∧ ∃ k ((pNat k ∧ paRem y w k) ∧ word_div x (pow2 k) z)) ∨ yb_divu mz u1 = yb_ashrBy a b ∧ (n = w ∧ ∃ k ((pNat k ∧ paRem y w k) ∧ yb_sar w k x z)) ∨ yb_divu mz u1 = yb_lts a b ∧ (n = u1 ∧ (yb_below w x y ∧ z = u1 ∨ ¬ yb_below w x y ∧ z = mz)) ∨ yb_divu mz u1 = yb_divs a b ∧ (n = w ∧ (¬ yb_overflows w x y ∧ yb_quos w x y z)) ∨ yb_divu mz u1 = yb_rems a b ∧ (n = w ∧ (¬ yb_overflows w x y ∧ yb_rests w x y z)))) → ¬ T." (!! eex a (!! eex b (!! eex w (!! eex x (!! eex y k0))))))
				(d #"yb_wide2 (yb_divu mz u1) rg_div_names n z → ¬ T." k2)
				(by taut d)))
		(theorem F rg_div_no_int ((bound v set)) #"¬ (∃ v yb_int (yb_divu mz u1) rg_div_names v)"
			(proof
				(a2 #"¬ yb_int2 (yb_divu mz u1) rg_div_names n z" rg_div_int2)
				(a1 #"¬ yb_int1 (yb_divu mz u1) rg_div_names n z" rg_div_int1)
				(b2 #"¬ yb_wide2 (yb_divu mz u1) rg_div_names n z" rg_div_wide2)
				(b1 #"¬ yb_wide1 (yb_divu mz u1) rg_div_names n z" rg_div_wide1)
				(k0 #"v = pr (yb_bv n) z ∧ yb_bits n z ∧ (yb_int2 (yb_divu mz u1) rg_div_names n z ∨ yb_int1 (yb_divu mz u1) rg_div_names n z ∨ yb_wide2 (yb_divu mz u1) rg_div_names n z ∨ yb_wide1 (yb_divu mz u1) rg_div_names n z) → ¬ T." (by taut a2 a1 b2 b1))
				(k2 #"∃ n ∃ z (v = pr (yb_bv n) z ∧ yb_bits n z ∧ (yb_int2 (yb_divu mz u1) rg_div_names n z ∨ yb_int1 (yb_divu mz u1) rg_div_names n z ∨ yb_wide2 (yb_divu mz u1) rg_div_names n z ∨ yb_wide1 (yb_divu mz u1) rg_div_names n z)) → ¬ T." (!! eex n (!! eex z k0)))
				(d #"yb_int (yb_divu mz u1) rg_div_names v → ∃ n ∃ z (v = pr (yb_bv n) z ∧ yb_bits n z ∧ (yb_int2 (yb_divu mz u1) rg_div_names n z ∨ yb_int1 (yb_divu mz u1) rg_div_names n z ∨ yb_wide2 (yb_divu mz u1) rg_div_names n z ∨ yb_wide1 (yb_divu mz u1) rg_div_names n z))" Lid)
				(k3 #"yb_int (yb_divu mz u1) rg_div_names v → ¬ T." (by taut k2 d))
				(k4 #"∃ v yb_int (yb_divu mz u1) rg_div_names v → ¬ T." (!! eex v k3))
				(by taut k4)))
		(theorem F rg_div_false0 ((P L class) (a b w x y z set))
			#"a = mz → b = u1 → w = u8 → x = u1 → y = mz → z = mz → ym_false P L (yb_divu mz u1) rg_div_names (pr (yb_bv u8) mz)"
			(proof
				(n #"¬ (∃ v yb_int (yb_divu mz u1) rg_div_names v)" (!! rg_div_no_int v))
				(v0 #"pr mz (pr (yb_bv u8) u1) ∈ rg_div_names" (raw_still (raw_last ym_pair_set)))
				(v1 #"pr u1 (pr (yb_bv u8) mz) ∈ rg_div_names" (raw_last ym_pair_set))
				(g0 #"yb_at rg_div_names mz (yb_bv u8) u1" v0)
				(g1 #"yb_at rg_div_names u1 (yb_bv u8) mz" v1)
				(b0 #"yb_bits u8 mz" raw_bits_octet0)
				(c0 #"((a = mz ∧ b = u1) ∧ (w = u8 ∧ x = u1)) ∧ (y = mz ∧ z = mz) → (yb_at rg_div_names a (yb_bv w) x ↔ yb_at rg_div_names mz (yb_bv u8) u1)" (by congr))
				(c1 #"((a = mz ∧ b = u1) ∧ (w = u8 ∧ x = u1)) ∧ (y = mz ∧ z = mz) → (yb_at rg_div_names b (yb_bv w) y ↔ yb_at rg_div_names u1 (yb_bv u8) mz)" (by congr))
				(c2 #"((a = mz ∧ b = u1) ∧ (w = u8 ∧ x = u1)) ∧ (y = mz ∧ z = mz) → (yb_bits w z ↔ yb_bits u8 mz)" (by congr))
				(c3 #"((a = mz ∧ b = u1) ∧ (w = u8 ∧ x = u1)) ∧ (y = mz ∧ z = mz) → yb_divu a b = yb_divu mz u1" (by congr))
				(c4 #"((a = mz ∧ b = u1) ∧ (w = u8 ∧ x = u1)) ∧ (y = mz ∧ z = mz) → pr (yb_bv w) z = pr (yb_bv u8) mz" (by congr))
				(f3 #"yb_divu a b = yb_divu mz u1 → yb_divu mz u1 = yb_divu a b" Teqcom)
				(f4 #"pr (yb_bv w) z = pr (yb_bv u8) mz → pr (yb_bv u8) mz = pr (yb_bv w) z" Teqcom)
				(k #"((a = mz ∧ b = u1) ∧ (w = u8 ∧ x = u1)) ∧ (y = mz ∧ z = mz) → (yb_divu mz u1 = yb_divu a b ∨ yb_divu mz u1 = yb_remu a b ∨ (yb_wide w ∧ (yb_divu mz u1 = yb_divs a b ∨ yb_divu mz u1 = yb_rems a b))) ∧ (yb_at rg_div_names a (yb_bv w) x ∧ yb_at rg_div_names b (yb_bv w) y) ∧ ¬ (∃ v yb_int (yb_divu mz u1) rg_div_names v) ∧ (yb_bits w z ∧ pr (yb_bv u8) mz = pr (yb_bv w) z)" (by taut n g0 g1 b0 c0 c1 c2 c3 c4 f3 f4))
				(k2 #"((a = mz ∧ b = u1) ∧ (w = u8 ∧ x = u1)) ∧ (y = mz ∧ z = mz) → ∃ a1 ∃ b1 ∃ w1 ∃ x1 ∃ y1 ∃ z1 ((yb_divu mz u1 = yb_divu a1 b1 ∨ yb_divu mz u1 = yb_remu a1 b1 ∨ (yb_wide w1 ∧ (yb_divu mz u1 = yb_divs a1 b1 ∨ yb_divu mz u1 = yb_rems a1 b1))) ∧ (yb_at rg_div_names a1 (yb_bv w1) x1 ∧ yb_at rg_div_names b1 (yb_bv w1) y1) ∧ ¬ (∃ v yb_int (yb_divu mz u1) rg_div_names v) ∧ (yb_bits w1 z1 ∧ pr (yb_bv u8) mz = pr (yb_bv w1) z1))" (by exi k a b w x y z))
				(d #"∃ a1 ∃ b1 ∃ w1 ∃ x1 ∃ y1 ∃ z1 ((yb_divu mz u1 = yb_divu a1 b1 ∨ yb_divu mz u1 = yb_remu a1 b1 ∨ (yb_wide w1 ∧ (yb_divu mz u1 = yb_divs a1 b1 ∨ yb_divu mz u1 = yb_rems a1 b1))) ∧ (yb_at rg_div_names a1 (yb_bv w1) x1 ∧ yb_at rg_div_names b1 (yb_bv w1) y1) ∧ ¬ (∃ v yb_int (yb_divu mz u1) rg_div_names v) ∧ (yb_bits w1 z1 ∧ pr (yb_bv u8) mz = pr (yb_bv w1) z1)) ∨ ∃ a1 ∃ s1 ∃ w1 (yb_divu mz u1 = code_ptr_code s1 a1 ∧ yb_at rg_div_names a1 (yb_bv u40) w1 ∧ ¬ (∃ k1 yb_blockAt P L s1 w1 k1) ∧ pr (yb_bv u8) mz = pr (yb_code s1) w1) → ym_false P L (yb_divu mz u1) rg_div_names (pr (yb_bv u8) mz)" Lid)
				(by taut k2 d)))
		(theorem F rg_div_false ((P L class)) #"ym_false P L (yb_divu mz u1) rg_div_names (pr (yb_bv u8) mz)"
			(put-sets '((a . raw_set0) (b . raw_set1) (w . raw_set8) (x . raw_set1) (y . raw_set0) (z . raw_set0)) 'rg_div_false0))
		# The step of an op with a false obligation, where no name depends on a load
		(theorem F rg_no_names ((bound a i set) (p (wff a))) #"empty_class = {i | ∃ a (p ∧ pair a i ∈ empty_class)}"
			(proof
				(c #"i = j → (∃ a (p ∧ pair a i ∈ empty_class) ↔ ∃ a (p ∧ pair a j ∈ empty_class))" (by congr))
				(m #"j ∈ {i | ∃ a (p ∧ pair a i ∈ empty_class)} ↔ ∃ a (p ∧ pair a j ∈ empty_class)" (!! in_abs i c))
				(n #"¬ pair a j ∈ empty_class" not_in_empty)
				(n2 #"¬ j ∈ empty_class" in_empty)
				(k #"p ∧ pair a j ∈ empty_class → ¬ T." (by taut n))
				(k2 #"∃ a (p ∧ pair a j ∈ empty_class) → ¬ T." (!! eex a k))
				(h #"T. → (j ∈ empty_class ↔ j ∈ {i | ∃ a (p ∧ pair a i ∈ empty_class)})" (by taut m n2 k2))
				(ax_mp tru (!! eq_of_mem j h))))
		(theorem F rg_let_false0 ((P L M G C E S N X F J V class) (u v r set))
			#"v = V → r = empty_class → u = ym_state (yb_set G X V) (ym_deps_set empty_class X empty_class) C u1 S N J → ym_false P L F G V → ym_let_step P L M G empty_class C E S N X F J u"
			(proof
				(q1 #"v = V ∧ r = empty_class → (ym_false P L F G v ↔ ym_false P L F G V)" (by congr))
				(q2 #"v = V ∧ r = empty_class → ym_state (yb_set G X v) (ym_deps_set empty_class X r) C u1 S N J = ym_state (yb_set G X V) (ym_deps_set empty_class X empty_class) C u1 S N J" (by congr))
				(tr #"u = ym_state (yb_set G X V) (ym_deps_set empty_class X empty_class) C u1 S N J → ym_state (yb_set G X v) (ym_deps_set empty_class X r) C u1 S N J = ym_state (yb_set G X V) (ym_deps_set empty_class X empty_class) C u1 S N J → u = ym_state (yb_set G X v) (ym_deps_set empty_class X r) C u1 S N J" (exp (mEqTrd anl (opsSym anr))))
				(e #"empty_class = {i | ∃ a ((ym_int_name F a ∨ ym_ptr_name F a) ∧ pair a i ∈ empty_class)}" (!! rg_no_names a i))
				(t #"r = empty_class → empty_class = {i | ∃ a ((ym_int_name F a ∨ ym_ptr_name F a) ∧ pair a i ∈ empty_class)} → r = {i | ∃ a ((ym_int_name F a ∨ ym_ptr_name F a) ∧ pair a i ∈ empty_class)}" Teqtr)
				(a0 #"(v = V ∧ r = empty_class) ∧ (u = ym_state (yb_set G X V) (ym_deps_set empty_class X empty_class) C u1 S N J ∧ ym_false P L F G V) → ym_false P L F G v ∧ r = {i | ∃ a ((ym_int_name F a ∨ ym_ptr_name F a) ∧ pair a i ∈ empty_class)} ∧ u = ym_state (yb_set G X v) (ym_deps_set empty_class X r) C u1 S N J" (by taut q1 q2 tr e t))
				(b #"(v = V ∧ r = empty_class) ∧ (u = ym_state (yb_set G X V) (ym_deps_set empty_class X empty_class) C u1 S N J ∧ ym_false P L F G V) → ∃ v1 ∃ r1 (ym_false P L F G v1 ∧ r1 = {i | ∃ a ((ym_int_name F a ∨ ym_ptr_name F a) ∧ pair a i ∈ empty_class)} ∧ u = ym_state (yb_set G X v1) (ym_deps_set empty_class X r1) C u1 S N J)" (by exi a0 v r))
				(l #"∃ v1 ∃ r1 (ym_false P L F G v1 ∧ r1 = {i | ∃ a ((ym_int_name F a ∨ ym_ptr_name F a) ∧ pair a i ∈ empty_class)} ∧ u = ym_state (yb_set G X v1) (ym_deps_set empty_class X r1) C u1 S N J) → raw_let_false P L G empty_class C S N X F J u" Lid)
				(y #"raw_let_way P L M G empty_class C E S N X F J u → ym_let_step P L M G empty_class C E S N X F J u" raw_let_of)
				(by taut b l y (raw_let_way P L M G empty_class C E S N X F J u))))
		(theorem F rg_let_false ((P L M G C E S N X F J V class) (u set) (hv #"is_set V"))
			#"u = ym_state (yb_set G X V) (ym_deps_set empty_class X empty_class) C u1 S N J → ym_false P L F G V → ym_let_step P L M G empty_class C E S N X F J u"
			(put-sets '((v . hv) (r . empty_is_set)) 'rg_let_false0))
		(theorem F rg_at_div ((P L M B class)) #"pr B (pr mz raw_div) ∈ P → raw_here P L M B rg_div_end empty_class empty_class u1 empty_class mz mz"
			(proof
				(a #"pr B (pr mz raw_div) ∈ P → raw_here P L M B empty_class empty_class empty_class mz empty_class mz raw_div" (raw_here_start raw_pr_set))
				(a2 #"raw_here P L M B empty_class empty_class empty_class mz empty_class mz raw_div → raw_here P L M B empty_class empty_class empty_class mz empty_class mz (yb_let mz (yb_const u8 u1) (yb_let u1 (yb_const u8 mz) (yb_let u2 (yb_divu mz u1) mz)))" Lid)
				(p1 #"ym_pure P L (yb_const u8 u1) empty_class empty_class (pr (yb_bv u8) u1) empty_class" (ax_mp raw_bits_octet (raw_const raw_set8 raw_set1)))
				(e1 #"yb_set empty_class mz (pr (yb_bv u8) u1) = rg_div_names1" (raw_set_new raw_set0 raw_pr_set raw_pairs_none raw_absent_none))
				(d1 #"ym_deps_set empty_class mz empty_class = empty_class" (raw_deps_none raw_pairs_none raw_absent_none))
				(b #"raw_here P L M B empty_class empty_class empty_class mz empty_class mz (yb_let mz (yb_const u8 u1) (yb_let u1 (yb_const u8 mz) (yb_let u2 (yb_divu mz u1) mz))) → raw_here P L M B rg_div_names1 empty_class empty_class mz empty_class mz (yb_let u1 (yb_const u8 mz) (yb_let u2 (yb_divu mz u1) mz))"
					(raw_here_pure empty_is_set empty_is_set empty_is_set raw_set0 empty_is_set raw_set0 raw_set0 raw_pr_set raw_pr_set raw_pr_set empty_is_set e1 d1 p1))
				(p2 #"ym_pure P L (yb_const u8 mz) rg_div_names1 empty_class (pr (yb_bv u8) mz) empty_class" (ax_mp raw_bits_octet0 (raw_const raw_set8 raw_set0)))
				(e2 #"yb_set rg_div_names1 u1 (pr (yb_bv u8) mz) = rg_div_names" (raw_set_new raw_set1 raw_pr_set rg_div_pairs1 (raw_absent_adjoin raw_absent_none raw_ne01)))
				(d2 #"ym_deps_set empty_class u1 empty_class = empty_class" (raw_deps_none raw_pairs_none raw_absent_none))
				(c #"raw_here P L M B rg_div_names1 empty_class empty_class mz empty_class mz (yb_let u1 (yb_const u8 mz) (yb_let u2 (yb_divu mz u1) mz)) → raw_here P L M B rg_div_names empty_class empty_class mz empty_class mz (yb_let u2 (yb_divu mz u1) mz)"
					(raw_here_pure rg_div_set1 empty_is_set empty_is_set raw_set0 empty_is_set raw_set0 raw_set1 raw_pr_set raw_pr_set raw_pr_set empty_is_set e2 d2 p2))
				(f #"ym_false P L (yb_divu mz u1) rg_div_names (pr (yb_bv u8) mz)" rg_div_false)
				(g #"u = ym_state (yb_set rg_div_names u2 (pr (yb_bv u8) mz)) (ym_deps_set empty_class u2 empty_class) empty_class u1 empty_class mz mz → ym_false P L (yb_divu mz u1) rg_div_names (pr (yb_bv u8) mz) → ym_let_step P L M rg_div_names empty_class empty_class mz empty_class mz u2 (yb_divu mz u1) mz u" (rg_let_false raw_pr_set))
				(g2 #"ym_let_step P L M rg_div_names empty_class empty_class mz empty_class mz u2 (yb_divu mz u1) mz u → raw_case P L M rg_div_names empty_class empty_class mz empty_class mz (yb_let u2 (yb_divu mz u1) mz) u" (raw_case_let raw_set2 raw_pr_set raw_set0))
				(e3 #"yb_set rg_div_names u2 (pr (yb_bv u8) mz) = rg_div_end" (raw_set_new raw_set2 raw_pr_set rg_div_pairs (raw_absent_adjoin (raw_absent_adjoin raw_absent_none raw_ne02) raw_ne12)))
				(d3 #"ym_deps_set empty_class u2 empty_class = empty_class" (raw_deps_none raw_pairs_none raw_absent_none))
				(r #"T. → ym_state (yb_set rg_div_names u2 (pr (yb_bv u8) mz)) (ym_deps_set empty_class u2 empty_class) empty_class u1 empty_class mz mz = ym_state rg_div_end empty_class empty_class u1 empty_class mz mz" (by congr))
				(t #"u = ym_state rg_div_end empty_class empty_class u1 empty_class mz mz → ym_state (yb_set rg_div_names u2 (pr (yb_bv u8) mz)) (ym_deps_set empty_class u2 empty_class) empty_class u1 empty_class mz mz = ym_state rg_div_end empty_class empty_class u1 empty_class mz mz → u = ym_state (yb_set rg_div_names u2 (pr (yb_bv u8) mz)) (ym_deps_set empty_class u2 empty_class) empty_class u1 empty_class mz mz" (exp (mEqTrd anl (opsSym anr))))
				(h #"u = ym_state rg_div_end empty_class empty_class u1 empty_class mz mz → T. → raw_case P L M rg_div_names empty_class empty_class mz empty_class mz (yb_let u2 (yb_divu mz u1) mz) u" (by taut f g g2 r t))
				(z #"raw_here P L M B rg_div_names empty_class empty_class mz empty_class mz (yb_let u2 (yb_divu mz u1) mz) → T. → raw_here P L M B rg_div_end empty_class empty_class u1 empty_class mz mz" (!! raw_here_next u rg_div_set empty_is_set empty_is_set raw_set0 empty_is_set raw_set0 raw_pr_set h))
				(tt #"T." tru)
				(by taut a a2 b c z tt)))
		(theorem F rg_div_is_wrong0 ((s g o n set)) #"g = rg_div_end → o = empty_class → n = mz → s = ym_state rg_div_end empty_class empty_class u1 empty_class mz mz → ym_wrong s"
			(proof
				(c #"(g = rg_div_end ∧ o = empty_class) ∧ n = mz → ym_state g o o u1 o n n = ym_state rg_div_end empty_class empty_class u1 empty_class mz mz" (by congr))
				(t #"s = ym_state rg_div_end empty_class empty_class u1 empty_class mz mz → ym_state g o o u1 o n n = ym_state rg_div_end empty_class empty_class u1 empty_class mz mz → s = ym_state g o o u1 o n n" (exp (mEqTrd anl (opsSym anr))))
				(k #"((g = rg_div_end ∧ o = empty_class) ∧ n = mz) ∧ s = ym_state rg_div_end empty_class empty_class u1 empty_class mz mz → s = ym_state g o o u1 o n n" (by taut c t))
				(k2 #"((g = rg_div_end ∧ o = empty_class) ∧ n = mz) ∧ s = ym_state rg_div_end empty_class empty_class u1 empty_class mz mz → ym_wrong s" (by exi k g o o o n n))
				(by taut k2)))
		(theorem F rg_div_is_wrong ((s set)) #"s = ym_state rg_div_end empty_class empty_class u1 empty_class mz mz → ym_wrong s"
			(put-sets '((g . rg_div_end_set) (o . empty_is_set) (n . raw_set0)) 'rg_div_is_wrong0))
		(theorem F pub raw_div_wrong ((P L M B class) (bound s set)) #"pr B (pr mz raw_div) ∈ P → ∃ s (ym_at P L M B s ∧ ym_wrong s)"
			(proof
				(a #"pr B (pr mz raw_div) ∈ P → raw_here P L M B rg_div_end empty_class empty_class u1 empty_class mz mz" rg_at_div)
				(b #"raw_here P L M B rg_div_end empty_class empty_class u1 empty_class mz mz → ∃ s (s = ym_state rg_div_end empty_class empty_class u1 empty_class mz mz ∧ ym_at P L M B s)" Lid)
				(w #"s = ym_state rg_div_end empty_class empty_class u1 empty_class mz mz → ym_wrong s" rg_div_is_wrong)
				(k #"s = ym_state rg_div_end empty_class empty_class u1 empty_class mz mz ∧ ym_at P L M B s → ym_at P L M B s ∧ ym_wrong s" (by taut w))
				(k2 #"∃ s (s = ym_state rg_div_end empty_class empty_class u1 empty_class mz mz ∧ ym_at P L M B s) → ∃ s (ym_at P L M B s ∧ ym_wrong s)" (!! eximi s k))
				(by taut a b k2)))
		# --Undefined behaviour of the program of 1 block, by a thread that is stuck or wrong before its first event
		(theorem F rg_has ((bound x set) (A class) (G wff) (p (wff x)) (ha #"is_set A") (h #"x = A → G → p")) #"G → ∃ x p"
			(proof
				(a #"G → x = A → p" (by taut h))
				(b #"G → ∃ x x = A → ∃ x p" (!! eximd x a))
				(d #"is_set A → ∃ x x = A" Lid)
				(by taut ha b d)))
		(theorem F rg_ub1 ((K M class) (bound l g t b s set) (w #"ym_wf (raw_prog K) raw_threads M"))
			#"∃ s (ym_thread_at (raw_prog K) raw_layout M empty_class u1 mz s ∧ (ym_stuck (raw_prog K) raw_layout M s ∨ ym_wrong s)) → ∃ l ∃ g ((yb_layout (raw_prog K) l ∧ ym_runs (raw_prog K) l raw_threads M g) ∧ ((raw_ub g ∨ raw_reuse g ym_shared ∨ ym_loose g M) ∨ ∃ t ∃ b ∃ s (pair t b ∈ raw_threads ∧ ym_thread_at (raw_prog K) l (ym_ever g M) g t b s ∧ (ym_stuck (raw_prog K) l (ym_ever g M) s ∨ ym_wrong s))))"
			(proof
				(r #"ym_wf (raw_prog K) raw_threads M → ym_runs (raw_prog K) raw_layout raw_threads M empty_class" raw_runs_empty)
				(y #"yb_layout (raw_prog K) raw_layout" raw_prog_layout)
				(m #"pair t b ∈ raw_threads ↔ t = u1 ∧ b = mz" (rg_one raw_set0))
				(c1 #"l = raw_layout ∧ g = empty_class → (yb_layout (raw_prog K) l ↔ yb_layout (raw_prog K) raw_layout)" (by congr))
				(c2 #"l = raw_layout ∧ g = empty_class → (ym_runs (raw_prog K) l raw_threads M g ↔ ym_runs (raw_prog K) raw_layout raw_threads M empty_class)" (by congr))
				(e1 #"g = empty_class → ym_ever g M = ym_ever empty_class M" (by congr))
				(e2 #"ym_ever empty_class M = M" rg_ever_empty)
				(e3 #"ym_ever g M = ym_ever empty_class M → ym_ever empty_class M = M → ym_ever g M = M" Teqtr)
				(c3 #"((l = raw_layout ∧ g = empty_class) ∧ (t = u1 ∧ b = mz)) ∧ ym_ever g M = M → (ym_thread_at (raw_prog K) l (ym_ever g M) g t b s ↔ ym_thread_at (raw_prog K) raw_layout M empty_class u1 mz s)" (by congr))
				(c4 #"l = raw_layout ∧ ym_ever g M = M → (ym_stuck (raw_prog K) l (ym_ever g M) s ↔ ym_stuck (raw_prog K) raw_layout M s)" (by congr))
				(k #"(l = raw_layout ∧ g = empty_class) ∧ (t = u1 ∧ b = mz) → ym_thread_at (raw_prog K) raw_layout M empty_class u1 mz s ∧ (ym_stuck (raw_prog K) raw_layout M s ∨ ym_wrong s) → pair t b ∈ raw_threads ∧ ym_thread_at (raw_prog K) l (ym_ever g M) g t b s ∧ (ym_stuck (raw_prog K) l (ym_ever g M) s ∨ ym_wrong s)" (by taut m e1 e2 e3 c3 c4))
				(k1 #"(l = raw_layout ∧ g = empty_class) ∧ (t = u1 ∧ b = mz) → ∃ s (ym_thread_at (raw_prog K) raw_layout M empty_class u1 mz s ∧ (ym_stuck (raw_prog K) raw_layout M s ∨ ym_wrong s)) → ∃ s (pair t b ∈ raw_threads ∧ ym_thread_at (raw_prog K) l (ym_ever g M) g t b s ∧ (ym_stuck (raw_prog K) l (ym_ever g M) s ∨ ym_wrong s))" (!! eximd s k))
				(h1 #"b = mz → ((l = raw_layout ∧ g = empty_class) ∧ t = u1) ∧ ∃ s (ym_thread_at (raw_prog K) raw_layout M empty_class u1 mz s ∧ (ym_stuck (raw_prog K) raw_layout M s ∨ ym_wrong s)) → ∃ s (pair t b ∈ raw_threads ∧ ym_thread_at (raw_prog K) l (ym_ever g M) g t b s ∧ (ym_stuck (raw_prog K) l (ym_ever g M) s ∨ ym_wrong s))" (by taut k1))
				(k2 #"((l = raw_layout ∧ g = empty_class) ∧ t = u1) ∧ ∃ s (ym_thread_at (raw_prog K) raw_layout M empty_class u1 mz s ∧ (ym_stuck (raw_prog K) raw_layout M s ∨ ym_wrong s)) → ∃ b ∃ s (pair t b ∈ raw_threads ∧ ym_thread_at (raw_prog K) l (ym_ever g M) g t b s ∧ (ym_stuck (raw_prog K) l (ym_ever g M) s ∨ ym_wrong s))" (!! rg_has b raw_set0 h1))
				(h2 #"t = u1 → (l = raw_layout ∧ g = empty_class) ∧ ∃ s (ym_thread_at (raw_prog K) raw_layout M empty_class u1 mz s ∧ (ym_stuck (raw_prog K) raw_layout M s ∨ ym_wrong s)) → ∃ b ∃ s (pair t b ∈ raw_threads ∧ ym_thread_at (raw_prog K) l (ym_ever g M) g t b s ∧ (ym_stuck (raw_prog K) l (ym_ever g M) s ∨ ym_wrong s))" (by taut k2))
				(k3 #"(l = raw_layout ∧ g = empty_class) ∧ ∃ s (ym_thread_at (raw_prog K) raw_layout M empty_class u1 mz s ∧ (ym_stuck (raw_prog K) raw_layout M s ∨ ym_wrong s)) → ∃ t ∃ b ∃ s (pair t b ∈ raw_threads ∧ ym_thread_at (raw_prog K) l (ym_ever g M) g t b s ∧ (ym_stuck (raw_prog K) l (ym_ever g M) s ∨ ym_wrong s))" (!! rg_has t raw_set1 h2))
				(h4 #"g = empty_class → l = raw_layout ∧ ∃ s (ym_thread_at (raw_prog K) raw_layout M empty_class u1 mz s ∧ (ym_stuck (raw_prog K) raw_layout M s ∨ ym_wrong s)) → (yb_layout (raw_prog K) l ∧ ym_runs (raw_prog K) l raw_threads M g) ∧ ((raw_ub g ∨ raw_reuse g ym_shared ∨ ym_loose g M) ∨ ∃ t ∃ b ∃ s (pair t b ∈ raw_threads ∧ ym_thread_at (raw_prog K) l (ym_ever g M) g t b s ∧ (ym_stuck (raw_prog K) l (ym_ever g M) s ∨ ym_wrong s)))" (by taut w r y c1 c2 k3))
				(k4 #"l = raw_layout ∧ ∃ s (ym_thread_at (raw_prog K) raw_layout M empty_class u1 mz s ∧ (ym_stuck (raw_prog K) raw_layout M s ∨ ym_wrong s)) → ∃ g ((yb_layout (raw_prog K) l ∧ ym_runs (raw_prog K) l raw_threads M g) ∧ ((raw_ub g ∨ raw_reuse g ym_shared ∨ ym_loose g M) ∨ ∃ t ∃ b ∃ s (pair t b ∈ raw_threads ∧ ym_thread_at (raw_prog K) l (ym_ever g M) g t b s ∧ (ym_stuck (raw_prog K) l (ym_ever g M) s ∨ ym_wrong s))))" (!! rg_has g empty_is_set h4))
				(h5 #"l = raw_layout → ∃ s (ym_thread_at (raw_prog K) raw_layout M empty_class u1 mz s ∧ (ym_stuck (raw_prog K) raw_layout M s ∨ ym_wrong s)) → ∃ g ((yb_layout (raw_prog K) l ∧ ym_runs (raw_prog K) l raw_threads M g) ∧ ((raw_ub g ∨ raw_reuse g ym_shared ∨ ym_loose g M) ∨ ∃ t ∃ b ∃ s (pair t b ∈ raw_threads ∧ ym_thread_at (raw_prog K) l (ym_ever g M) g t b s ∧ (ym_stuck (raw_prog K) l (ym_ever g M) s ∨ ym_wrong s))))" (by taut k4))
				(!! rg_has l rg_layout_set h5)))
		(theorem F rg_ub ((K M G D C E K2 class) (bound s set) (w #"ym_wf (raw_prog K) raw_threads M")
				(hg #"is_set G") (hd #"is_set D") (hc #"is_set C") (he #"is_set E") (hk #"is_set K2")
				(h #"raw_here (raw_prog K) raw_layout M mz G D C E empty_class mz K2")
				(q #"s = ym_state G D C E empty_class mz K2 → ym_stuck (raw_prog K) raw_layout M s ∨ ym_wrong s"))
			#"ym_ub (raw_prog K) raw_threads M"
			(proof
				(t #"s = ym_state G D C E empty_class mz K2 ∧ ym_at (raw_prog K) raw_layout M mz s → ym_thread_at (raw_prog K) raw_layout M empty_class u1 mz s" (rg_thread hg hd hc he empty_is_set raw_set0 hk empty_is_set raw_fits_empty))
				(u #"∃ s (ym_thread_at (raw_prog K) raw_layout M empty_class u1 mz s ∧ (ym_stuck (raw_prog K) raw_layout M s ∨ ym_wrong s)) → ym_ub (raw_prog K) raw_threads M" (!! rg_ub1 l g t1 b s w))
				(k #"s = ym_state G D C E empty_class mz K2 ∧ ym_at (raw_prog K) raw_layout M mz s → ym_thread_at (raw_prog K) raw_layout M empty_class u1 mz s ∧ (ym_stuck (raw_prog K) raw_layout M s ∨ ym_wrong s)" (by taut q t))
				(d #"raw_here (raw_prog K) raw_layout M mz G D C E empty_class mz K2 → ∃ s (s = ym_state G D C E empty_class mz K2 ∧ ym_at (raw_prog K) raw_layout M mz s)" Lid)
				(k2 #"∃ s (s = ym_state G D C E empty_class mz K2 ∧ ym_at (raw_prog K) raw_layout M mz s) → ∃ s (ym_thread_at (raw_prog K) raw_layout M empty_class u1 mz s ∧ (ym_stuck (raw_prog K) raw_layout M s ∨ ym_wrong s))" (!! eximi s k))
				(by taut h d k2 u)))
		(theorem F pub raw_div_ub () #"ym_ub (raw_prog raw_div) raw_threads raw_mem"
			(proof
				(h #"raw_here (raw_prog raw_div) raw_layout raw_mem mz rg_div_end empty_class empty_class u1 empty_class mz mz" (ax_mp rg_prog_has rg_at_div))
				(w #"s = ym_state rg_div_end empty_class empty_class u1 empty_class mz mz → ym_wrong s" rg_div_is_wrong)
				(q #"s = ym_state rg_div_end empty_class empty_class u1 empty_class mz mz → ym_stuck (raw_prog raw_div) raw_layout raw_mem s ∨ ym_wrong s" (by taut w))
				(!! rg_ub s (raw_prog_wf raw_pr_set) rg_div_end_set empty_is_set empty_is_set raw_set1 raw_set0 h q)))
		(theorem F pub raw_unmapped_wf () #"ym_wf (raw_prog raw_block) raw_threads empty_class"
			(proof
				(n #"¬ p ∈ empty_class" in_empty)
				(h #"p ∈ empty_class → ∃ a ∃ v (p = pair a v ∧ word_below word_mod64 a ∧ word_below word_mod8 v ∧ value_defined empty_class a)" (by taut n))
				(!! rg_wf_mem p a v raw_pr_set h)))
		(theorem F pub raw_unmapped_ub () #"ym_ub (raw_prog raw_block) raw_threads empty_class"
			(proof
				(h #"raw_here (raw_prog raw_block) raw_layout empty_class mz raw_names0 empty_class empty_class mz empty_class mz raw_rest" (ax_mp rg_prog_has raw_at_consts))
				(w #"s = ym_state raw_names0 empty_class empty_class mz empty_class mz raw_rest → ym_stuck (raw_prog raw_block) raw_layout empty_class s" raw_rest_stuck)
				(q #"s = ym_state raw_names0 empty_class empty_class mz empty_class mz raw_rest → ym_stuck (raw_prog raw_block) raw_layout empty_class s ∨ ym_wrong s" (by taut w))
				(!! rg_ub s raw_unmapped_wf raw_is0 empty_is_set empty_is_set raw_set0 raw_pr_set h q)))
		# --Atomic accesses
		(def F pub raw_word_rest () class #"yb_do (ym_store mz u8 u8 u1 ord_rel) (yb_let u2 (ym_load mz u8 u8 ord_acq) mz)")
		(def F pub raw_word_block ((A class)) class #"yb_let mz (yb_const u40 A) (yb_let u1 (yb_const u40 u1) raw_word_rest)")
		(def F pub raw_word_names ((A class)) class #"adjoin_class (adjoin_class empty_class (pair mz (pr (yb_bv u40) A))) (pair u1 (pr (yb_bv u40) u1))")
		(def F local rg_word_wrote () class #"ym_action (ym_label kind_write (ym_word u8 u8) ord_rel u1) empty_class empty_class empty_class")
		(def F local rg_word_read () class #"ym_action (ym_label kind_read (ym_word u8 u8) ord_acq u1) empty_class empty_class empty_class")
		(def F local rg_word_actions1 () class #"adjoin_class empty_class (pair mz rg_word_wrote)")
		(def F pub raw_word_actions () class
			#"adjoin_class (adjoin_class empty_class (pair mz (ym_action (ym_label kind_write (ym_word u8 u8) ord_rel u1) empty_class empty_class empty_class))) (pair u1 (ym_action (ym_label kind_read (ym_word u8 u8) ord_acq u1) empty_class empty_class empty_class))")
		(theorem F rg_word_names_set ((A class)) #"is_set (raw_word_names A)" '(ax_mp (ax_mp empty_is_set ym_adjoin_set) ym_adjoin_set))
		(theorem F rg_word_pairs1 ((V class)) #"raw_pairs (adjoin_class empty_class (pair mz (pr (yb_bv u40) V)))" '(raw_pairs_adjoin raw_set0 raw_pr_set raw_pairs_none))
		(theorem F rg_word_pairs ((A class)) #"raw_pairs (raw_word_names A)" '(raw_pairs_adjoin raw_set1 raw_pr_set rg_word_pairs1))
		# Behind the 2 constants
		(theorem F rg_at_names ((P L M B A K class) (hk #"is_set K") (ha #"is_set A") (hb #"yb_bits u40 A"))
			#"pr B (pr mz (yb_let mz (yb_const u40 A) (yb_let u1 (yb_const u40 u1) K))) ∈ P → raw_here P L M B (raw_word_names A) empty_class empty_class mz empty_class mz K"
			(proof
				(a #"pr B (pr mz (yb_let mz (yb_const u40 A) (yb_let u1 (yb_const u40 u1) K))) ∈ P → raw_here P L M B empty_class empty_class empty_class mz empty_class mz (yb_let mz (yb_const u40 A) (yb_let u1 (yb_const u40 u1) K))" (raw_here_start raw_pr_set))
				(a2 #"raw_here P L M B empty_class empty_class empty_class mz empty_class mz (yb_let mz (yb_const u40 A) (yb_let u1 (yb_const u40 u1) K)) → raw_here P L M B empty_class empty_class empty_class mz empty_class mz (yb_let mz (yb_const u40 A) (yb_let u1 (yb_const u40 u1) K))" Lid)
				(p1 #"ym_pure P L (yb_const u40 A) empty_class empty_class (pr (yb_bv u40) A) empty_class" (ax_mp hb (raw_const raw_set40 ha)))
				(e1 #"yb_set empty_class mz (pr (yb_bv u40) A) = adjoin_class empty_class (pair mz (pr (yb_bv u40) A))" (raw_set_new raw_set0 raw_pr_set raw_pairs_none raw_absent_none))
				(d1 #"ym_deps_set empty_class mz empty_class = empty_class" (raw_deps_none raw_pairs_none raw_absent_none))
				(b #"raw_here P L M B empty_class empty_class empty_class mz empty_class mz (yb_let mz (yb_const u40 A) (yb_let u1 (yb_const u40 u1) K)) → raw_here P L M B (adjoin_class empty_class (pair mz (pr (yb_bv u40) A))) empty_class empty_class mz empty_class mz (yb_let u1 (yb_const u40 u1) K)"
					(raw_here_pure empty_is_set empty_is_set empty_is_set raw_set0 empty_is_set raw_set0 raw_set0 raw_pr_set raw_pr_set raw_pr_set empty_is_set e1 d1 p1))
				(p2 #"ym_pure P L (yb_const u40 u1) (adjoin_class empty_class (pair mz (pr (yb_bv u40) A))) empty_class (pr (yb_bv u40) u1) empty_class" (ax_mp raw_bits_word (raw_const raw_set40 raw_set1)))
				(e2 #"yb_set (adjoin_class empty_class (pair mz (pr (yb_bv u40) A))) u1 (pr (yb_bv u40) u1) = raw_word_names A" (raw_set_new raw_set1 raw_pr_set rg_word_pairs1 (raw_absent_adjoin raw_absent_none raw_ne01)))
				(d2 #"ym_deps_set empty_class u1 empty_class = empty_class" (raw_deps_none raw_pairs_none raw_absent_none))
				(c #"raw_here P L M B (adjoin_class empty_class (pair mz (pr (yb_bv u40) A))) empty_class empty_class mz empty_class mz (yb_let u1 (yb_const u40 u1) K) → raw_here P L M B (raw_word_names A) empty_class empty_class mz empty_class mz K"
					(raw_here_pure (ax_mp empty_is_set ym_adjoin_set) empty_is_set empty_is_set raw_set0 empty_is_set raw_set0 raw_set1 raw_pr_set hk raw_pr_set empty_is_set e2 d2 p2))
				(by taut a a2 b c)))
		(theorem F rg_at_word ((P L M B A class) (ha #"is_set A") (hb #"yb_bits u40 A"))
			#"pr B (pr mz (raw_word_block A)) ∈ P → raw_here P L M B (raw_word_names A) empty_class empty_class mz empty_class mz raw_word_rest"
			(proof
				(a #"pr B (pr mz (yb_let mz (yb_const u40 A) (yb_let u1 (yb_const u40 u1) raw_word_rest))) ∈ P → raw_here P L M B (raw_word_names A) empty_class empty_class mz empty_class mz raw_word_rest" (rg_at_names raw_pr_set ha hb))
				a))
		(theorem F rg_word_action ((T P K O X D A C class) (n #"¬ O = ord_na")) #"ym_actions T P K O X D A C (bytes_one (ym_action (ym_label T (ym_word P K) O X) D A C)) u1"
			(proof
				(i #"u1 = u1" mEqId)
				(e #"bytes_one (ym_action (ym_label T (ym_word P K) O X) D A C) = bytes_one (ym_action (ym_label T (ym_word P K) O X) D A C)" mEqId)
				(r #"(O = ord_na ∧ u1 = K ∧ bytes_one (ym_action (ym_label T (ym_word P K) O X) D A C) = ym_octets T P K O X D A C) ∨ (¬ O = ord_na ∧ u1 = u1 ∧ bytes_one (ym_action (ym_label T (ym_word P K) O X) D A C) = bytes_one (ym_action (ym_label T (ym_word P K) O X) D A C)) → ym_actions T P K O X D A C (bytes_one (ym_action (ym_label T (ym_word P K) O X) D A C)) u1" Lid)
				(by taut n i e r)))
		(theorem F rg_word_access ((O class)) #"ym_access u8 u8 u8 O"
			(proof
				(f #"pNat n → finiteNat n" lit_fin)
				(n1 #"n = u1 → (pNat n ↔ pNat u1)" (by congr))
				(n2 #"pNat u1" (by lia))
				(m1 #"n = u1 → pMul u8 n = pMul u8 u1" (by congr))
				(m2 #"pMul u8 u1 = u8" (by lia))
				(m3 #"pMul u8 n = pMul u8 u1 → pMul u8 u1 = u8 → pMul u8 n = u8" Teqtr)
				(m4 #"pMul u8 n = u8 → u8 = pMul u8 n" Teqcom)
				(g #"n = u1 → finiteNat n ∧ u8 = pMul u8 n" (by taut f n1 n2 m1 m2 m3 m4))
				(g2 #"n = u1 → ∃ m (finiteNat m ∧ u8 = pMul u8 m)" (by exi g n))
				(g3 #"∃ m (finiteNat m ∧ u8 = pMul u8 m)" (ax_mp raw_set1 (!! eex n g2)))
				(l #"¬ paLT word_mod64 (pAdd u8 u8)" (by lia))
				(e #"u8 = u8" mEqId)
				(s #"u8 = u8 → ym_size u8" orr)
				(r #"(ym_size u8 ∧ ym_size u8) ∧ (¬ O = ord_na → u8 = u8) ∧ ∃ m (finiteNat m ∧ u8 = pMul u8 m) ∧ ¬ paLT word_mod64 (pAdd u8 u8) → ym_access u8 u8 u8 O" Lid)
				(by taut g3 l e s r)))
		(theorem F rg_word_width () #"pMul u8 u8 = u40" (proof (by lia)))
		(theorem F rg_rel_atomic () #"¬ ord_rel = ord_na" (proof (by lia)))
		(theorem F rg_acq_atomic () #"¬ ord_acq = ord_na" (proof (by lia)))
		(theorem F rg_rel_set () #"is_set ord_rel" (succ-set 3))
		(theorem F rg_acq_set () #"is_set ord_acq" (succ-set 2))
		(theorem F rg_word_address ((A class)) #"yb_at (raw_word_names A) mz (yb_bv u40) A" (proof (a #"pr mz (pr (yb_bv u40) A) ∈ raw_word_names A" (raw_still (raw_last ym_pair_set))) a))
		(theorem F rg_word_value ((A class)) #"yb_at (raw_word_names A) u1 (yb_bv u40) u1" (proof (a #"pr u1 (pr (yb_bv u40) u1) ∈ raw_word_names A" (raw_last ym_pair_set)) a))
		(theorem F rg_word_stores ((M class)) #"ym_mapped M u8 u8 → raw_stores M (raw_word_names u8) empty_class empty_class mz u8 u8 u1 ord_rel u8 u1 (bytes_one rg_word_wrote) u1"
			(proof
				(w #"pMul u8 u8 = u40" rg_word_width)
				(a #"yb_at (raw_word_names u8) mz (yb_bv u40) u8" rg_word_address)
				(v #"yb_at (raw_word_names u8) u1 (yb_bv u40) u1" rg_word_value)
				(v1 #"T. → (yb_at (raw_word_names u8) u1 (yb_bv (pMul u8 u8)) u1 ↔ yb_at (raw_word_names u8) u1 (yb_bv u40) u1)" (by congr))
				(b #"yb_bits u40 u1" raw_bits_word)
				(b1 #"T. → (yb_bits (pMul u8 u8) u1 ↔ yb_bits u40 u1)" (by congr))
				(x #"ym_access u8 u8 u8 ord_rel" rg_word_access)
				(o #"ord_rel = ord_rel" mEqId)
				(d1 #"ym_deps empty_class u1 = empty_class" raw_no_deps)
				(d0 #"ym_deps empty_class mz = empty_class" raw_no_deps)
				(c #"ym_actions kind_write u8 u8 ord_rel u1 empty_class empty_class empty_class (bytes_one rg_word_wrote) u1" (rg_word_action rg_rel_atomic))
				(c1 #"T. → (ym_actions kind_write u8 u8 ord_rel u1 (ym_deps empty_class u1) (ym_deps empty_class mz) empty_class (bytes_one rg_word_wrote) u1 ↔ ym_actions kind_write u8 u8 ord_rel u1 empty_class empty_class empty_class (bytes_one rg_word_wrote) u1)" (by congr))
				(by taut a v v1 b b1 x o c c1 (ym_store_order ord_rel) (raw_stores M (raw_word_names u8) empty_class empty_class mz u8 u8 u1 ord_rel u8 u1 (bytes_one rg_word_wrote) u1))))
		(theorem F rg_word_loads ((M class)) #"ym_mapped M u8 u8 → raw_loads M (raw_word_names u8) empty_class empty_class mz u8 u8 ord_acq u8 u1 (bytes_one rg_word_read) u1"
			(proof
				(w #"pMul u8 u8 = u40" rg_word_width)
				(a #"yb_at (raw_word_names u8) mz (yb_bv u40) u8" rg_word_address)
				(b #"yb_bits u40 u1" raw_bits_word)
				(b1 #"T. → (yb_bits (pMul u8 u8) u1 ↔ yb_bits u40 u1)" (by congr))
				(x #"ym_access u8 u8 u8 ord_acq" rg_word_access)
				(o #"ord_acq = ord_acq" mEqId)
				(d0 #"ym_deps empty_class mz = empty_class" raw_no_deps)
				(c #"ym_actions kind_read u8 u8 ord_acq u1 empty_class empty_class empty_class (bytes_one rg_word_read) u1" (rg_word_action rg_acq_atomic))
				(c1 #"T. → (ym_actions kind_read u8 u8 ord_acq u1 empty_class (ym_deps empty_class mz) empty_class (bytes_one rg_word_read) u1 ↔ ym_actions kind_read u8 u8 ord_acq u1 empty_class empty_class empty_class (bytes_one rg_word_read) u1)" (by congr))
				(by taut a b b1 x o c c1 (ym_load_order ord_acq) (raw_loads M (raw_word_names u8) empty_class empty_class mz u8 u8 ord_acq u8 u1 (bytes_one rg_word_read) u1))))
		(theorem F rg_word_store ((P L M B class))
			#"ym_mapped M u8 u8 → raw_here P L M B (raw_word_names u8) empty_class empty_class mz empty_class mz raw_word_rest → raw_here P L M B (raw_word_names u8) empty_class empty_class mz rg_word_actions1 u1 (yb_let u2 (ym_load mz u8 u8 ord_acq) mz)"
			(proof
				(f #"ym_mapped M u8 u8 → raw_stores M (raw_word_names u8) empty_class empty_class mz u8 u8 u1 ord_rel u8 u1 (bytes_one rg_word_wrote) u1" rg_word_stores)
				(a #"u = ym_state (raw_word_names u8) empty_class empty_class mz (bytes_cat empty_class mz (bytes_one rg_word_wrote)) (pAdd mz u1) (yb_let u2 (ym_load mz u8 u8 ord_acq) mz) → raw_stores M (raw_word_names u8) empty_class empty_class mz u8 u8 u1 ord_rel u8 u1 (bytes_one rg_word_wrote) u1 → ym_do_step M (raw_word_names u8) empty_class empty_class mz empty_class mz (ym_store mz u8 u8 u1 ord_rel) (yb_let u2 (ym_load mz u8 u8 ord_acq) mz) u"
					(raw_do_store raw_set0 raw_set8 raw_set8 raw_set1 rg_rel_set raw_set8 raw_set1 (raw_one_set ym_action_set) raw_set1))
				(b #"ym_do_step M (raw_word_names u8) empty_class empty_class mz empty_class mz (ym_store mz u8 u8 u1 ord_rel) (yb_let u2 (ym_load mz u8 u8 ord_acq) mz) u → raw_case P L M (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_do (ym_store mz u8 u8 u1 ord_rel) (yb_let u2 (ym_load mz u8 u8 ord_acq) mz)) u" (raw_case_do raw_pr_set raw_pr_set))
				(e1 #"bytes_cat empty_class mz (bytes_one rg_word_wrote) = rg_word_actions1" (raw_cat_one pZeroNat ym_action_set raw_pairs_none))
				(e2 #"pAdd mz u1 = u1" (by lia))
				(r #"T. → ym_state (raw_word_names u8) empty_class empty_class mz (bytes_cat empty_class mz (bytes_one rg_word_wrote)) (pAdd mz u1) (yb_let u2 (ym_load mz u8 u8 ord_acq) mz) = ym_state (raw_word_names u8) empty_class empty_class mz rg_word_actions1 u1 (yb_let u2 (ym_load mz u8 u8 ord_acq) mz)" (by congr))
				(t #"u = ym_state (raw_word_names u8) empty_class empty_class mz rg_word_actions1 u1 (yb_let u2 (ym_load mz u8 u8 ord_acq) mz) → ym_state (raw_word_names u8) empty_class empty_class mz (bytes_cat empty_class mz (bytes_one rg_word_wrote)) (pAdd mz u1) (yb_let u2 (ym_load mz u8 u8 ord_acq) mz) = ym_state (raw_word_names u8) empty_class empty_class mz rg_word_actions1 u1 (yb_let u2 (ym_load mz u8 u8 ord_acq) mz) → u = ym_state (raw_word_names u8) empty_class empty_class mz (bytes_cat empty_class mz (bytes_one rg_word_wrote)) (pAdd mz u1) (yb_let u2 (ym_load mz u8 u8 ord_acq) mz)" (exp (mEqTrd anl (opsSym anr))))
				(h #"u = ym_state (raw_word_names u8) empty_class empty_class mz rg_word_actions1 u1 (yb_let u2 (ym_load mz u8 u8 ord_acq) mz) → ym_mapped M u8 u8 → raw_case P L M (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_do (ym_store mz u8 u8 u1 ord_rel) (yb_let u2 (ym_load mz u8 u8 ord_acq) mz)) u" (by taut f a b r t))
				(z #"raw_here P L M B (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_do (ym_store mz u8 u8 u1 ord_rel) (yb_let u2 (ym_load mz u8 u8 ord_acq) mz)) → ym_mapped M u8 u8 → raw_here P L M B (raw_word_names u8) empty_class empty_class mz rg_word_actions1 u1 (yb_let u2 (ym_load mz u8 u8 ord_acq) mz)" (!! raw_here_next u rg_word_names_set empty_is_set empty_is_set raw_set0 empty_is_set raw_set0 raw_pr_set h))
				(d #"raw_here P L M B (raw_word_names u8) empty_class empty_class mz empty_class mz raw_word_rest → raw_here P L M B (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_do (ym_store mz u8 u8 u1 ord_rel) (yb_let u2 (ym_load mz u8 u8 ord_acq) mz))" Lid)
				(by taut z d)))
		(theorem F rg_word_load ((P L M B class))
			#"ym_mapped M u8 u8 → raw_here P L M B (raw_word_names u8) empty_class empty_class mz rg_word_actions1 u1 (yb_let u2 (ym_load mz u8 u8 ord_acq) mz) → raw_here P L M B (adjoin_class (raw_word_names u8) (pair u2 (pr (yb_bv u40) u1))) (adjoin_class empty_class (pair u2 u1)) empty_class mz raw_word_actions u2 mz"
			(proof
				(f #"ym_mapped M u8 u8 → raw_loads M (raw_word_names u8) empty_class empty_class mz u8 u8 ord_acq u8 u1 (bytes_one rg_word_read) u1" rg_word_loads)
				(a #"u = ym_state (yb_set (raw_word_names u8) u2 (pr (yb_bv (pMul u8 u8)) u1)) (ym_deps_set empty_class u2 (ym_new u1 u1)) empty_class mz (bytes_cat rg_word_actions1 u1 (bytes_one rg_word_read)) (pAdd u1 u1) mz → raw_loads M (raw_word_names u8) empty_class empty_class mz u8 u8 ord_acq u8 u1 (bytes_one rg_word_read) u1 → ym_let_step P L M (raw_word_names u8) empty_class empty_class mz rg_word_actions1 u1 u2 (ym_load mz u8 u8 ord_acq) mz u"
					(raw_let_load raw_set0 raw_set8 raw_set8 rg_acq_set raw_set8 raw_set1 (raw_one_set ym_action_set) raw_set1))
				(b #"ym_let_step P L M (raw_word_names u8) empty_class empty_class mz rg_word_actions1 u1 u2 (ym_load mz u8 u8 ord_acq) mz u → raw_case P L M (raw_word_names u8) empty_class empty_class mz rg_word_actions1 u1 (yb_let u2 (ym_load mz u8 u8 ord_acq) mz) u" (raw_case_let raw_set2 raw_pr_set raw_set0))
				(w #"pMul u8 u8 = u40" rg_word_width)
				(g1 #"T. → yb_set (raw_word_names u8) u2 (pr (yb_bv (pMul u8 u8)) u1) = yb_set (raw_word_names u8) u2 (pr (yb_bv u40) u1)" (by congr))
				(g2 #"yb_set (raw_word_names u8) u2 (pr (yb_bv u40) u1) = adjoin_class (raw_word_names u8) (pair u2 (pr (yb_bv u40) u1))" (raw_set_new raw_set2 raw_pr_set rg_word_pairs (raw_absent_adjoin (raw_absent_adjoin raw_absent_none raw_ne02) raw_ne12)))
				(g3 #"yb_set (raw_word_names u8) u2 (pr (yb_bv (pMul u8 u8)) u1) = adjoin_class (raw_word_names u8) (pair u2 (pr (yb_bv u40) u1))" (ax_mp tru (mEqTrd g1 (La1i g2))))
				(e0 #"ym_deps_set empty_class u2 (ym_new u1 u1) = adjoin_class empty_class (pair u2 u1)" (raw_deps_one raw_set2 raw_set1 raw_new_one raw_pairs_none raw_absent_none))
				(e1 #"bytes_cat rg_word_actions1 u1 (bytes_one rg_word_read) = raw_word_actions" (raw_cat_one tu1 ym_action_set (raw_pairs_adjoin raw_set0 ym_action_set raw_pairs_none)))
				(e2 #"pAdd u1 u1 = u2" (by lia))
				(r #"T. → ym_state (yb_set (raw_word_names u8) u2 (pr (yb_bv (pMul u8 u8)) u1)) (ym_deps_set empty_class u2 (ym_new u1 u1)) empty_class mz (bytes_cat rg_word_actions1 u1 (bytes_one rg_word_read)) (pAdd u1 u1) mz = ym_state (adjoin_class (raw_word_names u8) (pair u2 (pr (yb_bv u40) u1))) (adjoin_class empty_class (pair u2 u1)) empty_class mz raw_word_actions u2 mz" (by congr))
				(t #"u = ym_state (adjoin_class (raw_word_names u8) (pair u2 (pr (yb_bv u40) u1))) (adjoin_class empty_class (pair u2 u1)) empty_class mz raw_word_actions u2 mz → ym_state (yb_set (raw_word_names u8) u2 (pr (yb_bv (pMul u8 u8)) u1)) (ym_deps_set empty_class u2 (ym_new u1 u1)) empty_class mz (bytes_cat rg_word_actions1 u1 (bytes_one rg_word_read)) (pAdd u1 u1) mz = ym_state (adjoin_class (raw_word_names u8) (pair u2 (pr (yb_bv u40) u1))) (adjoin_class empty_class (pair u2 u1)) empty_class mz raw_word_actions u2 mz → u = ym_state (yb_set (raw_word_names u8) u2 (pr (yb_bv (pMul u8 u8)) u1)) (ym_deps_set empty_class u2 (ym_new u1 u1)) empty_class mz (bytes_cat rg_word_actions1 u1 (bytes_one rg_word_read)) (pAdd u1 u1) mz" (exp (mEqTrd anl (opsSym anr))))
				(h #"u = ym_state (adjoin_class (raw_word_names u8) (pair u2 (pr (yb_bv u40) u1))) (adjoin_class empty_class (pair u2 u1)) empty_class mz raw_word_actions u2 mz → ym_mapped M u8 u8 → raw_case P L M (raw_word_names u8) empty_class empty_class mz rg_word_actions1 u1 (yb_let u2 (ym_load mz u8 u8 ord_acq) mz) u" (by taut f a b r t))
				(z #"raw_here P L M B (raw_word_names u8) empty_class empty_class mz rg_word_actions1 u1 (yb_let u2 (ym_load mz u8 u8 ord_acq) mz) → ym_mapped M u8 u8 → raw_here P L M B (adjoin_class (raw_word_names u8) (pair u2 (pr (yb_bv u40) u1))) (adjoin_class empty_class (pair u2 u1)) empty_class mz raw_word_actions u2 mz" (!! raw_here_next u rg_word_names_set empty_is_set empty_is_set raw_set0 (ax_mp empty_is_set ym_adjoin_set) raw_set1 raw_pr_set h))
				(by taut z)))
		(theorem F pub raw_word_ends ((P L M B class) (bound s set))
			#"pr B (pr mz (raw_word_block u8)) ∈ P ∧ ym_mapped M u8 u8 → ∃ s (s = ym_state (adjoin_class (raw_word_names u8) (pair u2 (pr (yb_bv u40) u1))) (adjoin_class empty_class (pair u2 u1)) empty_class mz raw_word_actions u2 mz ∧ ym_at P L M B s)"
			(proof
				(a #"pr B (pr mz (raw_word_block u8)) ∈ P → raw_here P L M B (raw_word_names u8) empty_class empty_class mz empty_class mz raw_word_rest" (rg_at_word raw_set8 raw_bits_address))
				(b #"ym_mapped M u8 u8 → raw_here P L M B (raw_word_names u8) empty_class empty_class mz empty_class mz raw_word_rest → raw_here P L M B (raw_word_names u8) empty_class empty_class mz rg_word_actions1 u1 (yb_let u2 (ym_load mz u8 u8 ord_acq) mz)" rg_word_store)
				(c #"ym_mapped M u8 u8 → raw_here P L M B (raw_word_names u8) empty_class empty_class mz rg_word_actions1 u1 (yb_let u2 (ym_load mz u8 u8 ord_acq) mz) → raw_here P L M B (adjoin_class (raw_word_names u8) (pair u2 (pr (yb_bv u40) u1))) (adjoin_class empty_class (pair u2 u1)) empty_class mz raw_word_actions u2 mz" rg_word_load)
				(d #"raw_here P L M B (adjoin_class (raw_word_names u8) (pair u2 (pr (yb_bv u40) u1))) (adjoin_class empty_class (pair u2 u1)) empty_class mz raw_word_actions u2 mz → ∃ s (s = ym_state (adjoin_class (raw_word_names u8) (pair u2 (pr (yb_bv u40) u1))) (adjoin_class empty_class (pair u2 u1)) empty_class mz raw_word_actions u2 mz ∧ ym_at P L M B s)" Lid)
				(by taut a b c d)))
		# --An atomic access at an address that its size doesn't divide
		(theorem F rg_store_same ((A K H B O class) (a k h b o set) (ha #"is_set A") (hk #"is_set K") (hh #"is_set H") (hb #"is_set B") (ho #"is_set O"))
			#"ym_store A K H B O = ym_store a k h b o → (A = a ∧ K = k) ∧ H = h"
			(proof
				(d #"ym_store A K H B O = ym_store a k h b o → pair u2 (pair u1 (pair A (pair K (pair H (pair B O))))) = pair u2 (pair u1 (pair a (pair k (pair h (pair b o)))))" Lid)
				(p1 #"pair u2 (pair u1 (pair A (pair K (pair H (pair B O))))) = pair u2 (pair u1 (pair a (pair k (pair h (pair b o))))) → u2 = u2 ∧ pair u1 (pair A (pair K (pair H (pair B O)))) = pair u1 (pair a (pair k (pair h (pair b o))))" (pair_inj raw_set2 ym_pair_set raw_set2 ym_pair_set))
				(p2 #"pair u1 (pair A (pair K (pair H (pair B O)))) = pair u1 (pair a (pair k (pair h (pair b o)))) → u1 = u1 ∧ pair A (pair K (pair H (pair B O))) = pair a (pair k (pair h (pair b o)))" (pair_inj raw_set1 ym_pair_set raw_set1 ym_pair_set))
				(p3 #"pair A (pair K (pair H (pair B O))) = pair a (pair k (pair h (pair b o))) → A = a ∧ pair K (pair H (pair B O)) = pair k (pair h (pair b o))" (pair_inj ha ym_pair_set set_is_set ym_pair_set))
				(p4 #"pair K (pair H (pair B O)) = pair k (pair h (pair b o)) → K = k ∧ pair H (pair B O) = pair h (pair b o)" (pair_inj hk ym_pair_set set_is_set ym_pair_set))
				(p5 #"pair H (pair B O) = pair h (pair b o) → H = h ∧ pair B O = pair b o" (pair_inj hh ym_pair_set set_is_set ym_pair_set))
				(by taut d p1 p2 p3 p4 p5)))
		(theorem F rg_pair_right ((W V A class) (p set) (ha #"is_set A") (hw #"is_set W") (hv #"is_set V")) #"pair W p = pair V A → p = A"
			(proof
				(i #"pair W p = pair V A → W = V ∧ p = A" (pair_inj hw set_is_set hv ha))
				(by taut i)))
		(theorem F rg_word_at ((A W class) (p set) (ha #"is_set A") (hw #"is_set W")) #"yb_at (raw_word_names A) mz W p → p = A"
			(proof
				(m #"pair mz (pr W p) ∈ raw_word_names A ↔ pair mz (pr W p) ∈ adjoin_class empty_class (pair mz (pr (yb_bv u40) A)) ∨ pair mz (pr W p) = pair u1 (pr (yb_bv u40) u1)" (raw_in_adjoin ym_pair_set))
				(m1 #"pair mz (pr W p) ∈ adjoin_class empty_class (pair mz (pr (yb_bv u40) A)) ↔ pair mz (pr W p) ∈ empty_class ∨ pair mz (pr W p) = pair mz (pr (yb_bv u40) A)" (raw_in_adjoin ym_pair_set))
				(n #"¬ pair mz (pr W p) ∈ empty_class" not_in_empty)
				(i1 #"pair mz (pr W p) = pair u1 (pr (yb_bv u40) u1) → mz = u1 ∧ pr W p = pr (yb_bv u40) u1" (pair_inj raw_set0 raw_pr_set raw_set1 raw_pr_set))
				(n1 #"¬ mz = u1" (by lia))
				(i2 #"pair mz (pr W p) = pair mz (pr (yb_bv u40) A) → mz = mz ∧ pr W p = pr (yb_bv u40) A" (pair_inj raw_set0 raw_pr_set raw_set0 raw_pr_set))
				(e #"pair W p = pair (yb_bv u40) A → p = A" (rg_pair_right ha hw raw_pr_set))
				(e1 #"pr W p = pr (yb_bv u40) A → p = A" e)
				(d #"yb_at (raw_word_names A) mz W p → pair mz (pr W p) ∈ raw_word_names A" Lid)
				(by taut m m1 n i1 n1 i2 e1 d)))
		(theorem F rg_odd ((n set)) #"finiteNat n → ¬ Tb1 u4 = pMul u8 n"
			(proof
				(f #"finiteNat n → pNat n" bNatCv)
				(a #"(pNat n ∧ Tb1 u4 = pMul u8 n) ∧ paLT n u2 → paLT mz mz" (by lia :cert ((0 1) (1 8))))
				(b #"pNat n ∧ ¬ paLT n u2 → ¬ paLT (pMul u8 n) u10" (by lia :cert ((0 8))))
				(c #"Tb1 u4 = pMul u8 n → (paLT (Tb1 u4) u10 ↔ paLT (pMul u8 n) u10)" (by congr))
				(l #"paLT (Tb1 u4) u10" (by lia))
				(z #"¬ paLT mz mz" (by lia))
				(by taut f a b c l z)))
		(theorem F rg_odd_access ((p k l o set)) #"p = Tb1 u4 ∧ l = u8 → ¬ ym_access p k l o"
			(proof
				(c #"l = u8 → pMul l n = pMul u8 n" (by congr))
				(t #"p = pMul l n → pMul l n = pMul u8 n → p = pMul u8 n" Teqtr)
				(t2 #"p = Tb1 u4 → p = pMul u8 n → Tb1 u4 = pMul u8 n" Teqtr3)
				(z #"finiteNat n → ¬ Tb1 u4 = pMul u8 n" rg_odd)
				(k0 #"p = Tb1 u4 ∧ l = u8 → (finiteNat n ∧ p = pMul l n → ¬ T.)" (by taut c t t2 z))
				(k1 #"p = Tb1 u4 ∧ l = u8 → (∃ n (finiteNat n ∧ p = pMul l n) → ¬ T.)" (!! opsElim n k0))
				(d #"ym_access p k l o → (ym_size k ∧ ym_size l) ∧ (¬ o = ord_na → l = k) ∧ ∃ n (finiteNat n ∧ p = pMul l n) ∧ ¬ paLT word_mod64 (pAdd p k)" Lid)
				(by taut k1 d)))
		(theorem F rg_odd_store ((M D C E S N class) (g f j u set))
			#"raw_word_names (Tb1 u4) = g ∧ ym_store mz u8 u8 u1 ord_rel = f → ¬ ym_do_step M g D C E S N f j u"
			(proof
				(t #"ym_store mz u8 u8 u1 ord_rel = f → f = ym_store a k l b o → ym_store mz u8 u8 u1 ord_rel = ym_store a k l b o" Teqtr)
				(i #"ym_store mz u8 u8 u1 ord_rel = ym_store a k l b o → (mz = a ∧ u8 = k) ∧ u8 = l" (rg_store_same raw_set0 raw_set8 raw_set8 raw_set1 rg_rel_set))
				(c #"raw_word_names (Tb1 u4) = g ∧ mz = a → (yb_at (raw_word_names (Tb1 u4)) mz (yb_bv u40) p ↔ yb_at g a (yb_bv u40) p)" (by congr))
				(v #"yb_at (raw_word_names (Tb1 u4)) mz (yb_bv u40) p → p = Tb1 u4" (rg_word_at (raw_nat_set (gd1 tu4)) raw_pr_set))
				(s #"u8 = l → l = u8" Teqcom)
				(x #"p = Tb1 u4 ∧ l = u8 → ¬ ym_access p k l o" rg_odd_access)
				(h #"raw_word_names (Tb1 u4) = g ∧ ym_store mz u8 u8 u1 ord_rel = f → ((f = ym_store a k l b o ∧ yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv (pMul u8 k)) y ∧ yb_bits (pMul u8 k) y) ∧ (ym_access p k l o ∧ ym_mapped M p k ∧ ym_store_order o) ∧ ∃ w ∃ m (ym_actions kind_write p k o y (ym_deps D b) (ym_deps D a) C w m ∧ u = ym_state g D C E (bytes_cat S N w) (pAdd N m) j) → ¬ T.)" (by taut t i c v s x))
				(h2 #"raw_word_names (Tb1 u4) = g ∧ ym_store mz u8 u8 u1 ord_rel = f → (∃ a ∃ k ∃ l ∃ b ∃ o ∃ p ∃ y ((f = ym_store a k l b o ∧ yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv (pMul u8 k)) y ∧ yb_bits (pMul u8 k) y) ∧ (ym_access p k l o ∧ ym_mapped M p k ∧ ym_store_order o) ∧ ∃ w ∃ m (ym_actions kind_write p k o y (ym_deps D b) (ym_deps D a) C w m ∧ u = ym_state g D C E (bytes_cat S N w) (pAdd N m) j)) → ¬ T.)" (!! opsElim a (!! opsElim k (!! opsElim l (!! opsElim b (!! opsElim o (!! opsElim p (!! opsElim y h))))))))
				(d #"ym_do_step M g D C E S N f j u → ∃ a ∃ k ∃ l ∃ b ∃ o ∃ p ∃ y ((f = ym_store a k l b o ∧ yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv (pMul u8 k)) y ∧ yb_bits (pMul u8 k) y) ∧ (ym_access p k l o ∧ ym_mapped M p k ∧ ym_store_order o) ∧ ∃ w ∃ m (ym_actions kind_write p k o y (ym_deps D b) (ym_deps D a) C w m ∧ u = ym_state g D C E (bytes_cat S N w) (pAdd N m) j))" Lid)
				(by taut h2 d)))
		(theorem F pub raw_word_odd ((P L M B class) (bound s set)) #"pr B (pr mz (raw_word_block (Tb1 u4))) ∈ P → ∃ s (ym_at P L M B s ∧ ym_stuck P L M s)"
			(proof
				(a #"pr B (pr mz (raw_word_block (Tb1 u4))) ∈ P → raw_here P L M B (raw_word_names (Tb1 u4)) empty_class empty_class mz empty_class mz raw_word_rest" (rg_at_word (raw_nat_set (gd1 tu4)) raw_bits_odd))
				(h0 #"raw_word_names (Tb1 u4) = g ∧ ym_store mz u8 u8 u1 ord_rel = f → ¬ ym_do_step M g d c e t n f j u" rg_odd_store)
				(q #"f = ym_store mz u8 u8 u1 ord_rel → ¬ ym_fence_step g d c e t n f j u" (!! raw_store_no_fence o))
				(q2 #"ym_store mz u8 u8 u1 ord_rel = f → f = ym_store mz u8 u8 u1 ord_rel" Teqcom)
				(q3 #"f = ym_store mz u8 u8 u1 ord_rel → ¬ ym_forget_step M g d c e t n f j u" raw_no_forget_store)
				(h #"raw_word_names (Tb1 u4) = g ∧ ym_store mz u8 u8 u1 ord_rel = f → ¬ ym_dos M g d c e t n f j u" (by taut h0 q q2 q3 (ym_dos M g d c e t n f j u)))
				(b #"raw_here P L M B (raw_word_names (Tb1 u4)) empty_class empty_class mz empty_class mz raw_word_rest → ∃ s (s = ym_state (raw_word_names (Tb1 u4)) empty_class empty_class mz empty_class mz raw_word_rest ∧ ym_at P L M B s)" Lid)
				(w #"s = ym_state (raw_word_names (Tb1 u4)) empty_class empty_class mz empty_class mz (yb_do (ym_store mz u8 u8 u1 ord_rel) (yb_let u2 (ym_load mz u8 u8 ord_acq) mz)) → ym_stuck P L M s" (!! raw_do_stuck g d c e t n f j u raw_pr_set raw_pr_set h))
				(w1 #"s = ym_state (raw_word_names (Tb1 u4)) empty_class empty_class mz empty_class mz raw_word_rest → ym_stuck P L M s" w)
				(k #"s = ym_state (raw_word_names (Tb1 u4)) empty_class empty_class mz empty_class mz raw_word_rest ∧ ym_at P L M B s → ym_at P L M B s ∧ ym_stuck P L M s" (by taut w1))
				(k2 #"∃ s (s = ym_state (raw_word_names (Tb1 u4)) empty_class empty_class mz empty_class mz raw_word_rest ∧ ym_at P L M B s) → ∃ s (ym_at P L M B s ∧ ym_stuck P L M s)" (!! eximi s k))
				(by taut a b k2)))
		(def F pub raw_zeros ((dummy a v set)) class #"relationClass a v (v = mz)")
		(theorem F rg_zeros_at ((a set)) #"value_defined raw_zeros a"
			(proof
				(q #"a1 = a ∧ v1 = v → (v1 = mz ↔ v = mz)" (by congr))
				(m #"pair a v ∈ raw_zeros ↔ v = mz" (!! ym_rel_class a1 v1 q))
				(e #"o = mz → (v = o ↔ v = mz)" (by congr))
				(e2 #"v = o ↔ v =s o" mSetEq)
				(k #"o = mz → (pair a v ∈ raw_zeros ↔ v =s o)" (by taut m e e2))
				(k1 #"o = mz → ∀ v (pair a v ∈ raw_zeros ↔ v =s o)" (!! iald v k))
				(k2 #"o = mz → ∃ y ∀ v (pair a v ∈ raw_zeros ↔ v =s y)" (by exi k1 o))
				(k3 #"∃ y ∀ v (pair a v ∈ raw_zeros ↔ v =s y)" (ax_mp raw_set0 (!! eex o k2)))
				k3))
		(theorem F pub raw_zeros_mapped () #"ym_mapped raw_zeros u8 u8"
			(proof
				(z #"value_defined raw_zeros a" rg_zeros_at)
				(c #"a = pAdd u8 i → (value_defined raw_zeros a ↔ value_defined raw_zeros (pAdd u8 i))" (by congr))
				(k #"finiteNat a ∧ a = pAdd u8 i → value_defined raw_zeros (pAdd u8 i)" (by taut z c))
				(k1 #"∃ a (finiteNat a ∧ a = pAdd u8 i) → value_defined raw_zeros (pAdd u8 i)" (!! eex a k))
				(k2 #"pNat (pAdd u8 i) → value_defined raw_zeros (pAdd u8 i)" k1)
				(n #"finiteNat i → pNat (pAdd u8 i)" (by lia))
				(b #"word_below u8 i → finiteNat i ∧ paLT i u8" Lid)
				(h #"word_below u8 i → value_defined raw_zeros (pAdd u8 i)" (by taut k2 n b))
				(!! ax_gen i h)))
		# --An octet and a word at 1 address
		(def F pub raw_is ((G class) (a set) (T L class)) wff #"raw_own G a ∧ ex_kind G a = T ∧ ex_loc G a = L")
		(theorem F rg_apart () #"¬ ym_octet u8 = ym_word u8 u8"
			(proof
				(i #"pair mz u8 = pair (ms mz) (pair u8 u8) → mz = ms mz ∧ u8 = pair u8 u8" (pair_inj raw_set0 raw_set8 (raw_nat_set (ax_mp pZeroNat pSuccNat)) ym_pair_set))
				(i1 #"ym_octet u8 = ym_word u8 u8 → mz = ms mz ∧ u8 = pair u8 u8" i)
				(n #"¬ mz = ms mz" (by lia))
				(by taut i1 n)))
		(theorem F rg_overlap0 ((L M class) (a k set)) #"a = u8 → k = u8 → L = ym_octet u8 ∧ M = ym_word u8 u8 → ym_overlap L M"
			(proof
				(c1 #"a = u8 ∧ k = u8 → ym_octet a = ym_octet u8" (by congr))
				(c2 #"a = u8 ∧ k = u8 → ym_word a k = ym_word u8 u8" (by congr))
				(t1 #"L = ym_octet u8 → ym_octet a = ym_octet u8 → L = ym_octet a" (exp (mEqTrd anl (opsSym anr))))
				(t2 #"M = ym_word u8 u8 → ym_word a k = ym_word u8 u8 → M = ym_word a k" (exp (mEqTrd anl (opsSym anr))))
				(l1 #"¬ paLT u8 u8" (by lia))
				(l2 #"paLT u8 (pAdd u8 u8)" (by lia))
				(q1 #"a = u8 ∧ k = u8 → (paLT a a ↔ paLT u8 u8)" (by congr))
				(q2 #"a = u8 ∧ k = u8 → (paLT a (pAdd a k) ↔ paLT u8 (pAdd u8 u8))" (by congr))
				(h #"(a = u8 ∧ k = u8) ∧ (L = ym_octet u8 ∧ M = ym_word u8 u8) → ((L = ym_octet a ∧ M = ym_word a k) ∨ (L = ym_word a k ∧ M = ym_octet a)) ∧ (¬ paLT a a ∧ paLT a (pAdd a k))" (by taut c1 c2 t1 t2 l1 l2 q1 q2))
				(h2 #"(a = u8 ∧ k = u8) ∧ (L = ym_octet u8 ∧ M = ym_word u8 u8) → ∃ a1 ∃ k1 ∃ b1 (((L = ym_octet b1 ∧ M = ym_word a1 k1) ∨ (L = ym_word a1 k1 ∧ M = ym_octet b1)) ∧ (¬ paLT b1 a1 ∧ paLT b1 (pAdd a1 k1)))" (by exi h a k a))
				(d #"∃ a1 ∃ k1 ∃ b1 (((L = ym_octet b1 ∧ M = ym_word a1 k1) ∨ (L = ym_word a1 k1 ∧ M = ym_octet b1)) ∧ (¬ paLT b1 a1 ∧ paLT b1 (pAdd a1 k1))) ∨ ∃ a1 ∃ k1 ∃ b1 ∃ n1 ((L = ym_word a1 k1 ∧ M = ym_word b1 n1) ∧ (¬ L = M ∧ (paLT a1 (pAdd b1 n1) ∧ paLT b1 (pAdd a1 k1)))) → ym_overlap L M" Lid)
				(by taut h2 d)))
		(theorem F rg_overlap ((L M class)) #"L = ym_octet u8 ∧ M = ym_word u8 u8 → ym_overlap L M"
			(put-sets '((a . raw_set8) (k . raw_set8)) 'rg_overlap0))
		(theorem F rg_shared0 ((l m set)) #"l = ym_octet u8 → m = ym_word u8 u8 → related ym_shared (ym_octet u8) (ym_word u8 u8)"
			(proof
				(c #"x = l ∧ y = m → (ym_overlap x y ↔ ym_overlap l m)" (by congr))
				(e #"related ym_shared l m ↔ ym_overlap l m" (!! related_relation x y c))
				(o #"l = ym_octet u8 ∧ m = ym_word u8 u8 → ym_overlap l m" rg_overlap)
				(q #"l = ym_octet u8 ∧ m = ym_word u8 u8 → (related ym_shared l m ↔ related ym_shared (ym_octet u8) (ym_word u8 u8))" (by congr))
				(by taut e o q)))
		(theorem F rg_shared () #"related ym_shared (ym_octet u8) (ym_word u8 u8)" (put-sets '((l . ym_pair_set) (m . ym_pair_set)) 'rg_shared0))
		(theorem F rg_shares ((G class) (a b set)) #"ex_loc G a = ym_octet u8 ∧ ex_loc G b = ym_word u8 u8 → raw_overlap ym_shared (ex_loc G a) (ex_loc G b)"
			(proof
				(s #"related ym_shared (ym_octet u8) (ym_word u8 u8)" rg_shared)
				(n #"¬ ym_octet u8 = ym_word u8 u8" rg_apart)
				(c #"ex_loc G a = ym_octet u8 ∧ ex_loc G b = ym_word u8 u8 → (related ym_shared (ex_loc G a) (ex_loc G b) ↔ related ym_shared (ym_octet u8) (ym_word u8 u8))" (by congr))
				(c2 #"ex_loc G a = ym_octet u8 ∧ ex_loc G b = ym_word u8 u8 → (ex_loc G a = ex_loc G b ↔ ym_octet u8 = ym_word u8 u8)" (by congr))
				(by taut s n c c2 (raw_overlap ym_shared (ex_loc G a) (ex_loc G b)))))
		(theorem F rg_is_write ((G L class) (a set)) #"raw_is G a kind_write L → (raw_own G a ∧ a ∈ ex_W G) ∧ ex_loc G a = L"
			(proof
				(w #"a ∈ ex_W G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_write" in_ex_W)
				(s #"ex_access G ⊆ ex_E G → a ∈ ex_access G → a ∈ ex_E G" sub_mem)
				(e #"ex_access G ⊆ ex_E G" ex_access_sub)
				(by taut w s e (raw_is G a kind_write L) (raw_own G a))))
		(theorem F rg_is_read ((G L class) (a set)) #"raw_is G a kind_read L → (raw_own G a ∧ a ∈ ex_R G) ∧ ex_loc G a = L"
			(proof
				(w #"a ∈ ex_R G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_read" in_ex_R)
				(s #"ex_access G ⊆ ex_E G → a ∈ ex_access G → a ∈ ex_E G" sub_mem)
				(e #"ex_access G ⊆ ex_E G" ex_access_sub)
				(by taut w s e (raw_is G a kind_read L) (raw_own G a))))
		# What a thread did isn't before an init write
		(theorem F rg_po_seen ((G class) (a b set)) #"related (ex_po G) a b → related (raw_seen G) a b"
			(proof
				(h #"related (ex_po G) a b → related (imm_hb G) a b" imm_hb_po)
				(s #"related (imm_hb G) a b → related (raw_seen G) a b" raw_seen_hb)
				(by taut h s)))
		(theorem F rg_seen_po ((G class) (a b set)) #"single_consistent G ∧ imm_wf G → related (raw_seen G) a b → related (ex_po G) a b"
			(proof
				(within_union sr_hb (!! within_left z sr_t sr_po (!! within_both w sr_t within_identity
					(!! within_star u t sr_t (within_weak (within_union sr_ar sr_addr))))))))
		(theorem F rg_no_init ((G class) (a v set)) #"single_consistent G ∧ imm_wf G → raw_own G a ∧ related (raw_seen G) a v → ¬ v ∈ ex_init G"
			(proof
				(h #"single_consistent G ∧ imm_wf G → related (raw_seen G) a v → related (ex_po G) a v" rg_seen_po)
				(w #"single_consistent G → ex_wf G ∧ ex_complete G" single_wf)
				(t #"ex_wf G → related (ex_po G) a v → (a ∈ ex_init G ∧ ¬ v ∈ ex_init G) ∨ ex_tid G a = ex_tid G v" ex_po_tid)
				(ia #"a ∈ ex_init G ↔ a ∈ ex_E G ∧ ex_tid G a = tid_init" in_ex_init)
				(iv #"v ∈ ex_init G ↔ v ∈ ex_E G ∧ ex_tid G v = tid_init" in_ex_init)
				(q #"ex_tid G a = ex_tid G v → ex_tid G v = tid_init → ex_tid G a = tid_init" Teqtr)
				(s #"ex_access G ⊆ ex_E G → a ∈ ex_access G → a ∈ ex_E G" sub_mem)
				(e #"ex_access G ⊆ ex_E G" ex_access_sub)
				(by taut h w t ia iv q s e (raw_own G a))))
		(theorem F pub raw_octet_stale ((G class) (a b set) (bound v set))
			#"single_consistent G ∧ imm_wf G → raw_is G a kind_write (ym_octet u8) ∧ raw_is G b kind_read (ym_word u8 u8) ∧ related (ex_po G) a b → ∀ v (v ∈ ex_W G ∧ ¬ v ∈ ex_init G → v = a) → raw_stale G ym_shared ∧ raw_reuse G ym_shared"
			(proof
				(wa #"raw_is G a kind_write (ym_octet u8) → (raw_own G a ∧ a ∈ ex_W G) ∧ ex_loc G a = ym_octet u8" rg_is_write)
				(rb #"raw_is G b kind_read (ym_word u8 u8) → (raw_own G b ∧ b ∈ ex_R G) ∧ ex_loc G b = ym_word u8 u8" rg_is_read)
				(o #"ex_loc G a = ym_octet u8 ∧ ex_loc G b = ym_word u8 u8 → raw_overlap ym_shared (ex_loc G a) (ex_loc G b)" rg_shares)
				(hp #"related (ex_po G) a b → related (raw_seen G) a b" rg_po_seen)
				(ni #"single_consistent G ∧ imm_wf G → raw_own G a ∧ related (raw_seen G) a z → ¬ z ∈ ex_init G" rg_no_init)
				(l0 #"∀ v (v ∈ ex_W G ∧ ¬ v ∈ ex_init G → v = a) → ∀ v (v ∈ ex_W G ∧ ¬ v ∈ ex_init G → v = a)" Lid)
				(l #"∀ v (v ∈ ex_W G ∧ ¬ v ∈ ex_init G → v = a) → (z ∈ ex_W G ∧ ¬ z ∈ ex_init G → z = a)" (by inst l0 z))
				(c #"z = a → ex_loc G z = ex_loc G a" (by congr))
				(x1 #"ex_loc G z = ex_loc G a → ex_loc G z = ex_loc G b → ex_loc G a = ex_loc G b" Teqtr3)
				(k #"((single_consistent G ∧ imm_wf G) ∧ (raw_is G a kind_write (ym_octet u8) ∧ raw_is G b kind_read (ym_word u8 u8) ∧ related (ex_po G) a b)) ∧ ∀ v (v ∈ ex_W G ∧ ¬ v ∈ ex_init G → v = a) → ((z ∈ ex_W G ∧ ex_loc G z = ex_loc G b) ∧ (related (raw_seen G) a z ∧ related (raw_seen G) z b) → ¬ T.)" (by taut wa rb o ni l c x1 (raw_overlap ym_shared (ex_loc G a) (ex_loc G b))))
				(k1 #"((single_consistent G ∧ imm_wf G) ∧ (raw_is G a kind_write (ym_octet u8) ∧ raw_is G b kind_read (ym_word u8 u8) ∧ related (ex_po G) a b)) ∧ ∀ v (v ∈ ex_W G ∧ ¬ v ∈ ex_init G → v = a) → (∃ z ((z ∈ ex_W G ∧ ex_loc G z = ex_loc G b) ∧ (related (raw_seen G) a z ∧ related (raw_seen G) z b)) → ¬ T.)" (!! opsElim z k))
				(u #"raw_stale_at G ym_shared a b ↔ ((raw_own G a ∧ a ∈ ex_W G) ∧ (raw_own G b ∧ b ∈ ex_R G)) ∧ raw_overlap ym_shared (ex_loc G a) (ex_loc G b) ∧ related (raw_seen G) a b ∧ ¬ ∃ z ((z ∈ ex_W G ∧ ex_loc G z = ex_loc G b) ∧ (related (raw_seen G) a z ∧ related (raw_seen G) z b))" Lbiid)
				(s #"raw_stale_at G ym_shared a b → raw_stale G ym_shared" raw_stale_of)
				(r #"single_consistent G ∧ imm_wf G → raw_consistent G" single_raw)
				(by taut wa rb o hp k1 u s r (raw_reuse G ym_shared))))
		(theorem F rg_ordered ((G class) (a b c x y set))
			#"(related (raw_seen G) a c ∧ related (raw_seen G) c b ∧ related (raw_seen G) a b) ∧ ((x = a ∨ x = c ∨ x = b) ∧ (y = a ∨ y = c ∨ y = b)) → x = y ∨ related (raw_seen G) x y ∨ related (raw_seen G) y x"
			(proof
				(e1 #"x = a → y = a → x = y" (exp (mEqTrd anl (opsSym anr))))
				(e2 #"x = c → y = c → x = y" (exp (mEqTrd anl (opsSym anr))))
				(e3 #"x = b → y = b → x = y" (exp (mEqTrd anl (opsSym anr))))
				(f1 #"x = a ∧ y = c → (related (raw_seen G) x y ↔ related (raw_seen G) a c)" (by congr))
				(f2 #"x = a ∧ y = b → (related (raw_seen G) x y ↔ related (raw_seen G) a b)" (by congr))
				(f3 #"x = c ∧ y = b → (related (raw_seen G) x y ↔ related (raw_seen G) c b)" (by congr))
				(g1 #"x = c ∧ y = a → (related (raw_seen G) y x ↔ related (raw_seen G) a c)" (by congr))
				(g2 #"x = b ∧ y = a → (related (raw_seen G) y x ↔ related (raw_seen G) a b)" (by congr))
				(g3 #"x = b ∧ y = c → (related (raw_seen G) y x ↔ related (raw_seen G) c b)" (by congr))
				(by taut e1 e2 e3 f1 f2 f3 g1 g2 g3)))
		(theorem F pub raw_octet_fresh ((G class) (a b c set) (bound x set))
			#"raw_is G a kind_write (ym_octet u8) ∧ raw_is G c kind_write (ym_word u8 u8) ∧ raw_is G b kind_read (ym_word u8 u8) → related (ex_po G) a c ∧ related (ex_po G) c b → ∀ x (raw_own G x → x = a ∨ x = c ∨ x = b) → ¬ raw_reuse G ym_shared"
			(proof
				(wa #"raw_is G a kind_write (ym_octet u8) → (raw_own G a ∧ a ∈ ex_W G) ∧ ex_loc G a = ym_octet u8" rg_is_write)
				(wc #"raw_is G c kind_write (ym_word u8 u8) → (raw_own G c ∧ c ∈ ex_W G) ∧ ex_loc G c = ym_word u8 u8" rg_is_write)
				(rb #"raw_is G b kind_read (ym_word u8 u8) → (raw_own G b ∧ b ∈ ex_R G) ∧ ex_loc G b = ym_word u8 u8" rg_is_read)
				(h1 #"related (ex_po G) a c → related (raw_seen G) a c" rg_po_seen)
				(h2 #"related (ex_po G) c b → related (raw_seen G) c b" rg_po_seen)
				(i1 #"related (ex_po G) a c → related (imm_hb G) a c" imm_hb_po)
				(i2 #"related (ex_po G) c b → related (imm_hb G) c b" imm_hb_po)
				(i3 #"related (imm_hb G) a c ∧ related (imm_hb G) c b → related (imm_hb G) a b" imm_hb_trans)
				(i4 #"related (imm_hb G) a b → related (raw_seen G) a b" raw_seen_hb)
				(h3 #"related (ex_po G) a c ∧ related (ex_po G) c b → related (raw_seen G) a b" (by taut i1 i2 i3 i4))
				(l0 #"∀ x (raw_own G x → x = a ∨ x = c ∨ x = b) → ∀ x (raw_own G x → x = a ∨ x = c ∨ x = b)" Lid)
				(ly #"∀ x (raw_own G x → x = a ∨ x = c ∨ x = b) → (raw_own G y → y = a ∨ y = c ∨ y = b)" (by inst l0 y))
				(lz #"∀ x (raw_own G x → x = a ∨ x = c ∨ x = b) → (raw_own G z → z = a ∨ z = c ∨ z = b)" (by inst l0 z))
				(o #"(related (raw_seen G) a c ∧ related (raw_seen G) c b ∧ related (raw_seen G) a b) ∧ ((y = a ∨ y = c ∨ y = b) ∧ (z = a ∨ z = c ∨ z = b)) → y = z ∨ related (raw_seen G) y z ∨ related (raw_seen G) z y" rg_ordered)
				(s #"y = z → ex_loc G y = ex_loc G z" (by congr))
				(um #"raw_mixed_at G ym_shared y z ↔ (raw_own G y ∧ raw_own G z) ∧ (y ∈ ex_W G ∨ z ∈ ex_W G) ∧ raw_overlap ym_shared (ex_loc G y) (ex_loc G z) ∧ (¬ related (raw_seen G) y z ∧ ¬ related (raw_seen G) z y)" Lbiid)
				(m #"((raw_is G a kind_write (ym_octet u8) ∧ raw_is G c kind_write (ym_word u8 u8) ∧ raw_is G b kind_read (ym_word u8 u8)) ∧ (related (ex_po G) a c ∧ related (ex_po G) c b)) ∧ ∀ x (raw_own G x → x = a ∨ x = c ∨ x = b) → (raw_mixed_at G ym_shared y z → ¬ T.)" (by taut h1 h2 h3 ly lz o s um (raw_overlap ym_shared (ex_loc G y) (ex_loc G z))))
				(m1 #"((raw_is G a kind_write (ym_octet u8) ∧ raw_is G c kind_write (ym_word u8 u8) ∧ raw_is G b kind_read (ym_word u8 u8)) ∧ (related (ex_po G) a c ∧ related (ex_po G) c b)) ∧ ∀ x (raw_own G x → x = a ∨ x = c ∨ x = b) → (∃ y ∃ z raw_mixed_at G ym_shared y z → ¬ T.)" (!! opsElim y (!! opsElim z m)))
				(dm #"raw_mixed G ym_shared → ∃ y ∃ z raw_mixed_at G ym_shared y z" Lid)
				# a stale read is `b`, after `a`, and `c` is between
				(kw #"y ∈ ex_W G ↔ y ∈ ex_E G ∧ ex_kind G y = kind_write" in_ex_W)
				(kb #"b ∈ ex_R G ↔ b ∈ ex_E G ∧ ex_kind G b = kind_read" in_ex_R)
				(kr #"z ∈ ex_R G ↔ z ∈ ex_E G ∧ ex_kind G z = kind_read" in_ex_R)
				(ka #"a ∈ ex_W G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_write" in_ex_W)
				(kc #"c ∈ ex_W G ↔ c ∈ ex_E G ∧ ex_kind G c = kind_write" in_ex_W)
				(n #"¬ kind_write = kind_read" (by lia))
				(q1 #"y = b → (ex_kind G y = kind_write ↔ ex_kind G b = kind_write)" (by congr))
				(q2 #"ex_kind G b = kind_write → ex_kind G b = kind_read → kind_write = kind_read" Teqtr3)
				(q3 #"z = a → (ex_kind G z = kind_read ↔ ex_kind G a = kind_read)" (by congr))
				(q4 #"ex_kind G a = kind_write → ex_kind G a = kind_read → kind_write = kind_read" Teqtr3)
				(q5 #"z = c → (ex_kind G z = kind_read ↔ ex_kind G c = kind_read)" (by congr))
				(q6 #"ex_kind G c = kind_write → ex_kind G c = kind_read → kind_write = kind_read" Teqtr3)
				(lc #"ex_loc G c = ym_word u8 u8 → ex_loc G b = ym_word u8 u8 → ex_loc G c = ex_loc G b" (exp (mEqTrd anl (opsSym anr))))
				(v1 #"z = b → (ex_loc G c = ex_loc G z ↔ ex_loc G c = ex_loc G b)" (by congr))
				(v2 #"y = c → (ex_loc G y = ex_loc G z ↔ ex_loc G c = ex_loc G z)" (by congr))
				(v3 #"y = a → (related (raw_seen G) y c ↔ related (raw_seen G) a c)" (by congr))
				(v4 #"z = b → (related (raw_seen G) c z ↔ related (raw_seen G) c b)" (by congr))
				(us #"raw_stale_at G ym_shared y z ↔ ((raw_own G y ∧ y ∈ ex_W G) ∧ (raw_own G z ∧ z ∈ ex_R G)) ∧ raw_overlap ym_shared (ex_loc G y) (ex_loc G z) ∧ related (raw_seen G) y z ∧ ¬ ∃ v ((v ∈ ex_W G ∧ ex_loc G v = ex_loc G z) ∧ (related (raw_seen G) y v ∧ related (raw_seen G) v z))" Lbiid)
				(e0 #"(c ∈ ex_W G ∧ ex_loc G c = ex_loc G z) ∧ (related (raw_seen G) y c ∧ related (raw_seen G) c z) → (c ∈ ex_W G ∧ ex_loc G c = ex_loc G z) ∧ (related (raw_seen G) y c ∧ related (raw_seen G) c z)" Lid)
				(e1 #"(c ∈ ex_W G ∧ ex_loc G c = ex_loc G z) ∧ (related (raw_seen G) y c ∧ related (raw_seen G) c z) → ∃ v ((v ∈ ex_W G ∧ ex_loc G v = ex_loc G z) ∧ (related (raw_seen G) y v ∧ related (raw_seen G) v z))" (by exi e0 c))
				(zb #"((raw_is G a kind_write (ym_octet u8) ∧ raw_is G c kind_write (ym_word u8 u8) ∧ raw_is G b kind_read (ym_word u8 u8)) ∧ ∀ x (raw_own G x → x = a ∨ x = c ∨ x = b)) ∧ (raw_own G z ∧ z ∈ ex_R G) → z = b" (by taut wa wc lz kr ka kc n q3 q4 q5 q6))
				(yb #"((raw_is G a kind_write (ym_octet u8) ∧ raw_is G c kind_write (ym_word u8 u8) ∧ raw_is G b kind_read (ym_word u8 u8)) ∧ ∀ x (raw_own G x → x = a ∨ x = c ∨ x = b)) ∧ (raw_own G y ∧ y ∈ ex_W G) → y = a ∨ y = c" (by taut rb ly kw kb n q1 q2))
				(t #"((raw_is G a kind_write (ym_octet u8) ∧ raw_is G c kind_write (ym_word u8 u8) ∧ raw_is G b kind_read (ym_word u8 u8)) ∧ (related (ex_po G) a c ∧ related (ex_po G) c b)) ∧ ∀ x (raw_own G x → x = a ∨ x = c ∨ x = b) → (raw_stale_at G ym_shared y z → ¬ T.)" (by taut wc rb h1 h2 zb yb lc v1 v2 v3 v4 us e1 (raw_overlap ym_shared (ex_loc G y) (ex_loc G z))))
				(t1 #"((raw_is G a kind_write (ym_octet u8) ∧ raw_is G c kind_write (ym_word u8 u8) ∧ raw_is G b kind_read (ym_word u8 u8)) ∧ (related (ex_po G) a c ∧ related (ex_po G) c b)) ∧ ∀ x (raw_own G x → x = a ∨ x = c ∨ x = b) → (∃ y ∃ z raw_stale_at G ym_shared y z → ¬ T.)" (!! opsElim y (!! opsElim z t)))
				(ds #"raw_stale G ym_shared → ∃ y ∃ z raw_stale_at G ym_shared y z" Lid)
				(by taut m1 dm t1 ds (raw_reuse G ym_shared))))))
