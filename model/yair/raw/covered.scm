(define-library (model yair raw covered)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw preserve) F) model/yair/raw/preserve:)
		(prefix (only (model yair raw labels) F) model/yair/raw/labels:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/covered"))
		(import-unit F model/yair/raw/preserve:F)
		(import-unit F model/yair/raw/labels:F)
		(def F yq_part ((W I S class) (dummy j v t set)) wff
			#"∀ j ∀ v ∀ t (pNat j ∧ bytes_at S j v ∧ pAdd I j = t → bytes_at W t v)")
		(theorem F pub yq_part_at ((W I S class) (j v t set))
			#"yq_part W I S → pNat j ∧ bytes_at S j v ∧ pAdd I j = t → bytes_at W t v"
			(proof
				(h #"yq_part W I S → ∀ i ∀ a ∀ u (pNat i ∧ bytes_at S i a ∧ pAdd I i = u → bytes_at W u a)" Lid)
				(by inst h j v t)))
		(theorem F pub yq_part_lookup ((W I S class) (j v t set))
			#"yq_part W I S → pNat j → bytes_at S j v → pAdd I j = t → bytes_at W t v"
			(proof
				(h #"yq_part W I S → pNat j ∧ bytes_at S j v ∧ pAdd I j = t → bytes_at W t v" yq_part_at)
				(by taut h)))
		(theorem F yq_covered_shrink ((G F I U Z class)) #"Z ⊆ ym_domain U → yq_covered G F I U Z"
			(proof
				(s #"Z ⊆ ym_domain U → a ∈ Z → a ∈ ym_domain U" sub_mem)
				(d #"a ∈ ym_domain U ↔ value_defined U a" yq_domain_at)
				(h #"Z ⊆ ym_domain U → yq_future F I r ∧ r ∈ ex_R G ∧ ym_touches G a r ∧ a ∈ Z ∧ yq_clear G F I (yq_affects G a) r → value_defined U a" (by taut s d))
				(!! iald r (!! iald a h))))
		# The stores of a fill occupy consecutive positions in the run
		(theorem F yq_fill_lookup ((W I S P K Z A C class) (j t set) (bound v b set))
			#"ym_fill P K Z A C S → yq_part W I S → word_below K j → pAdd I j = t → ∃ v ∃ b (bytes_at W t v ∧ bytes_at Z j b ∧ v = ym_action (ym_label kind_write (ym_octet (pAdd P j)) ord_na b) empty_class A C)"
			(proof
				(s #"ym_fill P K Z A C S → bytes_seq Z K ∧ S = ym_filled kind_write P K Z A C" Lid)
				(u #"bytes_seq Z K → word_below K j → ∃ x bytes_at (ym_filled kind_write P K Z A C) j x" (Lsyl (!! seq_total x) ym_filled_seq))
				(e #"S = ym_filled kind_write P K Z A C → (bytes_at S j x ↔ bytes_at (ym_filled kind_write P K Z A C) j x)" (by congr))
				(n #"word_below K j → pNat j" (word_belowNat Lid))
				(l #"yq_part W I S → pNat j → bytes_at S j x → pAdd I j = t → bytes_at W t x" yq_part_lookup)
				(a #"bytes_at (ym_filled kind_write P K Z A C) j x ↔ word_below K j ∧ ∃ y (bytes_at Z j y ∧ x = ym_action (ym_label kind_write (ym_octet (pAdd P j)) ord_na y) empty_class A C)" (!! ym_filled_at y))
				(h #"bytes_at W t x ∧ (bytes_at Z j y ∧ x = ym_action (ym_label kind_write (ym_octet (pAdd P j)) ord_na y) empty_class A C) → bytes_at W t x ∧ bytes_at Z j y ∧ x = ym_action (ym_label kind_write (ym_octet (pAdd P j)) ord_na y) empty_class A C" (by taut))
				(g #"bytes_at W t x ∧ (bytes_at Z j y ∧ x = ym_action (ym_label kind_write (ym_octet (pAdd P j)) ord_na y) empty_class A C) → ∃ v ∃ b (bytes_at W t v ∧ bytes_at Z j b ∧ v = ym_action (ym_label kind_write (ym_octet (pAdd P j)) ord_na b) empty_class A C)" (by exi h x y))
				(d #"bytes_at W t x → ∃ y (bytes_at Z j y ∧ x = ym_action (ym_label kind_write (ym_octet (pAdd P j)) ord_na y) empty_class A C) → ∃ v ∃ b (bytes_at W t v ∧ bytes_at Z j b ∧ v = ym_action (ym_label kind_write (ym_octet (pAdd P j)) ord_na b) empty_class A C)" (!! opsElim y (exp g)))
				(f #"ym_fill P K Z A C S ∧ yq_part W I S ∧ word_below K j ∧ pAdd I j = t → bytes_at (ym_filled kind_write P K Z A C) j x → ∃ v ∃ b (bytes_at W t v ∧ bytes_at Z j b ∧ v = ym_action (ym_label kind_write (ym_octet (pAdd P j)) ord_na b) empty_class A C)" (by taut s e n l a d))
				(k #"ym_fill P K Z A C S ∧ yq_part W I S ∧ word_below K j ∧ pAdd I j = t → ∃ x bytes_at (ym_filled kind_write P K Z A C) j x → ∃ v ∃ b (bytes_at W t v ∧ bytes_at Z j b ∧ v = ym_action (ym_label kind_write (ym_octet (pAdd P j)) ord_na b) empty_class A C)" (!! opsElim x f))
				(by taut s u k)))
		(theorem F yq_octet_event ((G M W N F P A C class) (t v b set) (bound w set))
			#"yq_graph G M W N F → bytes_at W t v → v = ym_action (ym_label kind_write (ym_octet P) ord_na b) empty_class A C → ∃ w (bytes_at F t w ∧ w ∈ ex_W G ∧ ex_loc G w = ym_octet P)"
			(proof
				(o #"is_set ord_na" ym_no_set)
				(e #"yq_graph G M W N F → bytes_at W t v → v = ym_action (pair kind_write (pair (ym_octet P) (pair ord_na (pair b excl_no)))) empty_class A C → ∃ w (bytes_at F t w ∧ ex_kind G w = kind_write ∧ ex_loc G w = ym_octet P ∧ ex_ord G w = ord_na ∧ ex_val G w = b ∧ ex_excl G w = excl_no)" (!! yq_label_event w ym_write_set ym_octet_set o set_is_set ym_no_set))
				(h #"yq_graph G M W N F → bytes_at F t w → ex_kind G w = kind_write → w ∈ ex_W G ∧ raw_own G w" yq_graph_write)
				(l #"yq_graph G M W N F → bytes_at F t w ∧ ex_kind G w = kind_write ∧ ex_loc G w = ym_octet P ∧ ex_ord G w = ord_na ∧ ex_val G w = b ∧ ex_excl G w = excl_no → bytes_at F t w ∧ w ∈ ex_W G ∧ ex_loc G w = ym_octet P" (by taut h))
				(k #"yq_graph G M W N F → ∃ w (bytes_at F t w ∧ ex_kind G w = kind_write ∧ ex_loc G w = ym_octet P ∧ ex_ord G w = ord_na ∧ ex_val G w = b ∧ ex_excl G w = excl_no) → ∃ w (bytes_at F t w ∧ w ∈ ex_W G ∧ ex_loc G w = ym_octet P)" (!! eximd w l))
				(q #"yq_graph G M W N F → bytes_at W t v → v = ym_action (pair kind_write (pair (ym_octet P) (pair ord_na (pair b excl_no)))) empty_class A C → ∃ w (bytes_at F t w ∧ w ∈ ex_W G ∧ ex_loc G w = ym_octet P)" (by taut e k))
				q))
		(theorem F yq_fill_event ((G M W N F I S P K Z A C class) (j t set) (bound w set))
			#"yq_graph G M W N F → ym_fill P K Z A C S → yq_part W I S → word_below K j → pAdd I j = t → ∃ w (bytes_at F t w ∧ w ∈ ex_W G ∧ ex_loc G w = ym_octet (pAdd P j))"
			(proof
				(l #"ym_fill P K Z A C S → yq_part W I S → word_below K j → pAdd I j = t → ∃ v ∃ b (bytes_at W t v ∧ bytes_at Z j b ∧ v = ym_action (ym_label kind_write (ym_octet (pAdd P j)) ord_na b) empty_class A C)" (!! yq_fill_lookup v b))
				(e #"yq_graph G M W N F → bytes_at W t v → v = ym_action (ym_label kind_write (ym_octet (pAdd P j)) ord_na b) empty_class A C → ∃ w (bytes_at F t w ∧ w ∈ ex_W G ∧ ex_loc G w = ym_octet (pAdd P j))" (!! yq_octet_event w))
				(f #"yq_graph G M W N F → bytes_at W t v ∧ bytes_at Z j b ∧ v = ym_action (ym_label kind_write (ym_octet (pAdd P j)) ord_na b) empty_class A C → ∃ w (bytes_at F t w ∧ w ∈ ex_W G ∧ ex_loc G w = ym_octet (pAdd P j))" (by taut e))
				(k #"yq_graph G M W N F → ∃ v ∃ b (bytes_at W t v ∧ bytes_at Z j b ∧ v = ym_action (ym_label kind_write (ym_octet (pAdd P j)) ord_na b) empty_class A C) → ∃ w (bytes_at F t w ∧ w ∈ ex_W G ∧ ex_loc G w = ym_octet (pAdd P j))" (!! opsElim v (!! opsElim b f)))
				(by taut l k)))
		# A read from the cut on comes after the whole fill
		(theorem F yq_part_index ((I K class) (t set) (bound j set))
			#"pNat I ∧ pNat K ∧ pNat t → ¬ paLT t I ∧ paLT t (pAdd I K) → ∃ j (word_below K j ∧ pAdd I j = t)"
			(proof
				(g #"(pNat t ∧ pNat I) ∧ ¬ paLT t I → word_le I t" (la_nltLe anll anlr anr))
				(n #"finiteNat j → pNat j" indNatCv)
				(e #"pAdd I j = t → (paLT (pAdd I j) (pAdd I K) ↔ paLT t (pAdd I K))" (by congr))
				(l #"pNat I ∧ pNat K ∧ pNat j → paLT (pAdd I j) (pAdd I K) → paLT j K" (by lia :cert ((0 1))))
				(b #"finiteNat j ∧ paLT j K → word_below K j" Lid)
				(h #"pNat I ∧ pNat K ∧ paLT t (pAdd I K) → finiteNat j ∧ pAdd I j = t → word_below K j ∧ pAdd I j = t" (by taut n e l b))
				(k #"pNat I ∧ pNat K ∧ paLT t (pAdd I K) → word_le I t → ∃ j (word_below K j ∧ pAdd I j = t)" (!! eximd j h))
				(by taut g k)))
		(theorem F yq_fill_not_read ((G M W N F I S P K Z A C class) (j t r set))
			#"yq_graph G M W N F → ym_fill P K Z A C S → yq_part W I S → bytes_at F t r ∧ r ∈ ex_R G → ¬ (word_below K j ∧ pAdd I j = t)"
			(proof
				(e #"yq_graph G M W N F → ym_fill P K Z A C S → yq_part W I S → word_below K j → pAdd I j = t → ∃ w (bytes_at F t w ∧ w ∈ ex_W G ∧ ex_loc G w = ym_octet (pAdd P j))" (!! yq_fill_event w))
				(u #"yq_graph G M W N F → bytes_at F t r → bytes_at F t w → r = w" yq_graph_unique)
				(c #"r = w → (r ∈ ex_W G ↔ w ∈ ex_W G)" (by congr))
				(n #"r ∈ ex_R G → ¬ r ∈ ex_W G" ex_R_not_W)
				(h #"bytes_at F t w ∧ w ∈ ex_W G ∧ ex_loc G w = ym_octet (pAdd P j) → yq_graph G M W N F → bytes_at F t r → ¬ r ∈ ex_R G" (by taut u c n))
				(k #"∃ w (bytes_at F t w ∧ w ∈ ex_W G ∧ ex_loc G w = ym_octet (pAdd P j)) → yq_graph G M W N F → bytes_at F t r → ¬ r ∈ ex_R G" (!! eex w h))
				(by taut e k)))
		(theorem F yq_read_after_fill ((G M W N F I S P K Z A C class) (t r set))
			#"yq_graph G M W N F → pNat I ∧ pNat K → ym_fill P K Z A C S → yq_part W I S → bytes_at F t r ∧ ¬ paLT t I ∧ r ∈ ex_R G → ¬ paLT t (pAdd I K)"
			(proof
				(n #"yq_graph G M W N F → bytes_at F t r → pNat t" yq_graph_nat)
				(i #"pNat I ∧ pNat K ∧ pNat t → ¬ paLT t I ∧ paLT t (pAdd I K) → ∃ j (word_below K j ∧ pAdd I j = t)" (!! yq_part_index j))
				(f #"yq_graph G M W N F → ym_fill P K Z A C S → yq_part W I S → bytes_at F t r ∧ r ∈ ex_R G → ¬ (word_below K j ∧ pAdd I j = t)" yq_fill_not_read)
				(h #"word_below K j ∧ pAdd I j = t → yq_graph G M W N F → ym_fill P K Z A C S → yq_part W I S → bytes_at F t r → ¬ r ∈ ex_R G" (by taut f))
				(k #"∃ j (word_below K j ∧ pAdd I j = t) → yq_graph G M W N F → ym_fill P K Z A C S → yq_part W I S → bytes_at F t r → ¬ r ∈ ex_R G" (!! eex j h))
				(by taut n i k)))
		# The fill puts a touching write before each such read
		(theorem F yq_fill_between ((I K class) (j u t set))
			#"pNat I ∧ pNat K ∧ pNat t → word_below K j → pAdd I j = u → ¬ paLT t (pAdd I K) → ¬ paLT u I ∧ paLT u t"
			(proof
				(n #"word_below K j → pNat j" (word_belowNat Lid))
				(l #"word_below K j → paLT j K" anr)
				(a #"pNat I ∧ pNat j → ¬ paLT (pAdd I j) I" (by lia))
				(b #"(pNat I ∧ pNat K ∧ pNat j ∧ pNat t) ∧ (paLT j K ∧ ¬ paLT t (pAdd I K)) → paLT (pAdd I j) t" (by lia :cert ((0 1) (1 1))))
				(c #"pAdd I j = u → (¬ paLT (pAdd I j) I ∧ paLT (pAdd I j) t ↔ ¬ paLT u I ∧ paLT u t)" (by congr))
				(by taut n l a b c)))
		(theorem F yq_octet_blocks ((G M W N F I L class) (u t w r a set))
			#"yq_graph G M W N F → bytes_at F t r → ¬ paLT u I ∧ paLT u t → L = a → bytes_at F u w ∧ w ∈ ex_W G ∧ ex_loc G w = ym_octet L → ¬ yq_clear G F I (yq_affects G a) r"
			(proof
				(p #"yq_graph G M W N F → bytes_at F u w ∧ bytes_at F t r → (paLT u t ↔ related (ex_po G) w r)" yq_graph_po)
				(f #"bytes_at F u w ∧ ¬ paLT u I → yq_future F I w" yq_future_of)
				(e #"L = a → (ex_loc G w = ym_octet L ↔ ex_loc G w = ym_octet a)" (by congr))
				(t0 #"ex_loc G w = ym_octet a → (ym_touches G a w ↔ a = a)" yq_touch_octet)
				(i #"a = a" mEqId)
				(b #"w ∈ yq_affects G a ↔ w ∈ ex_W G ∧ ym_touches G a w" yq_affects_at)
				(c #"yq_clear G F I (yq_affects G a) r → w ∈ yq_affects G a ∧ related (ex_po G) w r → ¬ yq_future F I w" yq_clear_before)
				(by taut p f e t0 i b c)))
		(theorem F yq_fill_blocks_at ((G M W N F I S P K Z A C class) (j t r a set))
			#"yq_graph G M W N F → pNat I ∧ pNat K → ym_fill P K Z A C S → yq_part W I S → bytes_at F t r ∧ ¬ paLT t I ∧ r ∈ ex_R G → word_below K j ∧ pAdd P j = a → ¬ yq_clear G F I (yq_affects G a) r"
			(proof
				(n #"yq_graph G M W N F → bytes_at F t r → pNat t" yq_graph_nat)
				(l #"yq_graph G M W N F → pNat I ∧ pNat K → ym_fill P K Z A C S → yq_part W I S → bytes_at F t r ∧ ¬ paLT t I ∧ r ∈ ex_R G → ¬ paLT t (pAdd I K)" yq_read_after_fill)
				(b #"pNat I ∧ pNat K ∧ pNat t → word_below K j → pAdd I j = u → ¬ paLT t (pAdd I K) → ¬ paLT u I ∧ paLT u t" yq_fill_between)
				(e #"yq_graph G M W N F → ym_fill P K Z A C S → yq_part W I S → word_below K j → pAdd I j = u → ∃ w (bytes_at F u w ∧ w ∈ ex_W G ∧ ex_loc G w = ym_octet (pAdd P j))" (!! yq_fill_event w))
				(d #"yq_graph G M W N F → bytes_at F t r → ¬ paLT u I ∧ paLT u t → pAdd P j = a → bytes_at F u w ∧ w ∈ ex_W G ∧ ex_loc G w = ym_octet (pAdd P j) → ¬ yq_clear G F I (yq_affects G a) r" yq_octet_blocks)
				(h #"yq_graph G M W N F ∧ bytes_at F t r ∧ ¬ paLT u I ∧ paLT u t ∧ pAdd P j = a → bytes_at F u w ∧ w ∈ ex_W G ∧ ex_loc G w = ym_octet (pAdd P j) → ¬ yq_clear G F I (yq_affects G a) r" (by taut d))
				(k #"yq_graph G M W N F ∧ bytes_at F t r ∧ ¬ paLT u I ∧ paLT u t ∧ pAdd P j = a → ∃ w (bytes_at F u w ∧ w ∈ ex_W G ∧ ex_loc G w = ym_octet (pAdd P j)) → ¬ yq_clear G F I (yq_affects G a) r" (!! opsElim w h))
				(s #"pNat I ∧ word_below K j → pNat (pAdd I j)" (sylc pAddNat anl (word_belowNat anr)))
				(q #"u = pAdd I j → pAdd I j = u" Teqcom)
				(g #"finiteNat u ∧ u = pAdd I j → yq_graph G M W N F → pNat I ∧ pNat K → ym_fill P K Z A C S → yq_part W I S → bytes_at F t r ∧ ¬ paLT t I ∧ r ∈ ex_R G → word_below K j ∧ pAdd P j = a → ¬ yq_clear G F I (yq_affects G a) r" (by taut n l b e k q))
				(v #"pNat (pAdd I j) → yq_graph G M W N F → pNat I ∧ pNat K → ym_fill P K Z A C S → yq_part W I S → bytes_at F t r ∧ ¬ paLT t I ∧ r ∈ ex_R G → word_below K j ∧ pAdd P j = a → ¬ yq_clear G F I (yq_affects G a) r" (!! eex u g))
				(by taut s v)))
		(theorem F yq_fill_blocks ((G M W N F I S P K Z A C class) (r a set))
			#"yq_graph G M W N F → pNat I ∧ pNat K → ym_fill P K Z A C S → yq_part W I S → yq_future F I r ∧ r ∈ ex_R G → a ∈ ym_window P K → ¬ yq_clear G F I (yq_affects G a) r"
			(proof
				(w #"a ∈ ym_window P K ↔ seq_win P K a" yq_window_at)
				(b #"yq_graph G M W N F → pNat I ∧ pNat K → ym_fill P K Z A C S → yq_part W I S → bytes_at F t r ∧ ¬ paLT t I ∧ r ∈ ex_R G → word_below K j ∧ pAdd P j = a → ¬ yq_clear G F I (yq_affects G a) r" yq_fill_blocks_at)
				(h #"word_below K j ∧ pAdd P j = a → bytes_at F t r ∧ ¬ paLT t I → yq_graph G M W N F → pNat I ∧ pNat K → ym_fill P K Z A C S → yq_part W I S → r ∈ ex_R G → ¬ yq_clear G F I (yq_affects G a) r" (by taut b))
				(k #"seq_win P K a → yq_future F I r → yq_graph G M W N F → pNat I ∧ pNat K → ym_fill P K Z A C S → yq_part W I S → r ∈ ex_R G → ¬ yq_clear G F I (yq_affects G a) r" (!! eex j (!! opsElim t h)))
				(by taut w k)))
		(theorem F yq_covered_mmap ((G M W N F I U A C class) (p k y z w set))
			#"yq_graph G M W N F → pNat I ∧ pNat k → y = ym_domain U → z = union_class y (ym_window p k) → ym_fill p k (seq_rep mz k) A C w → yq_part W I w → yq_covered G F I U z"
			(proof
				(e #"z = union_class y (ym_window p k) → (a ∈ z ↔ a ∈ union_class y (ym_window p k))" (by congr))
				(u #"a ∈ union_class y (ym_window p k) ↔ a ∈ y ∨ a ∈ ym_window p k" in_union)
				(c #"y = ym_domain U → (a ∈ y ↔ a ∈ ym_domain U)" (by congr))
				(d #"a ∈ ym_domain U ↔ value_defined U a" yq_domain_at)
				(b #"yq_graph G M W N F → pNat I ∧ pNat k → ym_fill p k (seq_rep mz k) A C w → yq_part W I w → yq_future F I r ∧ r ∈ ex_R G → a ∈ ym_window p k → ¬ yq_clear G F I (yq_affects G a) r" yq_fill_blocks)
				(h #"yq_graph G M W N F ∧ (pNat I ∧ pNat k) ∧ y = ym_domain U ∧ z = union_class y (ym_window p k) ∧ ym_fill p k (seq_rep mz k) A C w ∧ yq_part W I w → yq_future F I r ∧ r ∈ ex_R G ∧ ym_touches G a r ∧ a ∈ z ∧ yq_clear G F I (yq_affects G a) r → value_defined U a" (by taut e u c d b))
				(exp (exp (exp (exp (exp (!! iald r (!! iald a h)))))))))
	))
