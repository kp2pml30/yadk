(define-library (model yair raw probetake)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw probefilled) F) model/yair/raw/probefilled:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/probetake"))
		(import-unit F model/yair/raw/probefilled:F)
		(theorem F yc_take_value ((P K Z A C U class) (i set) (bound b set))
			#"ym_take P K Z A C U → word_below K i → ∃ b (bytes_at Z i b ∧ value U i = ym_action (ym_label kind_read (ym_octet (pAdd P i)) ord_na b) empty_class A C)"
			(proof
				(v #"bytes_seq Z K ∧ U = ym_filled kind_read P K Z A C → word_below K i → ∃ b (bytes_at Z i b ∧ value U i = ym_action (ym_label kind_read (ym_octet (pAdd P i)) ord_na b) empty_class A C)" (!! yc_filled_value b))
				v))
		# A take reads the last value of each octet into the new buffer
		(theorem F yc_take_sync ((M W N P K Z B A C U V class) (i set) (bound x y set))
			#"B = yc_lastbytes M W N P K → ∃ x (bytes_at Z i x ∧ U = ym_action (ym_label kind_read (ym_octet (pAdd P i)) ord_na x) empty_class A C) → ∃ y (bytes_at B i y ∧ V = ym_action (ym_label kind_read (ym_octet (pAdd P i)) ord_na y) empty_class A C) → yc_sync M W N U V"
			(proof
				(c #"B = yc_lastbytes M W N P K → (bytes_at B i y ↔ bytes_at (yc_lastbytes M W N P K) i y)" seq_edgeCong)
				(l #"bytes_at (yc_lastbytes M W N P K) i y ↔ word_below K i ∧ yc_last M W N (ym_octet (pAdd P i)) y" yc_lastbytes_at)
				(o #"is_set ord_na" ym_no_set)
				(r #"yc_last M W N (ym_octet (pAdd P i)) y → yc_sync M W N (ym_action (pair kind_read (pair (ym_octet (pAdd P i)) (pair ord_na (pair x excl_no)))) empty_class A C) (ym_action (pair kind_read (pair (ym_octet (pAdd P i)) (pair ord_na (pair y excl_no)))) empty_class A C)" (yc_sync_read ym_octet_set o set_is_set ym_no_set))
				(s #"yc_last M W N (ym_octet (pAdd P i)) y → yc_sync M W N (ym_action (ym_label kind_read (ym_octet (pAdd P i)) ord_na x) empty_class A C) (ym_action (ym_label kind_read (ym_octet (pAdd P i)) ord_na y) empty_class A C)" r)
				(e #"U = ym_action (ym_label kind_read (ym_octet (pAdd P i)) ord_na x) empty_class A C ∧ V = ym_action (ym_label kind_read (ym_octet (pAdd P i)) ord_na y) empty_class A C → (yc_sync M W N U V ↔ yc_sync M W N (ym_action (ym_label kind_read (ym_octet (pAdd P i)) ord_na x) empty_class A C) (ym_action (ym_label kind_read (ym_octet (pAdd P i)) ord_na y) empty_class A C))" (by congr))
				(h #"B = yc_lastbytes M W N P K ∧ (bytes_at Z i x ∧ U = ym_action (ym_label kind_read (ym_octet (pAdd P i)) ord_na x) empty_class A C) → bytes_at B i y ∧ V = ym_action (ym_label kind_read (ym_octet (pAdd P i)) ord_na y) empty_class A C → yc_sync M W N U V" (by taut c l s e))
				(!! opsElim x (exp (!! opsElim y h)))))
		(theorem F yc_take_pair ((M W N K Z B A C U V class) (p set))
			#"ym_take p K Z A C U ∧ ym_take p K B A C V ∧ B = yc_lastbytes M W N p K → yc_block M W N U K V K K"
			(proof
				(a #"ym_take p K Z A C U → seq_of U K seq_univ" (Lsyl yc_shape_seq yc_shape_take))
				(b #"ym_take p K B A C V → seq_of V K seq_univ" (Lsyl yc_shape_seq yc_shape_take))
				(s #"ym_take p K Z A C U → word_below K i → ∃ x (bytes_at Z i x ∧ value U i = ym_action (ym_label kind_read (ym_octet (pAdd p i)) ord_na x) empty_class A C)" (!! yc_take_value x))
				(t #"ym_take p K B A C V → word_below K i → ∃ y (bytes_at B i y ∧ value V i = ym_action (ym_label kind_read (ym_octet (pAdd p i)) ord_na y) empty_class A C)" (!! yc_take_value y))
				(r #"B = yc_lastbytes M W N p K → ∃ x (bytes_at Z i x ∧ value U i = ym_action (ym_label kind_read (ym_octet (pAdd p i)) ord_na x) empty_class A C) → ∃ y (bytes_at B i y ∧ value V i = ym_action (ym_label kind_read (ym_octet (pAdd p i)) ord_na y) empty_class A C) → yc_sync M W N (value U i) (value V i)" (!! yc_take_sync x y))
				(h #"ym_take p K Z A C U ∧ ym_take p K B A C V ∧ B = yc_lastbytes M W N p K → word_below K i → yc_sync M W N (value U i) (value V i)" (by taut s t r))
				(Lmpd (!! yc_all_sync_of i h) (sylc yc_block_reads (Lsyl a anll) (Lsyl b anlr)))))
		(theorem F yc_take_some ((P K B A C class) (bound v set))
			#"bytes_seq B K → ∃ v ym_take P K B A C v"
			(proof
				(m #"bytes_seq B K → ∃ v v = ym_filled kind_read P K B A C" (Lsyl (!! seq_materialize v) ym_filled_seq))
				(h #"bytes_seq B K → v = ym_filled kind_read P K B A C → ym_take P K B A C v" (exp Lid))
				(Lmpd m (!! eximd v h))))
		(theorem F yc_take_pack ((M W N K Z B A C U class) (p set) (bound v set))
			#"ym_take p K Z A C U → bytes_seq B K ∧ B = yc_lastbytes M W N p K → ∃ v (ym_take p K B A C v ∧ yc_block M W N U K v K K)"
			(proof
				(m #"bytes_seq B K → ∃ v ym_take p K B A C v" (!! yc_take_some v))
				(r #"ym_take p K Z A C U ∧ ym_take p K B A C v ∧ B = yc_lastbytes M W N p K → yc_block M W N U K v K K" yc_take_pair)
				(h #"ym_take p K Z A C U ∧ (bytes_seq B K ∧ B = yc_lastbytes M W N p K) → ym_take p K B A C v → ym_take p K B A C v ∧ yc_block M W N U K v K K" (by taut r))
				(exp (Lmpd (Lsyl m anrl) (!! eximd v h)))))
		(theorem F yc_probe_take ((P T M W N A C class) (p k z w set) (bound b v set))
			#"ym_wf P T M → yc_shape W N → ym_take p k z A C w → ∃ b ∃ v (ym_take p k b A C v ∧ yc_block M W N w k v k k)"
			(proof
				(n #"ym_take p k z A C w → pNat k" (Lsyl seq_nat (Lsyl yc_shape_seq yc_shape_take)))
				(m #"ym_wf P T M → yc_shape W N → pNat k → ∃ b (bytes_seq b k ∧ b = yc_lastbytes M W N p k)" (!! yc_lastbytes_some b))
				(h #"ym_take p k z A C w → ∃ b (bytes_seq b k ∧ b = yc_lastbytes M W N p k) → ∃ b ∃ v (ym_take p k b A C v ∧ yc_block M W N w k v k k)" (!! eximd b (!! yc_take_pack v)))
				(by taut n m h)))
	))
