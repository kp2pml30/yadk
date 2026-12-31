(define-library (model yair raw probeactions)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw probeoctets) F) model/yair/raw/probeoctets:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/probeactions"))
		(import-unit F model/yair/raw/probeoctets:F)
		(theorem F yc_probe_actions_def ((P K O Z D A C V J class))
			#"(O = ord_na ∧ J = K ∧ V = ym_octets kind_read P K O Z D A C) ∨ (¬ O = ord_na ∧ J = u1 ∧ V = bytes_one (ym_action (ym_label kind_read (ym_word P K) O Z) D A C)) → ym_actions kind_read P K O Z D A C V J" 'Lid)
		# The block supplies a sequence and hence a set of new actions
		(theorem F yc_probe_action_pack ((bound v set) (G wff) (M W N P K O Z D A C U J V class)
				(a #"G → v = V → ym_actions kind_read P K O Z D A C v J"))
			#"G → yb_bits (pMul u8 K) Z → yc_block M W N U J V J J → ∃ v (yb_bits (pMul u8 K) Z ∧ ym_actions kind_read P K O Z D A C v J ∧ yc_block M W N U J v J J)"
			(proof
				(s #"yc_block M W N U J V J J → ∃ v v = V" (Lsyl (!! seq_materialize v) yc_block_seq_r))
				(c #"v = V → (yc_block M W N U J v J J ↔ yc_block M W N U J V J J)" (by congr))
				(h #"G ∧ yb_bits (pMul u8 K) Z ∧ yc_block M W N U J V J J → v = V → yb_bits (pMul u8 K) Z ∧ ym_actions kind_read P K O Z D A C v J ∧ yc_block M W N U J v J J" (by taut a c))
				(exp (exp (Lmpd (anwr s) (!! eximd v h))))))
		(theorem F yc_probe_load_octets ((M W N P K D A C U J class) (o y z set) (bound v set))
			#"pNat K ∧ pNat y ∧ (o = ord_na ∧ J = K ∧ U = ym_octets kind_read P K o y D A C) → yb_bits (pMul u8 K) z ∧ mem_raw_le K z = yc_lastbytes M W N P K → ∃ v (yb_bits (pMul u8 K) z ∧ ym_actions kind_read P K o z D A C v J ∧ yc_block M W N U J v J J)"
			(proof
				(n #"yb_bits (pMul u8 K) z → pNat z" yq_bits_nat)
				(b #"pNat K ∧ pNat y ∧ pNat z → mem_raw_le K z = yc_lastbytes M W N P K → yc_block M W N (ym_octets kind_read P K o y D A C) K (ym_octets kind_read P K o z D A C) K K" yc_probe_octets)
				(c #"J = K ∧ U = ym_octets kind_read P K o y D A C → (yc_block M W N U J (ym_octets kind_read P K o z D A C) J J ↔ yc_block M W N (ym_octets kind_read P K o y D A C) K (ym_octets kind_read P K o z D A C) K K)" (by congr))
				(a #"o = ord_na ∧ J = K → v = ym_octets kind_read P K o z D A C → ym_actions kind_read P K o z D A C v J" (exp (Lsyl yc_probe_actions_def orl)))
				(f #"o = ord_na ∧ J = K → yb_bits (pMul u8 K) z → yc_block M W N U J (ym_octets kind_read P K o z D A C) J J → ∃ v (yb_bits (pMul u8 K) z ∧ ym_actions kind_read P K o z D A C v J ∧ yc_block M W N U J v J J)" (!! yc_probe_action_pack v a))
				(by taut n b c f)))
		(theorem F yc_probe_load_word ((M W N P K D A C U J class) (o y z set) (bound v set))
			#"¬ o = ord_na ∧ J = u1 ∧ U = bytes_one (ym_action (ym_label kind_read (ym_word P K) o y) D A C) → yb_bits (pMul u8 K) z ∧ yc_last M W N (ym_word P K) z → ∃ v (yb_bits (pMul u8 K) z ∧ ym_actions kind_read P K o z D A C v J ∧ yc_block M W N U J v J J)"
			(proof
				(b #"yc_last M W N (ym_word P K) z → yc_block M W N (bytes_one (ym_action (ym_label kind_read (ym_word P K) o y) D A C)) u1 (bytes_one (ym_action (ym_label kind_read (ym_word P K) o z) D A C)) u1 u1" (Lsyl (yc_block_one_one ym_action_set ym_action_set) (yc_sync_plain ym_word_set)))
				(c #"J = u1 ∧ U = bytes_one (ym_action (ym_label kind_read (ym_word P K) o y) D A C) → (yc_block M W N U J (bytes_one (ym_action (ym_label kind_read (ym_word P K) o z) D A C)) J J ↔ yc_block M W N (bytes_one (ym_action (ym_label kind_read (ym_word P K) o y) D A C)) u1 (bytes_one (ym_action (ym_label kind_read (ym_word P K) o z) D A C)) u1 u1)" (by congr))
				(a #"¬ o = ord_na ∧ J = u1 → v = bytes_one (ym_action (ym_label kind_read (ym_word P K) o z) D A C) → ym_actions kind_read P K o z D A C v J" (exp (Lsyl yc_probe_actions_def orr)))
				(f #"¬ o = ord_na ∧ J = u1 → yb_bits (pMul u8 K) z → yc_block M W N U J (bytes_one (ym_action (ym_label kind_read (ym_word P K) o z) D A C)) J J → ∃ v (yb_bits (pMul u8 K) z ∧ ym_actions kind_read P K o z D A C v J ∧ yc_block M W N U J v J J)" (!! yc_probe_action_pack v a))
				(by taut b c f)))
		(theorem F yc_probe_load_actions ((P T M W N D A C class) (p k l o y w n set) (bound z v set))
			#"ym_wf P T M → yc_shape W N → ym_access p k l o → ym_load_order o → yb_bits (pMul u8 k) y → ym_actions kind_read p k o y D A C w n → ∃ z ∃ v (yb_bits (pMul u8 k) z ∧ ym_actions kind_read p k o z D A C v n ∧ yc_block M W N w n v n n)"
			(proof
				(a #"ym_actions kind_read p k o y D A C w n → (o = ord_na ∧ n = k ∧ w = ym_octets kind_read p k o y D A C) ∨ (¬ o = ord_na ∧ n = u1 ∧ w = bytes_one (ym_action (ym_label kind_read (ym_word p k) o y) D A C))" Lid)
				(pk #"ym_access p k l o → pNat p ∧ pNat k" (iand yq_access_base ym_access_nat))
				(yn #"yb_bits (pMul u8 k) y → pNat y" yq_bits_nat)
				(b #"ym_wf P T M → yc_shape W N → pNat p ∧ pNat k → yb_bits (pMul u8 k) y → ∃ z (yb_bits (pMul u8 k) z ∧ mem_raw_le k z = yc_lastbytes M W N p k)" (!! yc_lastbytes_pack z))
				(r #"ym_wf P T M → yc_shape W N → pNat p ∧ pNat k → yb_bits (pMul u8 k) y → ∃ z (yb_bits (pMul u8 k) z ∧ yc_last M W N (ym_word p k) z)" (!! yc_lastword_some z))
				(f #"pNat k ∧ pNat y ∧ (o = ord_na ∧ n = k ∧ w = ym_octets kind_read p k o y D A C) → ∃ z (yb_bits (pMul u8 k) z ∧ mem_raw_le k z = yc_lastbytes M W N p k) → ∃ z ∃ v (yb_bits (pMul u8 k) z ∧ ym_actions kind_read p k o z D A C v n ∧ yc_block M W N w n v n n)" (!! eximd z (!! yc_probe_load_octets v)))
				(g #"¬ o = ord_na ∧ n = u1 ∧ w = bytes_one (ym_action (ym_label kind_read (ym_word p k) o y) D A C) → ∃ z (yb_bits (pMul u8 k) z ∧ yc_last M W N (ym_word p k) z) → ∃ z ∃ v (yb_bits (pMul u8 k) z ∧ ym_actions kind_read p k o z D A C v n ∧ yc_block M W N w n v n n)" (!! eximd z (!! yc_probe_load_word v)))
				(by taut a pk yn b r f g)))
		(theorem F yc_probe_store_tail ((P K O D A C U J class) (y set))
			#"seq_of U J seq_univ → ym_actions kind_write P K O y D A C U J → yc_tail U J mz"
			(proof
				(a #"ym_actions kind_write P K O y D A C U J → (J = K ∧ U = ym_octets kind_write P K O y D A C) ∨ (J = u1 ∧ U = bytes_one (ym_action (ym_label kind_write (ym_word P K) O y) D A C))" ym_actions_way)
				(s #"J = K ∧ U = ym_octets kind_write P K O y D A C → (seq_of U J seq_univ ↔ seq_of (ym_octets kind_write P K O y D A C) K seq_univ)" (by congr))
				(l #"J = K ∧ U = ym_octets kind_write P K O y D A C → (yc_tail U J mz ↔ yc_tail (ym_octets kind_write P K O y D A C) K mz)" (by congr))
				(r #"J = u1 ∧ U = bytes_one (ym_action (ym_label kind_write (ym_word P K) O y) D A C) → (yc_tail U J mz ↔ yc_tail (bytes_one (ym_action (ym_label kind_write (ym_word P K) O y) D A C)) u1 mz)" (by congr))
				(b #"seq_of (ym_octets kind_write P K O y D A C) K seq_univ → yc_tail (ym_octets kind_write P K O y D A C) K mz" yc_tail_octets)
				(t #"yc_tail (bytes_one (ym_action (ym_label kind_write (ym_word P K) O y) D A C)) u1 mz" (ax_mp yc_plain_not_read (yc_tail_one_none ym_action_set)))
				(by taut a s l r b t)))
		(theorem F yc_probe_store_actions ((M W N D A C class) (p k l o y w n set))
			#"ym_access p k l o → ym_store_order o → yb_bits (pMul u8 k) y → ym_actions kind_write p k o y D A C w n → yc_block M W N w n w n mz"
			(proof
				(s #"ym_access p k l o ∧ ym_store_order o ∧ yb_bits (pMul u8 k) y → ym_actions kind_write p k o y D A C w n → seq_of w n seq_univ" (syl6 yc_shape_seq yc_shape_store))
				(t #"seq_of w n seq_univ → ym_actions kind_write p k o y D A C w n → yc_tail w n mz" yc_probe_store_tail)
				(b #"seq_of w n seq_univ → seq_of w n seq_univ → yc_tail w n mz → yc_tail w n mz → yc_block M W N w n w n mz" yc_block_none)
				(by taut s t b)))
	))
