(define-library (model yair raw lastbytes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw lasttype) F) model/yair/raw/lasttype:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/lastbytes"))
		(import-unit F model/yair/raw/lasttype:F)
		# Each octet takes its last value, even when the base is not a number
		(def F local yc_lastbytes ((M W N A K class) (dummy i b set)) class
			#"relationClass i b (word_below K i ∧ yc_last M W N (ym_octet (pAdd A i)) b)")
		(theorem F yc_lastbytes_at ((M W N A K class) (i b set))
			#"bytes_at (yc_lastbytes M W N A K) i b ↔ word_below K i ∧ yc_last M W N (ym_octet (pAdd A i)) b"
			(proof
				(c #"j = i ∧ v = b → (word_below K j ∧ yc_last M W N (ym_octet (pAdd A j)) v ↔ word_below K i ∧ yc_last M W N (ym_octet (pAdd A i)) b)" (by subst))
				(r #"pair i b ∈ yc_lastbytes M W N A K ↔ word_below K i ∧ yc_last M W N (ym_octet (pAdd A i)) b" (!! ym_rel_class j v c))
				(bitr yq_pair_at r)))
		(theorem F yc_lastbytes_total ((P T M W N A K class) (i set) (bound b set))
			#"ym_wf P T M ∧ yc_shape W N ∧ is_set A → word_below K i → ∃ b bytes_at (yc_lastbytes M W N A K) i b"
			(proof
				(n #"word_below K i → pNat i" (word_belowNat Lid))
				(s #"is_set A → pNat i → is_set (pAdd A i)" yq_add_set)
				(z #"paLT mz word_mod8" (by lia))
				(t #"is_set (pAdd A i) → yc_typed (ym_octet (pAdd A i)) mz" (Lmpd (La1i (iani pZeroNat z)) yc_typed_octet_at))
				(e #"ym_wf P T M → yc_shape W N → yc_typed (ym_octet (pAdd A i)) mz → ∃ b yc_last M W N (ym_octet (pAdd A i)) b" (!! yc_last_some b))
				(a #"word_below K i → yc_last M W N (ym_octet (pAdd A i)) b → bytes_at (yc_lastbytes M W N A K) i b" (exp (bi2i yc_lastbytes_at)))
				(h #"word_below K i → ∃ b yc_last M W N (ym_octet (pAdd A i)) b → ∃ b bytes_at (yc_lastbytes M W N A K) i b" (!! eximd b a))
				(by taut n s t e h)))
		(theorem F yc_last_octet_bound ((M W N A class) (b set))
			#"yc_shape W N → is_set A → yc_last M W N (ym_octet A) b → word_below word_mod8 b"
			(proof
				(t #"yc_shape W N → yc_last M W N (ym_octet A) b → yc_typed (ym_octet A) b" yc_last_typed)
				(c #"j = A → (yc_typed (ym_octet j) b ↔ yc_typed (ym_octet A) b)" (by congr))
				(o #"yc_typed (ym_octet j) b → pNat b ∧ paLT b word_mod8" yc_octet_typed)
				(l #"pNat b ∧ paLT b word_mod8 → word_below word_mod8 b" (iand (Lsyl lit_fin anl) anr))
				(h #"j = A → yc_typed (ym_octet A) b → word_below word_mod8 b" (by taut c o l))
				(g #"is_set A → yc_typed (ym_octet A) b → word_below word_mod8 b" (!! eex j h))
				(by taut t g)))
		(theorem F yc_lastbytes_bound ((M W N A K class) (i b set))
			#"yc_shape W N ∧ is_set A → bytes_at (yc_lastbytes M W N A K) i b → word_below K i ∧ word_below word_mod8 b"
			(proof
				(a #"bytes_at (yc_lastbytes M W N A K) i b ↔ word_below K i ∧ yc_last M W N (ym_octet (pAdd A i)) b" yc_lastbytes_at)
				(n #"word_below K i → pNat i" (word_belowNat Lid))
				(s #"is_set A → pNat i → is_set (pAdd A i)" yq_add_set)
				(t #"yc_shape W N → is_set (pAdd A i) → yc_last M W N (ym_octet (pAdd A i)) b → word_below word_mod8 b" yc_last_octet_bound)
				(by taut a n s t)))
		(theorem F yc_lastbytes_one ((M W N A K class) (i b c set))
			#"bytes_at (yc_lastbytes M W N A K) i b → bytes_at (yc_lastbytes M W N A K) i c → b =s c"
			(proof
				(a #"bytes_at (yc_lastbytes M W N A K) i b ↔ word_below K i ∧ yc_last M W N (ym_octet (pAdd A i)) b" yc_lastbytes_at)
				(d #"bytes_at (yc_lastbytes M W N A K) i c ↔ word_below K i ∧ yc_last M W N (ym_octet (pAdd A i)) c" yc_lastbytes_at)
				(u #"yc_last M W N (ym_octet (pAdd A i)) b → yc_last M W N (ym_octet (pAdd A i)) c → b = c" yc_last_one)
				(e #"b = c ↔ b =s c" mSetEq)
				(by taut a d u e)))
		(theorem F yc_lastbytes_seq ((P T M W N A K class))
			#"ym_wf P T M → yc_shape W N → is_set A → pNat K → bytes_seq (yc_lastbytes M W N A K) K"
			(proof
				(o #"∀ t (t ∈_class relationClass i b (word_below K i ∧ yc_last M W N (ym_octet (pAdd A i)) b) → ∃ i ∃ b zOp i b t)" (!! ax_gen t bytes_cleanRel))
				(s #"∀ t (t ∈_class yc_lastbytes M W N A K → ∃ i ∃ b zOp i b t)" o)
				(a #"ym_wf P T M ∧ yc_shape W N ∧ is_set A → ∀ i (word_below K i → ∃ b bytes_at (yc_lastbytes M W N A K) i b)" (!! iald i (!! yc_lastbytes_total b)))
				(d #"yc_shape W N ∧ is_set A → ∀ i ∀ b (bytes_at (yc_lastbytes M W N A K) i b → word_below K i ∧ word_below word_mod8 b)" (!! iald i (!! iald b yc_lastbytes_bound)))
				(u #"∀ i ∀ b ∀ c (bytes_at (yc_lastbytes M W N A K) i b → bytes_at (yc_lastbytes M W N A K) i c → b =s c)" (!! ax_gen i (!! ax_gen b (!! ax_gen c yc_lastbytes_one))))
				(exp (exp (exp (iand (iand (iand (iand anr (La1i s)) (anwl a)) (Lsyl d (iand anllr anlr))) (La1i u)))))))
		(theorem F yc_lastbytes_some ((P T M W N class) (a k set) (bound z set))
			#"ym_wf P T M → yc_shape W N → pNat k → ∃ z (bytes_seq z k ∧ z = yc_lastbytes M W N a k)"
			(proof
				(s #"ym_wf P T M → yc_shape W N → is_set a → pNat k → bytes_seq (yc_lastbytes M W N a k) k" yc_lastbytes_seq)
				(b #"bytes_seq (yc_lastbytes M W N a k) k ↔ seq_of (yc_lastbytes M W N a k) k seq_octets" seq_bytes)
				(m #"seq_of (yc_lastbytes M W N a k) k seq_octets → ∃ z z = yc_lastbytes M W N a k" (!! seq_materialize z))
				(c #"z = yc_lastbytes M W N a k → (bytes_seq z k ↔ bytes_seq (yc_lastbytes M W N a k) k)" (by congr))
				(f #"bytes_seq (yc_lastbytes M W N a k) k → z = yc_lastbytes M W N a k → bytes_seq z k ∧ z = yc_lastbytes M W N a k" (by taut c))
				(g #"bytes_seq (yc_lastbytes M W N a k) k → ∃ z z = yc_lastbytes M W N a k → ∃ z (bytes_seq z k ∧ z = yc_lastbytes M W N a k)" (!! eximd z f))
				(t #"is_set a" set_is_set)
				(by taut s b m g t)))
		# Pack the octets for a non-atomic load
		(theorem F yc_lastbytes_pack ((P T M W N class) (a k y set) (bound x set))
			#"ym_wf P T M → yc_shape W N → pNat a ∧ pNat k → yb_bits (pMul u8 k) y → ∃ x (yb_bits (pMul u8 k) x ∧ mem_raw_le k x = yc_lastbytes M W N a k)"
			(proof
				(s #"ym_wf P T M → yc_shape W N → is_set a → pNat k → bytes_seq (yc_lastbytes M W N a k) k" yc_lastbytes_seq)
				(t #"is_set a" set_is_set)
				(p #"pNat k → bytes_seq (yc_lastbytes M W N a k) k → ∃ x (word_below (word_pow word_mod8 k) x ∧ mem_raw_le k x = yc_lastbytes M W N a k)" (!! yp_pack x))
				(b #"pNat k → yb_bits (pMul u8 k) y → word_below (word_pow word_mod8 k) x → yb_bits (pMul u8 k) x" yc_word_bits)
				(f #"pNat k ∧ yb_bits (pMul u8 k) y → word_below (word_pow word_mod8 k) x ∧ mem_raw_le k x = yc_lastbytes M W N a k → yb_bits (pMul u8 k) x ∧ mem_raw_le k x = yc_lastbytes M W N a k" (by taut b))
				(g #"pNat k ∧ yb_bits (pMul u8 k) y → ∃ x (word_below (word_pow word_mod8 k) x ∧ mem_raw_le k x = yc_lastbytes M W N a k) → ∃ x (yb_bits (pMul u8 k) x ∧ mem_raw_le k x = yc_lastbytes M W N a k)" (!! eximd x f))
				(by taut s t p g)))
		(theorem F yc_lastbytes_lookup ((M W N A K class) (x i b set))
			#"mem_raw_le K x = yc_lastbytes M W N A K → word_below K i → word_octet x i b → yc_last M W N (ym_octet (pAdd A i)) b"
			(proof
				(v #"mem_raw_le K x = yc_lastbytes M W N A K → (bytes_at (mem_raw_le K x) i b ↔ bytes_at (yc_lastbytes M W N A K) i b)" seq_edgeCong)
				(o #"bytes_at (mem_raw_le K x) i b ↔ word_below K i ∧ word_octet x i b" yq_word_at)
				(a #"bytes_at (yc_lastbytes M W N A K) i b ↔ word_below K i ∧ yc_last M W N (ym_octet (pAdd A i)) b" yc_lastbytes_at)
				(by taut v o a)))
		# An atomic load takes the last value at the word location instead
		(theorem F yc_lastword_some ((P T M W N class) (a k y set) (bound x set))
			#"ym_wf P T M → yc_shape W N → pNat a ∧ pNat k → yb_bits (pMul u8 k) y → ∃ x (yb_bits (pMul u8 k) x ∧ yc_last M W N (ym_word a k) x)"
			(proof
				(t #"(pNat a ∧ pNat k) ∧ yb_bits (pMul u8 k) y → yc_typed (ym_word a k) y" yc_typed_word_at)
				(e #"ym_wf P T M → yc_shape W N → yc_typed (ym_word a k) y → ∃ x yc_last M W N (ym_word a k) x" (!! yc_last_some x))
				(b #"yc_shape W N → yc_last M W N (ym_word a k) x → yc_typed (ym_word a k) x" yc_last_typed)
				(w #"yc_typed (ym_word a k) x → (pNat a ∧ pNat k) ∧ yb_bits (pMul u8 k) x" yc_word_typed)
				(f #"yc_shape W N → yc_last M W N (ym_word a k) x → yb_bits (pMul u8 k) x ∧ yc_last M W N (ym_word a k) x" (by taut b w))
				(g #"yc_shape W N → ∃ x yc_last M W N (ym_word a k) x → ∃ x (yb_bits (pMul u8 k) x ∧ yc_last M W N (ym_word a k) x)" (!! eximd x f))
				(by taut t e g)))
	))
