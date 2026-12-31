(define-library (model yair raw padded)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw locations) F) model/yair/raw/locations:)
		(prefix (only (model yair raw unpacking) F) model/yair/raw/unpacking:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/padded"))
		(import-unit F model/yair/raw/locations:F)
		(import-unit F model/yair/raw/unpacking:F)
		# Each entry has a numeric address and an octet
		(theorem F yc_wf_bounds ((P T M class) (i b set)) #"ym_wf P T M → bytes_at M i b → word_below word_mod64 i ∧ word_below word_mod8 b"
			(proof
				(m0 #"ym_wf P T M → ∀ q (q ∈ T → ∃ t ∃ y (q = pair t y ∧ ¬ t = tid_init ∧ value T t = y ∧ value_defined T t ∧ ∃ k pr y (pr mz k) ∈ P)) ∧ ∀ q (q ∈ M → ∃ a ∃ v (q = pair a v ∧ word_below word_mod64 a ∧ word_below word_mod8 v ∧ value_defined M a)) ∧ ∃ l yb_layout P l" Lid)
				(m #"ym_wf P T M → ∀ q (q ∈ M → ∃ a ∃ v (q = pair a v ∧ word_below word_mod64 a ∧ word_below word_mod8 v ∧ value_defined M a))" (by taut m0))
				(w #"ym_wf P T M → p ∈ M → ∃ a ∃ v (p = pair a v ∧ word_below word_mod64 a ∧ word_below word_mod8 v ∧ value_defined M a)" (by inst m p))
				(e #"p = pair i b → p = pair a v → pair i b = pair a v" Teqtr3)
				(j #"pair i b = pair a v → i = a ∧ b = v" pair_inj_set)
				(c #"i = a ∧ b = v → (word_below word_mod64 i ∧ word_below word_mod8 b ↔ word_below word_mod64 a ∧ word_below word_mod8 v)" (by subst))
				(f #"p = pair i b → p = pair a v ∧ word_below word_mod64 a ∧ word_below word_mod8 v ∧ value_defined M a → word_below word_mod64 i ∧ word_below word_mod8 b" (by taut e j c))
				(g #"p = pair i b → ∃ a ∃ v (p = pair a v ∧ word_below word_mod64 a ∧ word_below word_mod8 v ∧ value_defined M a) → word_below word_mod64 i ∧ word_below word_mod8 b" (!! opsElim a (!! opsElim v f)))
				(d #"p = pair i b → (p ∈ M ↔ pair i b ∈ M)" (by congr))
				(r #"bytes_at M i b ↔ pair i b ∈ M" yq_pair_at)
				(k1 #"p = pair i b → ym_wf P T M → bytes_at M i b → word_below word_mod64 i ∧ word_below word_mod8 b" (by taut w g d r))
				(!! pair_name p k1)))
		(theorem F yc_domain_set ((P T M class)) #"ym_wf P T M → is_set (ym_domain M)"
			(proof
				(d #"i ∈ ym_domain M ↔ value_defined M i" yq_domain_at)
				(a #"value_defined M i → ∃ b bytes_at M i b" (!! yq_defined_some b))
				(w #"ym_wf P T M → bytes_at M i b → word_below word_mod64 i ∧ word_below word_mod8 b" yc_wf_bounds)
				(n #"word_below word_mod64 i → finiteNat i" anl)
				(f #"ym_wf P T M → bytes_at M i b → finiteNat i" (by taut w n))
				(g #"ym_wf P T M → ∃ b bytes_at M i b → finiteNat i" (!! opsElim b f))
				(v #"zOmega o → (i ∈ o ↔ finiteNat i)" yq_number)
				(h #"zOmega o ∧ ym_wf P T M → i ∈ ym_domain M → i ∈ o" (by taut d a g v))
				(s #"zOmega o ∧ ym_wf P T M → ym_domain M ⊆ o" (!! iald i h))
				(r #"zOmega o → ym_wf P T M → is_set (ym_domain M)" (exp (Lsyl (ax_mp set_is_set sub_is_set) s)))
				(ax_mp (!! omegaExists o) (!! eex o r))))
		# Unmapped octets give zero, even at nonnumeric addresses
		(def F local yc_byte ((M A X class)) wff
			#"(pNat X ∧ paLT X word_mod8) ∧ ((value_defined M A ∧ value M A = X) ∨ (¬ value_defined M A ∧ X = mz))")
		(theorem F yc_byte_one ((M A X Y class)) #"yc_byte M A X → yc_byte M A Y → X = Y"
			(proof
				(v #"value M A = X → value M A = Y → X = Y" Teqtr3)
				(z #"X = mz → Y = mz → X = Y" (exp (mEqTrd anl (opsSym anr))))
				(by taut v z (yc_byte M A X) (yc_byte M A Y))))
		(theorem F yc_byte_at ((P T M class) (a b set)) #"ym_wf P T M → bytes_at M a b → yc_byte M a b"
			(proof
				(w #"ym_wf P T M → bytes_at M a b → word_below word_mod64 a ∧ word_below word_mod8 b" yc_wf_bounds)
				(n #"word_below word_mod8 b → pNat b ∧ paLT b word_mod8" (iand (word_belowNat Lid) anr))
				(f #"ym_wf P T M → bytes_at M a b → value_defined M a" yq_wf_at)
				(v #"value_defined M a → (pair a b ∈ M ↔ value M a = b)" value_at)
				(p #"bytes_at M a b ↔ pair a b ∈ M" yq_pair_at)
				(by taut w n f v p (yc_byte M a b))))
		(theorem F yc_byte_first ((M class) (a b set)) #"yc_byte M a b → bytes_at M a b ∨ (¬ value_defined M a ∧ word_below word_mod8 b)"
			(proof
				(v #"value_defined M a → (pair a b ∈ M ↔ value M a = b)" value_at)
				(p #"bytes_at M a b ↔ pair a b ∈ M" yq_pair_at)
				(l #"pNat b ∧ paLT b word_mod8 → word_below word_mod8 b" (iand (Lsyl lit_fin anl) anr))
				(by taut v p l (yc_byte M a b))))
		(theorem F yc_byte_some ((P T M class) (a set) (bound b set)) #"ym_wf P T M → ∃ b yc_byte M a b"
			(proof
				(d #"value_defined M a → ∃ b bytes_at M a b" (!! yq_defined_some b))
				(m #"ym_wf P T M → ∃ b bytes_at M a b → ∃ b yc_byte M a b" (!! eximd b yc_byte_at))
				(n #"pNat mz" pZeroNat)
				(l #"paLT mz word_mod8" (by lia))
				(c #"b = mz → (pNat b ∧ paLT b word_mod8 ↔ pNat mz ∧ paLT mz word_mod8)" (by congr))
				(z #"¬ value_defined M a → b = mz → yc_byte M a b" (by taut c n l (yc_byte M a b)))
				(f #"¬ value_defined M a → ∃ b yc_byte M a b" (Lmpd (La1i ym_no_set) (!! eximd b z)))
				(by taut d m f)))
		# Each window is a sequence, including when only some octets are mapped
		(def F local yc_padded ((M A K class) (dummy i b set)) class
			#"relationClass i b (word_below K i ∧ yc_byte M (pAdd A i) b)")
		(theorem F yc_padded_at ((M A K class) (i b set)) #"bytes_at (yc_padded M A K) i b ↔ word_below K i ∧ yc_byte M (pAdd A i) b"
			(proof
				(c #"j = i ∧ v = b → (word_below K j ∧ yc_byte M (pAdd A j) v ↔ word_below K i ∧ yc_byte M (pAdd A i) b)" (by subst))
				(r #"pair i b ∈ yc_padded M A K ↔ word_below K i ∧ yc_byte M (pAdd A i) b" (!! ym_rel_class j v c))
				(bitr yq_pair_at r)))
		(theorem F yc_padded_total ((P T M A K class) (i set) (bound b set))
			#"ym_wf P T M ∧ pNat A ∧ pNat K → word_below K i → ∃ b bytes_at (yc_padded M A K) i b"
			(proof
				(n #"word_below K i → pNat i" (word_belowNat Lid))
				(p #"pNat A → pNat i → pNat (pAdd A i)" pAddNat)
				(s #"pNat (pAdd A i) → is_set (pAdd A i)" (!! eximi j anr))
				(m #"ym_wf P T M → ∃ b yc_byte M j b" (!! yc_byte_some b))
				(c #"j = pAdd A i → (yc_byte M j b ↔ yc_byte M (pAdd A i) b)" (by congr))
				(a #"bytes_at (yc_padded M A K) i b ↔ word_below K i ∧ yc_byte M (pAdd A i) b" yc_padded_at)
				(f #"j = pAdd A i ∧ word_below K i → yc_byte M j b → bytes_at (yc_padded M A K) i b" (by taut c a))
				(g #"j = pAdd A i ∧ word_below K i → ∃ b yc_byte M j b → ∃ b bytes_at (yc_padded M A K) i b" (!! eximd b f))
				(h #"j = pAdd A i → ym_wf P T M → word_below K i → ∃ b bytes_at (yc_padded M A K) i b" (by taut m g))
				(r #"is_set (pAdd A i) → ym_wf P T M → word_below K i → ∃ b bytes_at (yc_padded M A K) i b" (!! eex j h))
				(by taut n p s r)))
		(theorem F yc_padded_bound ((M A K class) (i b set))
			#"bytes_at (yc_padded M A K) i b → word_below K i ∧ word_below word_mod8 b"
			(proof
				(a #"bytes_at (yc_padded M A K) i b ↔ word_below K i ∧ yc_byte M (pAdd A i) b" yc_padded_at)
				(l #"pNat b ∧ paLT b word_mod8 → word_below word_mod8 b" (iand (Lsyl lit_fin anl) anr))
				(by taut a l (yc_byte M (pAdd A i) b))))
		(theorem F yc_padded_one ((M A K class) (i b c set))
			#"bytes_at (yc_padded M A K) i b → bytes_at (yc_padded M A K) i c → b =s c"
			(proof
				(a #"bytes_at (yc_padded M A K) i b ↔ word_below K i ∧ yc_byte M (pAdd A i) b" yc_padded_at)
				(d #"bytes_at (yc_padded M A K) i c ↔ word_below K i ∧ yc_byte M (pAdd A i) c" yc_padded_at)
				(u #"yc_byte M (pAdd A i) b → yc_byte M (pAdd A i) c → b = c" yc_byte_one)
				(e #"b = c ↔ b =s c" mSetEq)
				(by taut a d u e)))
		(theorem F yc_padded_seq ((P T M A K class)) #"ym_wf P T M ∧ pNat A ∧ pNat K → bytes_seq (yc_padded M A K) K"
			(proof
				(o #"∀ t (t ∈_class relationClass i b (word_below K i ∧ yc_byte M (pAdd A i) b) → ∃ i ∃ b zOp i b t)" (!! ax_gen t bytes_cleanRel))
				(s #"∀ t (t ∈_class yc_padded M A K → ∃ i ∃ b zOp i b t)" o)
				(a #"ym_wf P T M ∧ pNat A ∧ pNat K → ∀ i (word_below K i → ∃ b bytes_at (yc_padded M A K) i b)" (!! iald i (!! yc_padded_total b)))
				(b1 #"∀ i ∀ b (bytes_at (yc_padded M A K) i b → word_below K i ∧ word_below word_mod8 b)" (!! ax_gen i (!! ax_gen b yc_padded_bound)))
				(u #"∀ i ∀ b ∀ c (bytes_at (yc_padded M A K) i b → bytes_at (yc_padded M A K) i c → b =s c)" (!! ax_gen i (!! ax_gen b (!! ax_gen c yc_padded_one))))
				(iand (iand (iand (iand anr (La1i s)) a) (La1i b1)) (La1i u))))
		# Pack at the width of an existing value
		(def F local yc_word ((M A K X class)) wff
			#"(pNat A ∧ pNat K) ∧ (yb_bits (pMul u8 K) X ∧ mem_raw_le K X = yc_padded M A K)")
		(theorem F yc_word_bits ((K Y class) (x set)) #"pNat K → yb_bits (pMul u8 K) Y → word_below (word_pow word_mod8 K) x → yb_bits (pMul u8 K) x"
			(proof
				(l #"pNat K → (paLT x (pow2 (pMul u8 K)) ↔ paLT x (word_pow word_mod8 K))" (Lsyl ordLtCongR yp_pow))
				(n #"word_below (word_pow word_mod8 K) x → pNat x ∧ paLT x (word_pow word_mod8 K)" (iand (word_belowNat Lid) anr))
				(by taut l n (yb_bits (pMul u8 K) Y) (yb_bits (pMul u8 K) x))))
		(theorem F yc_word_some ((P T M A K Y class) (bound x set))
			#"ym_wf P T M → pNat A ∧ pNat K → yb_bits (pMul u8 K) Y → ∃ x yc_word M A K x"
			(proof
				(s #"ym_wf P T M ∧ pNat A ∧ pNat K → bytes_seq (yc_padded M A K) K" yc_padded_seq)
				(p #"pNat K → bytes_seq (yc_padded M A K) K → ∃ x (word_below (word_pow word_mod8 K) x ∧ mem_raw_le K x = yc_padded M A K)" (!! yp_pack x))
				(b #"pNat K → yb_bits (pMul u8 K) Y → word_below (word_pow word_mod8 K) x → yb_bits (pMul u8 K) x" yc_word_bits)
				(f #"pNat A ∧ pNat K ∧ yb_bits (pMul u8 K) Y → word_below (word_pow word_mod8 K) x ∧ mem_raw_le K x = yc_padded M A K → yc_word M A K x" (by taut b (yc_word M A K x)))
				(g #"pNat A ∧ pNat K ∧ yb_bits (pMul u8 K) Y → ∃ x (word_below (word_pow word_mod8 K) x ∧ mem_raw_le K x = yc_padded M A K) → ∃ x yc_word M A K x" (!! eximd x f))
				(by taut s p g)))
		(theorem F yc_word_one ((M A K X Y class)) #"yc_word M A K X → yc_word M A K Y → X = Y"
			(proof
				(e #"mem_raw_le K X = yc_padded M A K → mem_raw_le K Y = yc_padded M A K → mem_raw_le K X = mem_raw_le K Y" (exp (mEqTrd anl (opsSym anr))))
				(i #"pNat K → yb_bits (pMul u8 K) X → yb_bits (pMul u8 K) Y → mem_raw_le K X = mem_raw_le K Y → X = Y" yp_inj)
				(by taut e i (yc_word M A K X) (yc_word M A K Y))))
		(theorem F yc_word_agrees ((P T M A K class) (x set)) #"ym_wf P T M → yc_word M A K x → yq_agrees M A K x"
			(proof
				(p #"bytes_at M j b ↔ pair j b ∈ M" yq_pair_at)
				(a #"ym_wf P T M → bytes_at M j b → yc_byte M j b" yc_byte_at)
				(c #"j = pAdd A i → ((pair j b ∈ M → yc_byte M j b) ↔ (pair (pAdd A i) b ∈ M → yc_byte M (pAdd A i) b))" (by congr))
				(f #"j = pAdd A i → ym_wf P T M → pair (pAdd A i) b ∈ M → yc_byte M (pAdd A i) b" (by taut p a c))
				(g #"is_set (pAdd A i) → ym_wf P T M → pair (pAdd A i) b ∈ M → yc_byte M (pAdd A i) b" (!! eex j f))
				(n #"pNat A → is_set A" (!! eximi j anr))
				(l #"word_below K i → pNat i" (word_belowNat Lid))
				(s #"is_set A → pNat i → is_set (pAdd A i)" yq_add_set)
				(d #"bytes_at (yc_padded M A K) i b ↔ word_below K i ∧ yc_byte M (pAdd A i) b" yc_padded_at)
				(v #"mem_raw_le K x = yc_padded M A K → (bytes_at (mem_raw_le K x) i b ↔ bytes_at (yc_padded M A K) i b)" seq_edgeCong)
				(o #"bytes_at (mem_raw_le K x) i b ↔ word_below K i ∧ word_octet x i b" yq_word_at)
				(h #"ym_wf P T M ∧ yc_word M A K x → word_below K i ∧ pair (pAdd A i) b ∈ M → word_octet x i b" (by taut g n l s d v o (yc_word M A K x)))
				(exp (!! iald i (!! iald b h)))))
	))
