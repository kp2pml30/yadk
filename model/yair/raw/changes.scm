# What stores leave as it was: words of memory, sets of changed addresses and how they come together
(define-library (model yair raw changes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw area) F) model/yair/raw/area:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/changes"))
		(import-unit F model/yair/raw/area:F)
		(def F ya_word ((M P K W class)) wff
			#"(pNat P ∧ yb_bits (pMul u8 K) W) ∧ bytes_slice M P K = mem_raw_le K W")
		(def F ya_put ((M P K W class)) class
			#"seq_write M P (mem_raw_le K W) K")
		(def F ya_out ((S P K class) (dummy a set)) wff
			#"∀ a (a ∈ S → ¬ seq_win P K a)")

		# --Sets of addresses
		(theorem F ya_in_window ((P K class) (a set)) #"a ∈ ym_window P K ↔ seq_win P K a" (proof (by member)))
		(theorem F ya_sub_at ((S T class) (a set)) #"S ⊆ T → a ∈ S → a ∈ T" (proof (by inst (sub_class S T) a)))
		(theorem F ya_sub_of ((G wff) (S T class) (bound a set) (h #"G → a ∈ S → a ∈ T")) #"G → S ⊆ T" (proof (e #"G → ∀ a (a ∈ S → a ∈ T)" (!! iald a h)) e))
		(theorem F ya_out_at ((S P K class) (a set)) #"ya_out S P K → a ∈ S → ¬ seq_win P K a" (proof (by inst (ya_out S P K) a)))
		(theorem F ya_out_of ((G wff) (S P K class) (bound a set) (h #"G → a ∈ S → ¬ seq_win P K a")) #"G → ya_out S P K" (proof (e #"G → ∀ a (a ∈ S → ¬ seq_win P K a)" (!! iald a h)) e))
		(theorem F pub ya_out_none ((G wff) (P K class)) #"G → ya_out empty_class P K"
			(proof (e #"¬ a ∈ empty_class" in_empty) (h #"G → a ∈ empty_class → ¬ seq_win P K a" (by taut e)) (!! ya_out_of a h)))
		(theorem F ya_apart_clash ((P K Q class) (i j a set))
			#"((((pNat P ∧ pNat K) ∧ pNat Q) ∧ ¬ paLT Q (pAdd P K)) ∧ (pNat i ∧ pNat j)) ∧ (pAdd P i = a ∧ pAdd Q j = a) → ¬ paLT i K"
			(proof (by lia :cert ((2 1) (1 1) (0 -1)))))
		(theorem F ya_apart_one ((P K Q L class) (a set) (bound i j set)) #"((pNat P ∧ pNat K) ∧ (pNat Q ∧ pNat L)) ∧ ¬ paLT Q (pAdd P K) → seq_win P K a → ¬ seq_win Q L a"
			(proof
				(c #"((((pNat P ∧ pNat K) ∧ pNat Q) ∧ ¬ paLT Q (pAdd P K)) ∧ (pNat i ∧ pNat j)) ∧ (pAdd P i = a ∧ pAdd Q j = a) → ¬ paLT i K" ya_apart_clash)
				(b1 #"word_below K i → pNat i" (word_belowNat Lid))
				(b2 #"word_below L j → pNat j" (word_belowNat Lid))
				(b3 #"word_below K i ↔ finiteNat i ∧ paLT i K" Lbiid)
				(k1 #"word_below L j ∧ pAdd Q j = a → word_below K i ∧ pAdd P i = a → ¬ (((pNat P ∧ pNat K) ∧ (pNat Q ∧ pNat L)) ∧ ¬ paLT Q (pAdd P K))" (by taut c b1 b2 b3))
				(k2 #"(∃ j (word_below L j ∧ pAdd Q j = a)) → word_below K i ∧ pAdd P i = a → ¬ (((pNat P ∧ pNat K) ∧ (pNat Q ∧ pNat L)) ∧ ¬ paLT Q (pAdd P K))" (!! eex j k1))
				(k3 #"word_below K i ∧ pAdd P i = a → seq_win Q L a → ¬ (((pNat P ∧ pNat K) ∧ (pNat Q ∧ pNat L)) ∧ ¬ paLT Q (pAdd P K))" (Lcom12 k2))
				(k4 #"(∃ i (word_below K i ∧ pAdd P i = a)) → seq_win Q L a → ¬ (((pNat P ∧ pNat K) ∧ (pNat Q ∧ pNat L)) ∧ ¬ paLT Q (pAdd P K))" (!! eex i k3))
				(k5 #"seq_win P K a → seq_win Q L a → ¬ (((pNat P ∧ pNat K) ∧ (pNat Q ∧ pNat L)) ∧ ¬ paLT Q (pAdd P K))" k4)
				(by taut k5)))
		(theorem F pub ya_out_and ((G wff) (S P K Q L class) (h #"G → ya_apart Q L P K") (r #"G → ya_out S P K")) #"G → ya_out (union_class (ym_window Q L) S) P K"
			(proof
				(a1 #"((pNat Q ∧ pNat L) ∧ (pNat P ∧ pNat K)) ∧ ¬ paLT P (pAdd Q L) → seq_win Q L a → ¬ seq_win P K a" (!! ya_apart_one i j))
				(a2 #"((pNat P ∧ pNat K) ∧ (pNat Q ∧ pNat L)) ∧ ¬ paLT Q (pAdd P K) → seq_win P K a → ¬ seq_win Q L a" (!! ya_apart_one i j))
				(u #"a ∈ union_class (ym_window Q L) S ↔ a ∈ ym_window Q L ∨ a ∈ S" in_union)
				(w #"a ∈ ym_window Q L ↔ seq_win Q L a" ya_in_window)
				(o #"ya_out S P K → a ∈ S → ¬ seq_win P K a" ya_out_at)
				(k #"G → a ∈ union_class (ym_window Q L) S → ¬ seq_win P K a" (by taut h r a1 a2 u w o (ya_apart Q L P K)))
				(!! ya_out_of a k)))

		# --Words
		# The octet I of a part of the memory
		(theorem F ya_slice_at ((M P K class) (i b set) (bound j set)) #"pNat P → (pr i b ∈ bytes_slice M P K ↔ word_below K i ∧ pr (pAdd P i) b ∈ M)"
			(proof
				(m #"pr i b ∈ bytes_slice M P K ↔ word_below K i ∧ ∃ j (pAdd P i = j ∧ bytes_at M j b)" (!! yf_slice_at j))
				(x #"bytes_at M j b ↔ pr j b ∈ M" xEdge)
				(c #"pAdd P i = j → (pr (pAdd P i) b ∈ M ↔ pr j b ∈ M)" (by congr))
				(f1 #"pAdd P i = j ∧ bytes_at M j b → pr (pAdd P i) b ∈ M" (by taut x c))
				(f2 #"(∃ j (pAdd P i = j ∧ bytes_at M j b)) → pr (pAdd P i) b ∈ M" (!! eex j f1))
				(n1 #"word_below K i → pNat i" (word_belowNat Lid))
				(n2 #"pNat P → pNat i → pNat (pAdd P i)" pAddNat)
				(x1 #"bytes_at M a b ↔ pr a b ∈ M" xEdge)
				(c1 #"pAdd P i = a → (pr (pAdd P i) b ∈ M ↔ pr a b ∈ M)" (by congr))
				(s #"a = pAdd P i → pAdd P i = a" (opsSym Lid))
				(g1 #"((pNat P ∧ word_below K i) ∧ pr (pAdd P i) b ∈ M) ∧ (finiteNat a ∧ a = pAdd P i) → pAdd P i = a ∧ bytes_at M a b" (by taut x1 c1 s))
				(g2 #"((pNat P ∧ word_below K i) ∧ pr (pAdd P i) b ∈ M) ∧ (finiteNat a ∧ a = pAdd P i) → ∃ j (pAdd P i = j ∧ bytes_at M j b)" (by exi g1 a))
				(g3 #"(pNat P ∧ word_below K i) ∧ pr (pAdd P i) b ∈ M → pNat (pAdd P i)" (by taut n1 n2))
				(g4 #"(pNat P ∧ word_below K i) ∧ pr (pAdd P i) b ∈ M → ∃ j (pAdd P i = j ∧ bytes_at M j b)" (!! opsUseNat a g3 g2))
				(by taut m f2 g4)))
		(theorem F ya_same_here_at ((M N S P K class) (i b set) (bound a j set)) #"(ya_same_but M N S ∧ ya_out S P K) ∧ (pNat P ∧ word_below K i) → (pr (pAdd P i) b ∈ N ↔ pr (pAdd P i) b ∈ M)"
			(proof
				(o #"ya_out S P K → a ∈ S → ¬ seq_win P K a" ya_out_at)
				(s #"ya_same_but M N S → ¬ a ∈ S → (pr a b ∈ N ↔ pr a b ∈ M)" ya_same_at)
				(e #"a = pAdd P i → pAdd P i = a" (opsSym Lid))
				(w0 #"word_below K i ∧ pAdd P i = a → word_below K i ∧ pAdd P i = a" Lid)
				(w1 #"word_below K i ∧ pAdd P i = a → ∃ j (word_below K j ∧ pAdd P j = a)" (by exi w0 i))
				(w2 #"word_below K i ∧ pAdd P i = a → seq_win P K a" w1)
				(c1 #"a = pAdd P i → (pr a b ∈ N ↔ pr (pAdd P i) b ∈ N)" (by congr))
				(c2 #"a = pAdd P i → (pr a b ∈ M ↔ pr (pAdd P i) b ∈ M)" (by congr))
				(k #"((ya_same_but M N S ∧ ya_out S P K) ∧ (pNat P ∧ word_below K i)) ∧ (finiteNat a ∧ a = pAdd P i) → (pr (pAdd P i) b ∈ N ↔ pr (pAdd P i) b ∈ M)" (by taut o s e w2 c1 c2))
				(n1 #"word_below K i → pNat i" (word_belowNat Lid))
				(n2 #"pNat P → pNat i → pNat (pAdd P i)" pAddNat)
				(g #"(ya_same_but M N S ∧ ya_out S P K) ∧ (pNat P ∧ word_below K i) → pNat (pAdd P i)" (by taut n1 n2))
				(!! opsUseNat a g k)))
		(theorem F ya_slice_same ((M N S P K class)) #"(ya_same_but M N S ∧ ya_out S P K) ∧ pNat P → bytes_slice N P K = bytes_slice M P K"
			(proof
				(a1 #"pNat P → (pr i b ∈ bytes_slice N P K ↔ word_below K i ∧ pr (pAdd P i) b ∈ N)" (!! ya_slice_at j))
				(a2 #"pNat P → (pr i b ∈ bytes_slice M P K ↔ word_below K i ∧ pr (pAdd P i) b ∈ M)" (!! ya_slice_at j))
				(s #"(ya_same_but M N S ∧ ya_out S P K) ∧ (pNat P ∧ word_below K i) → (pr (pAdd P i) b ∈ N ↔ pr (pAdd P i) b ∈ M)" (!! ya_same_here_at a j))
				(b1 #"pair i b ∈ bytes_slice N P K ↔ pr i b ∈ bytes_slice N P K" Lbiid)
				(b2 #"pair i b ∈ bytes_slice M P K ↔ pr i b ∈ bytes_slice M P K" Lbiid)
				(k #"(ya_same_but M N S ∧ ya_out S P K) ∧ pNat P → (pair i b ∈ bytes_slice N P K ↔ pair i b ∈ bytes_slice M P K)" (by taut a1 a2 s b1 b2))
				(z #"yi_pairs (bytes_slice N P K) ∧ yi_pairs (bytes_slice M P K) → (ya_same_but M N S ∧ ya_out S P K) ∧ pNat P → bytes_slice N P K = bytes_slice M P K" (!! yi_pairs_eq i b k))
				(p1 #"yi_pairs (bytes_slice N P K)" yf_slice_pairs)
				(p2 #"yi_pairs (bytes_slice M P K)" yf_slice_pairs)
				(by taut z p1 p2)))
		(theorem F pub ya_word_same ((G wff) (M N S P K W class) (h #"G → ya_same_but M N S") (o #"G → ya_out S P K") (w #"G → ya_word M P K W")) #"G → ya_word N P K W"
			(proof
				(s #"(ya_same_but M N S ∧ ya_out S P K) ∧ pNat P → bytes_slice N P K = bytes_slice M P K" ya_slice_same)
				(t #"bytes_slice N P K = bytes_slice M P K ∧ bytes_slice M P K = mem_raw_le K W → bytes_slice N P K = mem_raw_le K W" (mEqTrd anl anr))
				(by taut h o w s t (ya_word M P K W) (ya_word N P K W))))
		(theorem F pub ya_word_put ((G wff) (M P K W class) (n #"pNat K") (p #"G → pNat P") (b #"G → yb_bits (pMul u8 K) W")) #"G → ya_word (ya_put M P K W) P K W"
			(proof
				(q #"pNat K → pNat W → seq_of (mem_raw_le K W) K seq_univ" yf_word)
				(s #"seq_of (mem_raw_le K W) K seq_univ → pNat P → bytes_slice (seq_write M P (mem_raw_le K W) K) P K = mem_raw_le K W" yf_same)
				(s1 #"seq_of (mem_raw_le K W) K seq_univ → pNat P → bytes_slice (ya_put M P K W) P K = mem_raw_le K W" s)
				(by taut n p b q s1 (yb_bits (pMul u8 K) W) (ya_word (ya_put M P K W) P K W))))
		# A memory has 1 octet at an address
		(theorem F ya_one_octet ((M A class) (b c set)) #"(yi_memory M ∧ pNat A) ∧ (pr A b ∈ M ∧ pr A c ∈ M) → b = c"
			(proof
				(e #"yi_memory M → yi_pairs M ∧ yi_env M" Lid)
				(f #"yi_env M → pr a b ∈ M ∧ pr a c ∈ M → b = c" yi_env_at)
				(c1 #"a = A → (pr a b ∈ M ↔ pr A b ∈ M)" (by congr))
				(c2 #"a = A → (pr a c ∈ M ↔ pr A c ∈ M)" (by congr))
				(k #"((yi_memory M ∧ pNat A) ∧ (pr A b ∈ M ∧ pr A c ∈ M)) ∧ (finiteNat a ∧ a = A) → b = c" (by taut e f c1 c2))
				(!! opsUseNat a anlr k)))
		(theorem F ya_octets_some ((M P K class) (i set) (bound b j set)) #"(yi_memory M ∧ ya_area M P K) ∧ word_below K i → ∃ b (word_below word_mod8 b ∧ pr i b ∈ bytes_slice M P K)"
			(proof
				(s #"ya_area M P K → (pNat P ∧ pNat K) ∧ paLT (pAdd P K) word_mod64" ya_area_size)
				(p #"ya_area M P K → word_below K i → ∃ c (word_below word_mod8 c ∧ pr (pAdd P i) c ∈ M)" (!! ya_area_parts c))
				(a1 #"pNat P → (pr i c ∈ bytes_slice M P K ↔ word_below K i ∧ pr (pAdd P i) c ∈ M)" (!! ya_slice_at j))
				(k0 #"(word_below word_mod8 c ∧ pr (pAdd P i) c ∈ M) ∧ (pNat P ∧ word_below K i) → word_below word_mod8 c ∧ pr i c ∈ bytes_slice M P K" (by taut a1))
				(k1 #"(word_below word_mod8 c ∧ pr (pAdd P i) c ∈ M) ∧ (pNat P ∧ word_below K i) → ∃ b (word_below word_mod8 b ∧ pr i b ∈ bytes_slice M P K)" (by exi k0 c))
				(k2 #"(∃ c (word_below word_mod8 c ∧ pr (pAdd P i) c ∈ M)) → pNat P ∧ word_below K i → ∃ b (word_below word_mod8 b ∧ pr i b ∈ bytes_slice M P K)" (!! eex c (exp k1)))
				(by taut s p k2)))
		(theorem F ya_octets_one ((M P K class) (i b c set) (bound j set)) #"yi_memory M ∧ pNat P → pr i b ∈ bytes_slice M P K ∧ pr i c ∈ bytes_slice M P K → b = c"
			(proof
				(a1 #"pNat P → (pr i b ∈ bytes_slice M P K ↔ word_below K i ∧ pr (pAdd P i) b ∈ M)" (!! ya_slice_at j))
				(a2 #"pNat P → (pr i c ∈ bytes_slice M P K ↔ word_below K i ∧ pr (pAdd P i) c ∈ M)" (!! ya_slice_at j))
				(o #"(yi_memory M ∧ pNat (pAdd P i)) ∧ (pr (pAdd P i) b ∈ M ∧ pr (pAdd P i) c ∈ M) → b = c" ya_one_octet)
				(n1 #"word_below K i → pNat i" (word_belowNat Lid))
				(n2 #"pNat P → pNat i → pNat (pAdd P i)" pAddNat)
				(by taut a1 a2 o n1 n2)))
		(theorem F pub ya_area_octets ((M P K class)) #"yi_memory M → ya_area M P K → bytes_seq (bytes_slice M P K) K"
			(proof
				(s #"ya_area M P K → (pNat P ∧ pNat K) ∧ paLT (pAdd P K) word_mod64" ya_area_size)
				(t0 #"t ∈_class relationClass i b (word_below K i ∧ ∃ j (pAdd P i = j ∧ bytes_at M j b)) → ∃ i ∃ b zOp i b t" (!! lit_relPairs i b))
				(t1 #"t ∈_class bytes_slice M P K → ∃ i ∃ b zOp i b t" t0)
				(t2 #"yi_memory M ∧ ya_area M P K → ∀ t (t ∈_class bytes_slice M P K → ∃ i ∃ b zOp i b t)" (La1i (!! ax_gen t t1)))
				(x #"bytes_at (bytes_slice M P K) i b ↔ pr i b ∈ bytes_slice M P K" xEdge)
				(y #"bytes_at (bytes_slice M P K) i c ↔ pr i c ∈ bytes_slice M P K" xEdge)
				(o #"(yi_memory M ∧ ya_area M P K) ∧ word_below K i → ∃ b (word_below word_mod8 b ∧ pr i b ∈ bytes_slice M P K)" (!! ya_octets_some b j))
				(o1 #"word_below word_mod8 b ∧ pr i b ∈ bytes_slice M P K → bytes_at (bytes_slice M P K) i b" (by taut x))
				(o2 #"(∃ b (word_below word_mod8 b ∧ pr i b ∈ bytes_slice M P K)) → ∃ b bytes_at (bytes_slice M P K) i b" (!! eximi b o1))
				(o3 #"yi_memory M ∧ ya_area M P K → word_below K i → ∃ b bytes_at (bytes_slice M P K) i b" (by taut o o2))
				(o4 #"yi_memory M ∧ ya_area M P K → ∀ i (word_below K i → ∃ b bytes_at (bytes_slice M P K) i b)" (!! iald i o3))
				(u #"yi_memory M ∧ pNat P → pr i b ∈ bytes_slice M P K ∧ pr i c ∈ bytes_slice M P K → b = c" (!! ya_octets_one j))
				(q #"b = c ↔ b =s c" mSetEq)
				(u1 #"yi_memory M ∧ ya_area M P K → bytes_at (bytes_slice M P K) i b → bytes_at (bytes_slice M P K) i c → b =s c" (by taut s x y u q))
				(u2 #"yi_memory M ∧ ya_area M P K → ∀ i ∀ b ∀ c (bytes_at (bytes_slice M P K) i b → bytes_at (bytes_slice M P K) i c → b =s c)" (!! iald i (!! iald b (!! iald c u1))))
				(a1 #"pNat P → (pr i b ∈ bytes_slice M P K ↔ word_below K i ∧ pr (pAdd P i) b ∈ M)" (!! ya_slice_at j))
				(ub #"yi_memory M ∧ pNat P → pr i c ∈ bytes_slice M P K ∧ pr i b ∈ bytes_slice M P K → c = b" (!! ya_octets_one j))
				(cl #"c = b → (paLT c word_mod8 ↔ paLT b word_mod8)" (by congr))
				(cn #"c = b → (pNat c ↔ pNat b)" (by congr))
				(d1 #"word_below word_mod8 c ↔ finiteNat c ∧ paLT c word_mod8" Lbiid)
				(d2 #"word_below word_mod8 b ↔ finiteNat b ∧ paLT b word_mod8" Lbiid)
				(nc #"finiteNat c → pNat c" indNatCv)
				(nb #"pNat b → finiteNat b" yi_fin)
				(h1 #"word_below word_mod8 c ∧ pr i c ∈ bytes_slice M P K → (yi_memory M ∧ pNat P) ∧ pr i b ∈ bytes_slice M P K → word_below word_mod8 b" (by taut ub cl cn d1 d2 nc nb))
				(h2 #"(∃ c (word_below word_mod8 c ∧ pr i c ∈ bytes_slice M P K)) → (yi_memory M ∧ pNat P) ∧ pr i b ∈ bytes_slice M P K → word_below word_mod8 b" (!! eex c h1))
				(oc #"(yi_memory M ∧ ya_area M P K) ∧ word_below K i → ∃ c (word_below word_mod8 c ∧ pr i c ∈ bytes_slice M P K)" (!! ya_octets_some c j))
				(h3 #"yi_memory M ∧ ya_area M P K → bytes_at (bytes_slice M P K) i b → word_below K i ∧ word_below word_mod8 b" (by taut s x a1 h2 oc))
				(h4 #"yi_memory M ∧ ya_area M P K → ∀ i ∀ b (bytes_at (bytes_slice M P K) i b → word_below K i ∧ word_below word_mod8 b)" (!! iald i (!! iald b h3)))
				(e #"pNat K ∧ ∀ t (t ∈_class bytes_slice M P K → ∃ i ∃ b zOp i b t) ∧ ∀ i (word_below K i → ∃ b bytes_at (bytes_slice M P K) i b) ∧ ∀ i ∀ b (bytes_at (bytes_slice M P K) i b → word_below K i ∧ word_below word_mod8 b) ∧ ∀ i ∀ b ∀ c (bytes_at (bytes_slice M P K) i b → bytes_at (bytes_slice M P K) i c → b =s c) → bytes_seq (bytes_slice M P K) K" Lid)
				(by taut s t2 o4 u2 h4 e)))

		# --1 store
		(theorem F ya_put_octet ((M P Z K class) (a set) (bound c j set)) #"(bytes_seq Z K ∧ pNat P) ∧ seq_win P K a → ∃ c (word_below word_mod8 c ∧ pr a c ∈ seq_write M P Z K)"
			(proof
				(t #"bytes_seq Z K → word_below K j → ∃ d bytes_at Z j d" (!! bytes_total j d))
				(b #"bytes_seq Z K → bytes_at Z j d → word_below K j ∧ word_below word_mod8 d" (!! bytes_bound j d))
				(w #"pNat P → word_below K j → pAdd P j = a → (bytes_at (seq_write M P Z K) a d ↔ bytes_at Z j d)" seq_writeIn)
				(x #"bytes_at (seq_write M P Z K) a d ↔ pr a d ∈ seq_write M P Z K" xEdge)
				(k0 #"((bytes_seq Z K ∧ pNat P) ∧ (word_below K j ∧ pAdd P j = a)) ∧ bytes_at Z j d → word_below word_mod8 d ∧ pr a d ∈ seq_write M P Z K" (by taut b w x))
				(k1 #"((bytes_seq Z K ∧ pNat P) ∧ (word_below K j ∧ pAdd P j = a)) ∧ bytes_at Z j d → ∃ c (word_below word_mod8 c ∧ pr a c ∈ seq_write M P Z K)" (by exi k0 d))
				(k2 #"(bytes_seq Z K ∧ pNat P) ∧ (word_below K j ∧ pAdd P j = a) → (∃ d bytes_at Z j d) → ∃ c (word_below word_mod8 c ∧ pr a c ∈ seq_write M P Z K)" (!! opsElim d (exp k1)))
				(k3 #"word_below K j ∧ pAdd P j = a → bytes_seq Z K ∧ pNat P → ∃ c (word_below word_mod8 c ∧ pr a c ∈ seq_write M P Z K)" (by taut k2 t))
				(k4 #"(∃ j (word_below K j ∧ pAdd P j = a)) → bytes_seq Z K ∧ pNat P → ∃ c (word_below word_mod8 c ∧ pr a c ∈ seq_write M P Z K)" (!! eex j k3))
				(k5 #"seq_win P K a → bytes_seq Z K ∧ pNat P → ∃ c (word_below word_mod8 c ∧ pr a c ∈ seq_write M P Z K)" k4)
				(by taut k5)))
		(theorem F ya_write_same ((M P Z K class)) #"bytes_seq Z K ∧ pNat P → ya_same_but M (seq_write M P Z K) (ym_window P K)"
			(proof
				(o #"¬ seq_win P K a → (bytes_at (seq_write M P Z K) a b ↔ bytes_at M a b)" seq_writeOut)
				(m #"a ∈ ym_window P K ↔ seq_win P K a" ya_in_window)
				(x #"bytes_at (seq_write M P Z K) a b ↔ pr a b ∈ seq_write M P Z K" xEdge)
				(y #"bytes_at M a b ↔ pr a b ∈ M" xEdge)
				(k1 #"bytes_seq Z K ∧ pNat P → ¬ a ∈ ym_window P K → (pr a b ∈ seq_write M P Z K ↔ pr a b ∈ M)" (by taut o m x y))
				(i0 #"word_below word_mod8 b ∧ pr a b ∈ seq_write M P Z K → word_below word_mod8 b ∧ pr a b ∈ seq_write M P Z K" Lid)
				(i1 #"word_below word_mod8 b ∧ pr a b ∈ seq_write M P Z K → ∃ c (word_below word_mod8 c ∧ pr a c ∈ seq_write M P Z K)" (by exi i0 b))
				(p #"(bytes_seq Z K ∧ pNat P) ∧ seq_win P K a → ∃ c (word_below word_mod8 c ∧ pr a c ∈ seq_write M P Z K)" (!! ya_put_octet c j))
				(k2 #"bytes_seq Z K ∧ pNat P → word_below word_mod8 b ∧ pr a b ∈ M → ∃ c (word_below word_mod8 c ∧ pr a c ∈ seq_write M P Z K)" (by taut o x y i1 p))
				(!! ya_same_of a b c k1 k2)))
		(theorem F ya_le_octets ((K W class)) #"pNat K ∧ pNat W → bytes_seq (mem_raw_le K W) K"
			(proof
				(a #"(pNat K ∧ finiteNat y) ∧ y = W → bytes_seq (mem_raw_le K W) K" xLeSeq)
				(k #"(pNat K ∧ pNat W) ∧ (finiteNat y ∧ y = W) → bytes_seq (mem_raw_le K W) K" (by taut a))
				(!! opsUseNat y anr k)))
		(theorem F pub ya_same_put ((G wff) (M P K W class) (n #"pNat K") (p #"G → pNat P") (b #"G → yb_bits (pMul u8 K) W")) #"G → ya_same_but M (ya_put M P K W) (ym_window P K)"
			(proof
				(a #"pNat K ∧ pNat W → bytes_seq (mem_raw_le K W) K" ya_le_octets)
				(s #"bytes_seq (mem_raw_le K W) K ∧ pNat P → ya_same_but M (seq_write M P (mem_raw_le K W) K) (ym_window P K)" ya_write_same)
				(s1 #"bytes_seq (mem_raw_le K W) K ∧ pNat P → ya_same_but M (ya_put M P K W) (ym_window P K)" s)
				(by taut n p b a s1 (yb_bits (pMul u8 K) W))))

		# --Several changes
		(theorem F pub ya_same_then ((G wff) (M N O S T class) (h #"G → ya_same_but M N S") (k #"G → ya_same_but N O T")) #"G → ya_same_but M O (union_class T S)"
			(proof
				(u #"a ∈ union_class T S ↔ a ∈ T ∨ a ∈ S" in_union)
				(a1 #"ya_same_but M N S → ¬ a ∈ S → (pr a b ∈ N ↔ pr a b ∈ M)" ya_same_at)
				(a2 #"ya_same_but N O T → ¬ a ∈ T → (pr a b ∈ O ↔ pr a b ∈ N)" ya_same_at)
				(k1 #"G → ¬ a ∈ union_class T S → (pr a b ∈ O ↔ pr a b ∈ M)" (by taut h k u a1 a2))
				(b1 #"ya_same_but M N S → word_below word_mod8 b ∧ pr a b ∈ M → ∃ d (word_below word_mod8 d ∧ pr a d ∈ N)" (!! ya_same_octet d))
				(b2 #"ya_same_but N O T → word_below word_mod8 d ∧ pr a d ∈ N → ∃ c (word_below word_mod8 c ∧ pr a c ∈ O)" (!! ya_same_octet c))
				(b3 #"ya_same_but N O T → (∃ d (word_below word_mod8 d ∧ pr a d ∈ N)) → ∃ c (word_below word_mod8 c ∧ pr a c ∈ O)" (!! opsElim d b2))
				(k2 #"G → word_below word_mod8 b ∧ pr a b ∈ M → ∃ c (word_below word_mod8 c ∧ pr a c ∈ O)" (by taut h k b1 b3))
				(!! ya_same_of a b c k1 k2)))
		(theorem F pub ya_same_wider ((G wff) (M N S T class) (i #"G → S ⊆ T") (h #"G → ya_same_but M N S")) #"G → ya_same_but M N T"
			(proof
				(s #"S ⊆ T → a ∈ S → a ∈ T" ya_sub_at)
				(a1 #"ya_same_but M N S → ¬ a ∈ S → (pr a b ∈ N ↔ pr a b ∈ M)" ya_same_at)
				(k1 #"G → ¬ a ∈ T → (pr a b ∈ N ↔ pr a b ∈ M)" (by taut i h s a1))
				(b1 #"ya_same_but M N S → word_below word_mod8 b ∧ pr a b ∈ M → ∃ c (word_below word_mod8 c ∧ pr a c ∈ N)" (!! ya_same_octet c))
				(k2 #"G → word_below word_mod8 b ∧ pr a b ∈ M → ∃ c (word_below word_mod8 c ∧ pr a c ∈ N)" (by taut h b1))
				(!! ya_same_of a b c k1 k2)))
		(theorem F ya_union_turn ((S T class)) #"union_class T S ⊆ union_class S T"
			(proof
				(u #"a ∈ union_class T S ↔ a ∈ T ∨ a ∈ S" in_union)
				(v #"a ∈ union_class S T ↔ a ∈ S ∨ a ∈ T" in_union)
				(k #"T. → a ∈ union_class T S → a ∈ union_class S T" (by taut u v))
				(ax_mp tru (!! ya_sub_of a k))))
		(theorem F pub ya_same_first ((G wff) (M N O S T class) (h #"G → ya_same_but M N S") (k #"G → ya_same_but N O T")) #"G → ya_same_but M O (union_class S T)"
			(proof (ya_same_wider (La1i ya_union_turn) (ya_same_then h k))))

		# --1 window for 2
		(theorem F ya_win_more_at ((K N class) (j set)) #"((pNat N ∧ pNat K) ∧ pNat j) ∧ (¬ paLT N K ∧ paLT j K) → paLT j N" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F ya_win_more ((P K N class) (a set) (bound j set)) #"(pNat N ∧ pNat K) ∧ ¬ paLT N K → seq_win P K a → seq_win P N a"
			(proof
				(l #"((pNat N ∧ pNat K) ∧ pNat j) ∧ (¬ paLT N K ∧ paLT j K) → paLT j N" ya_win_more_at)
				(n #"finiteNat j → pNat j" indNatCv)
				(b1 #"word_below K j ↔ finiteNat j ∧ paLT j K" Lbiid)
				(b2 #"word_below N j ↔ finiteNat j ∧ paLT j N" Lbiid)
				(k #"(pNat N ∧ pNat K) ∧ ¬ paLT N K → word_below K j ∧ pAdd P j = a → word_below N j ∧ pAdd P j = a" (by taut l n b1 b2))
				(e #"(pNat N ∧ pNat K) ∧ ¬ paLT N K → (∃ j (word_below K j ∧ pAdd P j = a)) → ∃ j (word_below N j ∧ pAdd P j = a)" (!! eximd j k))
				e))
		(theorem F ya_win_part ((P N R L A B E class) (a set) (bound k i j set))
			#"((ya_off R P A B ∧ pNat N) ∧ (pNat L ∧ (pAdd B L = E ∧ ¬ paLT N E))) ∧ seq_win R L a → seq_win P N a"
			(proof
				(l #"((pNat R ∧ pNat P) ∧ pNat A) ∧ ¬ paLT R (pAdd P A) → ¬ paLT R P" ya_off_least)
				(x #"(((pNat P ∧ pNat N) ∧ (pNat R ∧ pNat B)) ∧ (pNat L ∧ (pNat k ∧ pNat i))) ∧ (((¬ paLT (pAdd P B) R ∧ pAdd B L = E) ∧ (¬ paLT N E ∧ paLT i L)) ∧ (pAdd P k = R ∧ j = pAdd k i)) → paLT j N ∧ pAdd P j = pAdd R i" ya_index_in)
				(b1 #"word_below N j ↔ finiteNat j ∧ paLT j N" Lbiid)
				(b2 #"word_below L i ↔ finiteNat i ∧ paLT i L" Lbiid)
				(nk #"finiteNat k → pNat k" indNatCv)
				(ni #"finiteNat i → pNat i" indNatCv)
				(n #"pNat k → pNat i → pNat (pAdd k i)" pAddNat)
				(tr #"pAdd P j = pAdd R i ∧ pAdd R i = a → pAdd P j = a" (mEqTrd anl anr))
				(t0 #"((((ya_off R P A B ∧ pNat N) ∧ (pNat L ∧ (pAdd B L = E ∧ ¬ paLT N E))) ∧ (word_below L i ∧ pAdd R i = a)) ∧ (finiteNat k ∧ pAdd P k = R)) ∧ (finiteNat j ∧ j = pAdd k i) → word_below N j ∧ pAdd P j = a"
					(by taut x b1 b2 nk ni tr (ya_off R P A B)))
				(t #"((((ya_off R P A B ∧ pNat N) ∧ (pNat L ∧ (pAdd B L = E ∧ ¬ paLT N E))) ∧ (word_below L i ∧ pAdd R i = a)) ∧ (finiteNat k ∧ pAdd P k = R)) ∧ (finiteNat j ∧ j = pAdd k i) → ∃ m (word_below N m ∧ pAdd P m = a)" (by exi t0 j))
				(g #"(((ya_off R P A B ∧ pNat N) ∧ (pNat L ∧ (pAdd B L = E ∧ ¬ paLT N E))) ∧ (word_below L i ∧ pAdd R i = a)) ∧ (finiteNat k ∧ pAdd P k = R) → pNat (pAdd k i)" (by taut b2 nk ni n))
				(t1 #"(((ya_off R P A B ∧ pNat N) ∧ (pNat L ∧ (pAdd B L = E ∧ ¬ paLT N E))) ∧ (word_below L i ∧ pAdd R i = a)) ∧ (finiteNat k ∧ pAdd P k = R) → ∃ m (word_below N m ∧ pAdd P m = a)" (!! opsUseNat j g t))
				(t2 #"((ya_off R P A B ∧ pNat N) ∧ (pNat L ∧ (pAdd B L = E ∧ ¬ paLT N E))) ∧ (word_below L i ∧ pAdd R i = a) → (∃ k (finiteNat k ∧ pAdd P k = R)) → ∃ m (word_below N m ∧ pAdd P m = a)" (!! opsElim k (exp t1)))
				(w #"(pNat R ∧ pNat P) ∧ ¬ paLT R P → ∃ k (finiteNat k ∧ pAdd P k = R)" (!! ya_behind k))
				(t3 #"(ya_off R P A B ∧ pNat N) ∧ (pNat L ∧ (pAdd B L = E ∧ ¬ paLT N E)) → word_below L i ∧ pAdd R i = a → ∃ m (word_below N m ∧ pAdd P m = a)" (by taut t2 w l (ya_off R P A B)))
				(t4 #"(ya_off R P A B ∧ pNat N) ∧ (pNat L ∧ (pAdd B L = E ∧ ¬ paLT N E)) → (∃ i (word_below L i ∧ pAdd R i = a)) → ∃ m (word_below N m ∧ pAdd P m = a)" (!! opsElim i t3))
				(t5 #"(ya_off R P A B ∧ pNat N) ∧ (pNat L ∧ (pAdd B L = E ∧ ¬ paLT N E)) → seq_win R L a → seq_win P N a" t4)
				(by taut t5)))
		(theorem F pub ya_join_up ((G wff) (P K R L A B N E S class) (n #"pNat N ∧ (pNat K ∧ pNat L)") (e #"pAdd B L = E") (l #"¬ paLT N E") (m #"¬ paLT N K") (h #"G → ya_off R P A B"))
			#"G → union_class (ym_window R L) (union_class (ym_window P K) S) ⊆ union_class (ym_window P N) S"
			(proof
				(u1 #"a ∈ union_class (ym_window R L) (union_class (ym_window P K) S) ↔ a ∈ ym_window R L ∨ a ∈ union_class (ym_window P K) S" in_union)
				(u2 #"a ∈ union_class (ym_window P K) S ↔ a ∈ ym_window P K ∨ a ∈ S" in_union)
				(u3 #"a ∈ union_class (ym_window P N) S ↔ a ∈ ym_window P N ∨ a ∈ S" in_union)
				(w1 #"a ∈ ym_window R L ↔ seq_win R L a" ya_in_window)
				(w2 #"a ∈ ym_window P K ↔ seq_win P K a" ya_in_window)
				(w3 #"a ∈ ym_window P N ↔ seq_win P N a" ya_in_window)
				(p1 #"((ya_off R P A B ∧ pNat N) ∧ (pNat L ∧ (pAdd B L = E ∧ ¬ paLT N E))) ∧ seq_win R L a → seq_win P N a" (!! ya_win_part k i j))
				(p2 #"(pNat N ∧ pNat K) ∧ ¬ paLT N K → seq_win P K a → seq_win P N a" (!! ya_win_more j))
				(q #"G → a ∈ union_class (ym_window R L) (union_class (ym_window P K) S) → a ∈ union_class (ym_window P N) S" (by taut n e l m h u1 u2 u3 w1 w2 w3 p1 p2))
				(!! ya_sub_of a q)))
		(theorem F pub ya_join_down ((G wff) (P K R L A B N E S class) (n #"pNat N ∧ (pNat K ∧ pNat L)") (e #"pAdd B K = E") (l #"¬ paLT N E") (m #"¬ paLT N L") (h #"G → ya_off P R A B"))
			#"G → union_class (ym_window R L) (union_class (ym_window P K) S) ⊆ union_class (ym_window R N) S"
			(proof
				(u1 #"a ∈ union_class (ym_window R L) (union_class (ym_window P K) S) ↔ a ∈ ym_window R L ∨ a ∈ union_class (ym_window P K) S" in_union)
				(u2 #"a ∈ union_class (ym_window P K) S ↔ a ∈ ym_window P K ∨ a ∈ S" in_union)
				(u3 #"a ∈ union_class (ym_window R N) S ↔ a ∈ ym_window R N ∨ a ∈ S" in_union)
				(w1 #"a ∈ ym_window R L ↔ seq_win R L a" ya_in_window)
				(w2 #"a ∈ ym_window P K ↔ seq_win P K a" ya_in_window)
				(w3 #"a ∈ ym_window R N ↔ seq_win R N a" ya_in_window)
				(p1 #"((ya_off P R A B ∧ pNat N) ∧ (pNat K ∧ (pAdd B K = E ∧ ¬ paLT N E))) ∧ seq_win P K a → seq_win R N a" (!! ya_win_part k i j))
				(p2 #"(pNat N ∧ pNat L) ∧ ¬ paLT N L → seq_win R L a → seq_win R N a" (!! ya_win_more j))
				(q #"G → a ∈ union_class (ym_window R L) (union_class (ym_window P K) S) → a ∈ union_class (ym_window R N) S" (by taut n e l m h u1 u2 u3 w1 w2 w3 p1 p2))
				(!! ya_sub_of a q)))
		(theorem F pub ya_join_next ((G wff) (X R S T class) (h #"G → union_class R S ⊆ T")) #"G → union_class R (union_class X S) ⊆ union_class X T"
			(proof
				(s #"union_class R S ⊆ T → a ∈ union_class R S → a ∈ T" ya_sub_at)
				(u0 #"a ∈ union_class R S ↔ a ∈ R ∨ a ∈ S" in_union)
				(u1 #"a ∈ union_class R (union_class X S) ↔ a ∈ R ∨ a ∈ union_class X S" in_union)
				(u2 #"a ∈ union_class X S ↔ a ∈ X ∨ a ∈ S" in_union)
				(u3 #"a ∈ union_class X T ↔ a ∈ X ∨ a ∈ T" in_union)
				(q #"G → a ∈ union_class R (union_class X S) → a ∈ union_class X T" (by taut h s u0 u1 u2 u3))
				(!! ya_sub_of a q)))
		(theorem F pub ya_same_is ((G wff) (M N S class) (x set) (e #"G → x = N") (h #"G → ya_same_but M N S")) #"G → ya_same_but M x S"
			(proof (c #"x = N → (ya_same_but M x S ↔ ya_same_but M N S)" (by congr)) (by taut e h c)))
		(theorem F pub ya_word_is ((G wff) (M P K W class) (x set) (e #"G → x = M") (h #"G → ya_word M P K W")) #"G → ya_word x P K W"
			(proof (c #"x = M → (ya_word x P K W ↔ ya_word M P K W)" (by congr)) (by taut e h c)))))
