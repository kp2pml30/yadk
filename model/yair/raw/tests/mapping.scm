(define-library (model yair raw tests mapping)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model yair raw tests raw) word64-bits)
		(only (model yair raw tests events) put-sets)
		(prefix (only (model yair raw tests update) F) model/yair/raw/tests/update:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/tests/mapping"))
		(import-unit F model/yair/raw/tests/update:F)
		(def F pub raw_mmap_block () class #"raw_update_block u8 (yb_let u2 (linux_amd64_mmap u1) mz)")
		(def F pub raw_mmap_actions () class
			#"adjoin_class (adjoin_class (adjoin_class empty_class (pair mz (ym_space_load empty_class empty_class empty_class))) (pair u1 (ym_space_store (ym_window u1000 u1) empty_class empty_class))) (pair u2 (ym_action (ym_label kind_write (ym_octet u1000) ord_na mz) empty_class (single_class mz) empty_class))")
		# --Sets
		(theorem F ma_nat_page () #"pNat u1000" (proof (by lia)))
		(theorem F ma_set_page () #"is_set u1000" '(raw_nat_set ma_nat_page))
		(theorem F ma_window_at ((P K class) (i set)) #"i ∈ ym_window P K ↔ seq_win P K i"
			(proof (c #"i1 = i → (seq_win P K i1 ↔ seq_win P K i)" (by subst)) (!! in_abs i1 c)))
		(theorem F ma_window_one ((P class) (hp #"pNat P")) #"ym_window P u1 = single_class P"
			(proof
				(m #"i ∈ ym_window P u1 ↔ seq_win P u1 i" ma_window_at)
				(d #"seq_win P u1 i ↔ ∃ j (word_below u1 j ∧ pAdd P j = i)" Lbiid)
				(s #"i ∈ single_class P ↔ i = P" in_single)
				(z #"word_below u1 j → j = mz" raw_only_zero)
				(p1 #"j = mz → pAdd P j = pAdd P mz" (by congr))
				(p2 #"pAdd P mz = P" (Tadd02 hp))
				(p3 #"pAdd P j = pAdd P mz → pAdd P mz = P → pAdd P j = P" Teqtr)
				(p4 #"pAdd P j = i → pAdd P j = P → i = P" Teqtr3)
				(f #"word_below u1 j ∧ pAdd P j = i → i = P" (by taut z p1 p2 p3 p4))
				(f2 #"∃ j (word_below u1 j ∧ pAdd P j = i) → i = P" (!! eex j f))
				(b #"k = mz → word_below u1 k" raw_zero_below)
				(q1 #"k = mz → pAdd P k = pAdd P mz" (by congr))
				(q3 #"pAdd P k = pAdd P mz → pAdd P mz = P → pAdd P k = P" Teqtr)
				(q4 #"pAdd P k = P → i = P → pAdd P k = i" (exp (mEqTrd anl (opsSym anr))))
				(g #"k = mz ∧ i = P → word_below u1 k ∧ pAdd P k = i" (by taut b q1 p2 q3 q4))
				(g2 #"k = mz ∧ i = P → ∃ j (word_below u1 j ∧ pAdd P j = i)" (by exi g k))
				(g3 #"k = mz → i = P → ∃ j (word_below u1 j ∧ pAdd P j = i)" (by taut g2))
				(g4 #"i = P → ∃ j (word_below u1 j ∧ pAdd P j = i)" (ax_mp raw_set0 (!! eex k g3)))
				(r #"T. → (i ∈ ym_window P u1 ↔ i ∈ single_class P)" (by taut m d s f2 g4))
				(ax_mp tru (!! eq_of_mem i r))))
		(theorem F pub raw_window_one () #"ym_window u1000 u1 = single_class u1000" '(ma_window_one ma_nat_page))
		(theorem F ma_window_set () #"is_set (ym_window u1000 u1)"
			(proof
				(e #"ym_window u1000 u1 = single_class u1000" raw_window_one)
				(m #"i ∈ single_class u1000 ↔ i = u1000" in_single)
				(a #"i ∈ adjoin_class empty_class u1000 ↔ i ∈ empty_class ∨ i = u1000" (raw_in_adjoin set_is_set))
				(k #"i ∈ single_class u1000 → i ∈ adjoin_class empty_class u1000" (by taut m a))
				(s #"is_set (adjoin_class empty_class u1000)" (ax_mp empty_is_set ym_adjoin_set))
				(t #"is_set (single_class u1000)" (ax_mp (!! ax_gen i k) (ax_mp s sub_is_set)))
				(c #"ym_window u1000 u1 = single_class u1000 → (is_set (ym_window u1000 u1) ↔ is_set (single_class u1000))" (by congr))
				(by taut e t c)))
		(theorem F ma_union_none ((A class)) #"union_class empty_class A = A"
			(proof
				(m #"i ∈ union_class empty_class A ↔ i ∈ empty_class ∨ i ∈ A" in_union)
				(n #"¬ i ∈ empty_class" in_empty)
				(k #"T. → (i ∈ union_class empty_class A ↔ i ∈ A)" (by taut m n))
				(ax_mp tru (!! eq_of_mem i k))))
		(theorem F ma_inter_none ((A class)) #"inter_class empty_class A = empty_class"
			(proof
				(m #"i ∈ inter_class empty_class A ↔ i ∈ empty_class ∧ i ∈ A" in_inter)
				(n #"¬ i ∈ empty_class" in_empty)
				(k #"T. → (i ∈ inter_class empty_class A ↔ i ∈ empty_class)" (by taut m n))
				(ax_mp tru (!! eq_of_mem i k))))
		# --Sequences of actions
		(theorem F ma_one_seq ((V class) (hv #"is_set V")) #"seq_of (bytes_one V) (ms mz) seq_univ"
			(proof
				(o #"v ∈_class seq_univ → seq_of (bytes_one v) (ms mz) seq_univ" seq_oneSeq)
				(i #"v ∈_class seq_univ" seq_univAt)
				(c #"v = V → (seq_of (bytes_one v) (ms mz) seq_univ ↔ seq_of (bytes_one V) (ms mz) seq_univ)" (by congr))
				(k #"v = V → seq_of (bytes_one V) (ms mz) seq_univ" (by taut o i c))
				(ax_mp hv (!! eex v k))))
		(theorem F ma_none_seq () #"seq_of empty_class mz seq_univ"
			(proof
				(e2 #"x ∈ mz ↔ x ∈_class mz" set_mem)
				(e3 #"¬ x ∈ empty_class" in_empty)
				(e4 #"¬ x ∈_class mz" mNoBits)
				(e5 #"T. → (x ∈ mz ↔ x ∈ empty_class)" (by taut e2 e3 e4))
				(e6 #"mz = empty_class" (ax_mp tru (!! eq_of_mem x e5)))
				(e7 #"seq_of mz mz seq_univ" seq_emptySeq)
				(e8 #"mz = empty_class → (seq_of mz mz seq_univ ↔ seq_of empty_class mz seq_univ)" (by congr))
				(by taut e6 e7 e8)))
		# The 3 actions from the start
		(theorem F ma_three ((R V W class) (hr #"is_set R") (hv #"is_set V") (hw #"is_set W"))
			#"bytes_cat empty_class mz (bytes_cat (ym_two R V) u2 (bytes_one W)) = adjoin_class (adjoin_class (adjoin_class empty_class (pair mz R)) (pair u1 V)) (pair u2 W)"
			(proof
				(s0 #"seq_of empty_class mz seq_univ" ma_none_seq)
				(s1 #"seq_of (ym_two R V) u2 seq_univ" (ym_two_seq hr hv))
				(s2 #"seq_of (bytes_one W) (ms mz) seq_univ" (ma_one_seq hw))
				(a #"bytes_cat (bytes_cat empty_class mz (ym_two R V)) (pAdd mz u2) (bytes_one W) = bytes_cat empty_class mz (bytes_cat (ym_two R V) u2 (bytes_one W))" (ax_mp s2 (ax_mp s1 (ax_mp s0 ym_cat_assoc))))
				(b #"bytes_cat empty_class mz (ym_two R V) = adjoin_class (adjoin_class empty_class (pair mz R)) (pair u1 V)" (at_cat_two pZeroNat (by lia) raw_set1 hr hv raw_pairs_none))
				(n #"pAdd mz u2 = u2" (by lia))
				(c #"T. → bytes_cat (bytes_cat empty_class mz (ym_two R V)) (pAdd mz u2) (bytes_one W) = bytes_cat (adjoin_class (adjoin_class empty_class (pair mz R)) (pair u1 V)) u2 (bytes_one W)" (by congr))
				(d #"bytes_cat (adjoin_class (adjoin_class empty_class (pair mz R)) (pair u1 V)) u2 (bytes_one W) = adjoin_class (adjoin_class (adjoin_class empty_class (pair mz R)) (pair u1 V)) (pair u2 W)" (raw_cat_one tu2 hw (raw_pairs_adjoin raw_set1 hv (raw_pairs_adjoin raw_set0 hr raw_pairs_none))))
				(t1 #"bytes_cat (bytes_cat empty_class mz (ym_two R V)) (pAdd mz u2) (bytes_one W) = bytes_cat empty_class mz (bytes_cat (ym_two R V) u2 (bytes_one W)) → bytes_cat (bytes_cat empty_class mz (ym_two R V)) (pAdd mz u2) (bytes_one W) = bytes_cat (adjoin_class (adjoin_class empty_class (pair mz R)) (pair u1 V)) u2 (bytes_one W) → bytes_cat empty_class mz (bytes_cat (ym_two R V) u2 (bytes_one W)) = bytes_cat (adjoin_class (adjoin_class empty_class (pair mz R)) (pair u1 V)) u2 (bytes_one W)" Teqtr3)
				(t2 #"bytes_cat empty_class mz (bytes_cat (ym_two R V) u2 (bytes_one W)) = bytes_cat (adjoin_class (adjoin_class empty_class (pair mz R)) (pair u1 V)) u2 (bytes_one W) → bytes_cat (adjoin_class (adjoin_class empty_class (pair mz R)) (pair u1 V)) u2 (bytes_one W) = adjoin_class (adjoin_class (adjoin_class empty_class (pair mz R)) (pair u1 V)) (pair u2 W) → bytes_cat empty_class mz (bytes_cat (ym_two R V) u2 (bytes_one W)) = adjoin_class (adjoin_class (adjoin_class empty_class (pair mz R)) (pair u1 V)) (pair u2 W)" Teqtr)
				(by taut a c d t1 t2)))
		# The access of the kind T of 1 octet x
		(theorem F ma_fill_at ((T P A C class) (x i v set) (bound b set) (hp #"pNat P"))
			#"(word_below u1 i ∧ ∃ b (bytes_at (seq_rep x u1) i b ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) empty_class A C)) ↔ i = mz ∧ v = ym_action (ym_label T (ym_octet P) ord_na x) empty_class A C"
			(proof
				(o #"word_below u1 i → i = mz" raw_only_zero)
				(z #"i = mz → word_below u1 i" raw_zero_below)
				(r #"bytes_at (seq_rep x u1) i b ↔ word_below u1 i ∧ b = x" seq_repAt)
				(p1 #"i = mz → pAdd P i = pAdd P mz" (by congr))
				(p2 #"pAdd P mz = P" (Tadd02 hp))
				(p3 #"pAdd P i = pAdd P mz → pAdd P mz = P → pAdd P i = P" Teqtr)
				(c #"pAdd P i = P ∧ b = x → ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) empty_class A C = ym_action (ym_label T (ym_octet P) ord_na x) empty_class A C" (by congr))
				(t #"v = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) empty_class A C → ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) empty_class A C = ym_action (ym_label T (ym_octet P) ord_na x) empty_class A C → v = ym_action (ym_label T (ym_octet P) ord_na x) empty_class A C" Teqtr)
				(f #"i = mz → (bytes_at (seq_rep x u1) i b ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) empty_class A C → v = ym_action (ym_label T (ym_octet P) ord_na x) empty_class A C)" (by taut r p1 p2 p3 c t))
				(f2 #"i = mz → (∃ b (bytes_at (seq_rep x u1) i b ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) empty_class A C) → v = ym_action (ym_label T (ym_octet P) ord_na x) empty_class A C)" (!! opsElim b f))
				(rx #"bytes_at (seq_rep x u1) i x ↔ word_below u1 i ∧ x = x" seq_repAt)
				(e #"x = x" mEqId)
				(cx #"pAdd P i = P → ym_action (ym_label T (ym_octet (pAdd P i)) ord_na x) empty_class A C = ym_action (ym_label T (ym_octet P) ord_na x) empty_class A C" (by congr))
				(tx #"v = ym_action (ym_label T (ym_octet P) ord_na x) empty_class A C → ym_action (ym_label T (ym_octet (pAdd P i)) ord_na x) empty_class A C = ym_action (ym_label T (ym_octet P) ord_na x) empty_class A C → v = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na x) empty_class A C" (exp (mEqTrd anl (opsSym anr))))
				(g #"i = mz ∧ v = ym_action (ym_label T (ym_octet P) ord_na x) empty_class A C → bytes_at (seq_rep x u1) i x ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na x) empty_class A C" (by taut z rx e p1 p2 p3 cx tx))
				(g2 #"i = mz ∧ v = ym_action (ym_label T (ym_octet P) ord_na x) empty_class A C → ∃ b (bytes_at (seq_rep x u1) i b ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) empty_class A C)" (by exi g x))
				(by taut o z f2 g2)))
		(theorem F ma_fill_is ((T P A C class) (x set) (bound i1 v1 b set) (hp #"pNat P"))
			#"bytes_one (ym_action (ym_label T (ym_octet P) ord_na x) empty_class A C) = relationClass i1 v1 (word_below u1 i1 ∧ ∃ b (bytes_at (seq_rep x u1) i1 b ∧ v1 = ym_action (ym_label T (ym_octet (pAdd P i1)) ord_na b) empty_class A C))"
			(proof
				(o #"bytes_at (bytes_one (ym_action (ym_label T (ym_octet P) ord_na x) empty_class A C)) i v ↔ i = mz ∧ v = ym_action (ym_label T (ym_octet P) ord_na x) empty_class A C" bytes_oneAt)
				(s #"bytes_at (bytes_one (ym_action (ym_label T (ym_octet P) ord_na x) empty_class A C)) i v ↔ pair i v ∈ bytes_one (ym_action (ym_label T (ym_octet P) ord_na x) empty_class A C)" raw_at_pair)
				(c #"i1 = i ∧ v1 = v → ((word_below u1 i1 ∧ ∃ b (bytes_at (seq_rep x u1) i1 b ∧ v1 = ym_action (ym_label T (ym_octet (pAdd P i1)) ord_na b) empty_class A C)) ↔ (word_below u1 i ∧ ∃ b (bytes_at (seq_rep x u1) i b ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) empty_class A C)))" (by subst))
				(l #"pair i v ∈ relationClass i1 v1 (word_below u1 i1 ∧ ∃ b (bytes_at (seq_rep x u1) i1 b ∧ v1 = ym_action (ym_label T (ym_octet (pAdd P i1)) ord_na b) empty_class A C)) ↔ (word_below u1 i ∧ ∃ b (bytes_at (seq_rep x u1) i b ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) empty_class A C))" (!! ym_rel_class i1 v1 c))
				(f #"(word_below u1 i ∧ ∃ b (bytes_at (seq_rep x u1) i b ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) empty_class A C)) ↔ i = mz ∧ v = ym_action (ym_label T (ym_octet P) ord_na x) empty_class A C" (!! ma_fill_at b hp))
				(k #"pair i v ∈ bytes_one (ym_action (ym_label T (ym_octet P) ord_na x) empty_class A C) ↔ pair i v ∈ relationClass i1 v1 (word_below u1 i1 ∧ ∃ b (bytes_at (seq_rep x u1) i1 b ∧ v1 = ym_action (ym_label T (ym_octet (pAdd P i1)) ord_na b) empty_class A C))" (by taut o s l f))
				(q #"raw_pairs (bytes_one (ym_action (ym_label T (ym_octet P) ord_na x) empty_class A C))" (!! raw_rel_all i1 v1))
				(!! raw_same_pairs i v q (!! raw_rel_all i1 v1) k)))
		(theorem F ma_rep_octets ((x set)) #"word_below word_mod8 x → seq_of (seq_rep x u1) u1 seq_octets"
			(proof
				(c #"y = x → (word_below word_mod8 y ↔ word_below word_mod8 x)" (by subst))
				(m #"x ∈ seq_octets ↔ word_below word_mod8 x" (!! in_abs y c))
				(e #"x ∈ seq_octets ↔ x ∈_class seq_octets" set_mem)
				(s #"pNat u1 → x ∈_class seq_octets → seq_of (seq_rep x u1) u1 seq_octets" seq_repSeq)
				(n #"pNat u1" (by lia))
				(by taut m e s n)))
		(theorem F ma_fill ((P A C class) (x set) (hp #"pNat P")) #"word_below word_mod8 x → ym_fill P u1 (seq_rep x u1) A C (bytes_one (ym_action (ym_label kind_write (ym_octet P) ord_na x) empty_class A C))"
			(proof
				(a #"word_below word_mod8 x → seq_of (seq_rep x u1) u1 seq_octets" ma_rep_octets)
				(q #"bytes_seq (seq_rep x u1) u1 ↔ seq_of (seq_rep x u1) u1 seq_octets" seq_bytes)
				(e #"bytes_one (ym_action (ym_label kind_write (ym_octet P) ord_na x) empty_class A C) = relationClass i1 v1 (word_below u1 i1 ∧ ∃ b (bytes_at (seq_rep x u1) i1 b ∧ v1 = ym_action (ym_label kind_write (ym_octet (pAdd P i1)) ord_na b) empty_class A C))" (!! ma_fill_is i1 v1 b hp))
				(d #"bytes_seq (seq_rep x u1) u1 ∧ bytes_one (ym_action (ym_label kind_write (ym_octet P) ord_na x) empty_class A C) = relationClass i1 v1 (word_below u1 i1 ∧ ∃ b (bytes_at (seq_rep x u1) i1 b ∧ v1 = ym_action (ym_label kind_write (ym_octet (pAdd P i1)) ord_na b) empty_class A C)) → ym_fill P u1 (seq_rep x u1) A C (bytes_one (ym_action (ym_label kind_write (ym_octet P) ord_na x) empty_class A C))" Lid)
				(by taut a q e d)))
		(theorem F ma_octet_zero0 ((x set)) #"x = mz → word_below word_mod8 x"
			(proof
				(n #"x = mz → (pNat x ↔ pNat mz)" (by congr))
				(l #"x = mz → (paLT x word_mod8 ↔ paLT mz word_mod8)" (by congr))
				(n1 #"pNat mz" (by lia))
				(l1 #"paLT mz word_mod8" (by lia))
				(f #"pNat x → finiteNat x" lit_fin)
				(b #"finiteNat x ∧ paLT x word_mod8 → word_below word_mod8 x" Lid)
				(by taut n l n1 l1 f b)))
		(theorem F ma_fill_zero ((P A C class) (hp #"pNat P")) #"ym_fill P u1 (seq_rep mz u1) A C (bytes_one (ym_action (ym_label kind_write (ym_octet P) ord_na mz) empty_class A C))"
			(proof
				(w #"x = mz → word_below word_mod8 x" ma_octet_zero0)
				(f #"word_below word_mod8 x → ym_fill P u1 (seq_rep x u1) A C (bytes_one (ym_action (ym_label kind_write (ym_octet P) ord_na x) empty_class A C))" (ma_fill hp))
				(c #"x = mz → (ym_fill P u1 (seq_rep x u1) A C (bytes_one (ym_action (ym_label kind_write (ym_octet P) ord_na x) empty_class A C)) ↔ ym_fill P u1 (seq_rep mz u1) A C (bytes_one (ym_action (ym_label kind_write (ym_octet P) ord_na mz) empty_class A C)))" (by congr))
				(k #"x = mz → ym_fill P u1 (seq_rep mz u1) A C (bytes_one (ym_action (ym_label kind_write (ym_octet P) ord_na mz) empty_class A C))" (by taut w f c))
				(ax_mp raw_set0 (!! eex x k))))
		(theorem F ma_page0 ((n set)) #"n = u1 → ym_page u1000"
			(proof
				(f #"pNat n → finiteNat n" lit_fin)
				(n1 #"n = u1 → (pNat n ↔ pNat u1)" (by congr))
				(n2 #"pNat u1" (by lia))
				(m1 #"n = u1 → pMul u1000 n = pMul u1000 u1" (by congr))
				(m2 #"pMul u1000 u1 = u1000" (by lia))
				(m3 #"pMul u1000 n = pMul u1000 u1 → pMul u1000 u1 = u1000 → pMul u1000 n = u1000" Teqtr)
				(m4 #"pMul u1000 n = u1000 → u1000 = pMul u1000 n" Teqcom)
				(g #"n = u1 → finiteNat n ∧ u1000 = pMul u1000 n" (by taut f n1 n2 m1 m2 m3 m4))
				(by exi g n)))
		(theorem F ma_page () #"ym_page u1000" '(ax_mp raw_set1 (!! eex n ma_page0)))
		# --mmap
		(def F local ma_loaded ((Y class)) class #"ym_space_load Y empty_class empty_class")
		(def F local ma_stored () class #"ym_space_store (ym_window u1000 u1) empty_class empty_class")
		(def F local ma_zero () class #"ym_action (ym_label kind_write (ym_octet u1000) ord_na mz) empty_class (single_class mz) empty_class")
		(def F local ma_mapped ((J class)) class #"ym_state (raw_update_names u1000) raw_update_deps empty_class mz raw_mmap_actions (Tb1 u1) J")
		(theorem F ma_names ((Y class)) #"yb_set (raw_word_names u8) u2 (pr (yb_bv u40) Y) = raw_update_names Y" 'at_names_new)
		(theorem F ma_actions () #"bytes_cat empty_class mz (bytes_cat (ym_two (ma_loaded empty_class) ma_stored) u2 (bytes_one ma_zero)) = raw_mmap_actions"
			(proof
				(a #"bytes_cat empty_class mz (bytes_cat (ym_two (ma_loaded empty_class) ma_stored) u2 (bytes_one ma_zero)) = adjoin_class (adjoin_class (adjoin_class empty_class (pair mz (ma_loaded empty_class))) (pair u1 ma_stored)) (pair u2 ma_zero)" (ma_three ym_action_set ym_action_set ym_action_set))
				a))
		(theorem F ma_mapped_is ((J class))
			#"ym_state (yb_set (raw_word_names u8) u2 (pr (yb_bv u40) u1000)) (ym_deps_set empty_class u2 (ym_new mz u1)) empty_class mz (bytes_cat empty_class mz (bytes_cat (ym_two (ma_loaded empty_class) ma_stored) u2 (bytes_one ma_zero))) (pAdd mz (pAdd u2 u1)) J = ma_mapped J"
			(proof
				(e1 #"yb_set (raw_word_names u8) u2 (pr (yb_bv u40) u1000) = raw_update_names u1000" ma_names)
				(e2 #"ym_deps_set empty_class u2 (ym_new mz u1) = raw_update_deps" at_deps_new)
				(e3 #"bytes_cat empty_class mz (bytes_cat (ym_two (ma_loaded empty_class) ma_stored) u2 (bytes_one ma_zero)) = raw_mmap_actions" ma_actions)
				(e4 #"pAdd mz (pAdd u2 u1) = Tb1 u1" (by lia))
				(r #"T. → ym_state (yb_set (raw_word_names u8) u2 (pr (yb_bv u40) u1000)) (ym_deps_set empty_class u2 (ym_new mz u1)) empty_class mz (bytes_cat empty_class mz (bytes_cat (ym_two (ma_loaded empty_class) ma_stored) u2 (bytes_one ma_zero))) (pAdd mz (pAdd u2 u1)) J = ym_state (raw_update_names u1000) raw_update_deps empty_class mz raw_mmap_actions (Tb1 u1) J" (by congr))
				(ax_mp tru r)))
		(theorem F ma_mapped_of ((J class) (n k r y z w set))
			#"((n = u1 ∧ k = u1) ∧ r = u1000) ∧ ((y = empty_class ∧ z = ym_window u1000 u1) ∧ w = bytes_one ma_zero) → ym_state (yb_set (raw_word_names u8) u2 (pr (yb_bv u40) r)) (ym_deps_set empty_class u2 (ym_new mz u1)) empty_class mz (bytes_cat empty_class mz (bytes_cat (ym_two (ym_space_load y (ym_deps empty_class n) empty_class) (ym_space_store z (ym_deps empty_class n) empty_class)) u2 w)) (pAdd mz (pAdd u2 k)) J = ma_mapped J"
			(proof
				(dn #"ym_deps empty_class n = empty_class" raw_no_deps)
				(c #"((n = u1 ∧ k = u1) ∧ r = u1000) ∧ ((y = empty_class ∧ z = ym_window u1000 u1) ∧ w = bytes_one ma_zero) → ym_state (yb_set (raw_word_names u8) u2 (pr (yb_bv u40) r)) (ym_deps_set empty_class u2 (ym_new mz u1)) empty_class mz (bytes_cat empty_class mz (bytes_cat (ym_two (ym_space_load y (ym_deps empty_class n) empty_class) (ym_space_store z (ym_deps empty_class n) empty_class)) u2 w)) (pAdd mz (pAdd u2 k)) J = ym_state (yb_set (raw_word_names u8) u2 (pr (yb_bv u40) u1000)) (ym_deps_set empty_class u2 (ym_new mz u1)) empty_class mz (bytes_cat empty_class mz (bytes_cat (ym_two (ym_space_load empty_class empty_class empty_class) (ym_space_store (ym_window u1000 u1) empty_class empty_class)) u2 (bytes_one ma_zero))) (pAdd mz (pAdd u2 u1)) J" (by congr))
				(i #"ym_state (yb_set (raw_word_names u8) u2 (pr (yb_bv u40) u1000)) (ym_deps_set empty_class u2 (ym_new mz u1)) empty_class mz (bytes_cat empty_class mz (bytes_cat (ym_two (ym_space_load empty_class empty_class empty_class) (ym_space_store (ym_window u1000 u1) empty_class empty_class)) u2 (bytes_one ma_zero))) (pAdd mz (pAdd u2 u1)) J = ma_mapped J" ma_mapped_is)
				(mEqTrd c (La1i i))))
		(theorem F ma_free ((k r y z set)) #"(k = u1 ∧ r = u1000) ∧ (y = empty_class ∧ z = ym_window u1000 u1) → ((ym_page r ∧ ¬ paLT u800000000000 (pAdd r k)) ∧ inter_class y (ym_window r k) = empty_class ∧ z = union_class y (ym_window r k))"
			(proof
				(p #"r = u1000 → (ym_page r ↔ ym_page u1000)" (by congr))
				(p1 #"ym_page u1000" ma_page)
				(l #"k = u1 ∧ r = u1000 → (paLT u800000000000 (pAdd r k) ↔ paLT u800000000000 (pAdd u1000 u1))" (by congr))
				(l1 #"¬ paLT u800000000000 (pAdd u1000 u1)" (by lia))
				(i #"(k = u1 ∧ r = u1000) ∧ y = empty_class → inter_class y (ym_window r k) = inter_class empty_class (ym_window u1000 u1)" (by congr))
				(i1 #"inter_class empty_class (ym_window u1000 u1) = empty_class" ma_inter_none)
				(i2 #"(k = u1 ∧ r = u1000) ∧ y = empty_class → inter_class y (ym_window r k) = empty_class" (mEqTrd i (La1i i1)))
				(j #"(k = u1 ∧ r = u1000) ∧ y = empty_class → union_class y (ym_window r k) = union_class empty_class (ym_window u1000 u1)" (by congr))
				(j1 #"union_class empty_class (ym_window u1000 u1) = ym_window u1000 u1" ma_union_none)
				(j2 #"(k = u1 ∧ r = u1000) ∧ y = empty_class → union_class y (ym_window r k) = ym_window u1000 u1" (mEqTrd j (La1i j1)))
				(j3 #"z = ym_window u1000 u1 → union_class y (ym_window r k) = ym_window u1000 u1 → z = union_class y (ym_window r k)" (exp (mEqTrd anl (opsSym anr))))
				(by taut p p1 l l1 i2 j2 j3)))
		(theorem F ma_filled ((k r w set)) #"(k = u1 ∧ r = u1000) ∧ w = bytes_one ma_zero → ym_fill r k (seq_rep mz k) (ym_new mz u1) empty_class w"
			(proof
				(e #"ym_new mz u1 = single_class mz" (at_new_one pZeroNat))
				(c #"(k = u1 ∧ r = u1000) ∧ w = bytes_one ma_zero → (ym_fill r k (seq_rep mz k) (ym_new mz u1) empty_class w ↔ ym_fill u1000 u1 (seq_rep mz u1) (single_class mz) empty_class (bytes_one ma_zero))" (by congr))
				(f #"ym_fill u1000 u1 (seq_rep mz u1) (single_class mz) empty_class (bytes_one (ym_action (ym_label kind_write (ym_octet u1000) ord_na mz) empty_class (single_class mz) empty_class))" (ma_fill_zero ma_nat_page))
				(f1 #"ym_fill u1000 u1 (seq_rep mz u1) (single_class mz) empty_class (bytes_one ma_zero)" f)
				(by taut c f1)))
		(theorem F ma_call ((n k set)) #"n = u1 ∧ k = u1 → linux_amd64_mmap u1 = linux_amd64_mmap n ∧ yb_at (raw_word_names u8) n (yb_bv u40) k"
			(proof
				(q #"n = u1 → linux_amd64_mmap n = linux_amd64_mmap u1" (by congr))
				(fl #"linux_amd64_mmap n = linux_amd64_mmap u1 → linux_amd64_mmap u1 = linux_amd64_mmap n" Teqcom)
				(v #"n = u1 ∧ k = u1 → (yb_at (raw_word_names u8) n (yb_bv u40) k ↔ yb_at (raw_word_names u8) u1 (yb_bv u40) u1)" (by congr))
				(v1 #"yb_at (raw_word_names u8) u1 (yb_bv u40) u1" rg_word_value)
				(by taut q fl v v1)))
		(theorem F ma_maps0 ((J class) (n k r y z w u set))
			#"n = u1 → k = u1 → r = u1000 → y = empty_class → z = ym_window u1000 u1 → w = bytes_one ma_zero → u = ma_mapped J → ym_mmap_step (raw_word_names u8) empty_class empty_class mz empty_class mz u2 (linux_amd64_mmap u1) J u"
			(proof
				(a #"n = u1 ∧ k = u1 → linux_amd64_mmap u1 = linux_amd64_mmap n ∧ yb_at (raw_word_names u8) n (yb_bv u40) k" ma_call)
				(b #"(k = u1 ∧ r = u1000) ∧ (y = empty_class ∧ z = ym_window u1000 u1) → ((ym_page r ∧ ¬ paLT u800000000000 (pAdd r k)) ∧ inter_class y (ym_window r k) = empty_class ∧ z = union_class y (ym_window r k))" ma_free)
				(f #"(k = u1 ∧ r = u1000) ∧ w = bytes_one ma_zero → ym_fill r k (seq_rep mz k) (ym_new mz u1) empty_class w" ma_filled)
				(s #"((n = u1 ∧ k = u1) ∧ r = u1000) ∧ ((y = empty_class ∧ z = ym_window u1000 u1) ∧ w = bytes_one ma_zero) → ym_state (yb_set (raw_word_names u8) u2 (pr (yb_bv u40) r)) (ym_deps_set empty_class u2 (ym_new mz u1)) empty_class mz (bytes_cat empty_class mz (bytes_cat (ym_two (ym_space_load y (ym_deps empty_class n) empty_class) (ym_space_store z (ym_deps empty_class n) empty_class)) u2 w)) (pAdd mz (pAdd u2 k)) J = ma_mapped J" ma_mapped_of)
				(t #"u = ma_mapped J → ym_state (yb_set (raw_word_names u8) u2 (pr (yb_bv u40) r)) (ym_deps_set empty_class u2 (ym_new mz u1)) empty_class mz (bytes_cat empty_class mz (bytes_cat (ym_two (ym_space_load y (ym_deps empty_class n) empty_class) (ym_space_store z (ym_deps empty_class n) empty_class)) u2 w)) (pAdd mz (pAdd u2 k)) J = ma_mapped J → u = ym_state (yb_set (raw_word_names u8) u2 (pr (yb_bv u40) r)) (ym_deps_set empty_class u2 (ym_new mz u1)) empty_class mz (bytes_cat empty_class mz (bytes_cat (ym_two (ym_space_load y (ym_deps empty_class n) empty_class) (ym_space_store z (ym_deps empty_class n) empty_class)) u2 w)) (pAdd mz (pAdd u2 k)) J" (exp (mEqTrd anl (opsSym anr))))
				(k0 #"(((n = u1 ∧ k = u1) ∧ r = u1000) ∧ ((y = empty_class ∧ z = ym_window u1000 u1) ∧ w = bytes_one ma_zero)) ∧ u = ma_mapped J → ((ym_page r ∧ ¬ paLT u800000000000 (pAdd r k)) ∧ inter_class y (ym_window r k) = empty_class ∧ z = union_class y (ym_window r k)) ∧ ym_fill r k (seq_rep mz k) (ym_new mz u1) empty_class w ∧ u = ym_state (yb_set (raw_word_names u8) u2 (pr (yb_bv u40) r)) (ym_deps_set empty_class u2 (ym_new mz u1)) empty_class mz (bytes_cat empty_class mz (bytes_cat (ym_two (ym_space_load y (ym_deps empty_class n) empty_class) (ym_space_store z (ym_deps empty_class n) empty_class)) u2 w)) (pAdd mz (pAdd u2 k)) J" (by taut b f s t))
				(k1 #"(((n = u1 ∧ k = u1) ∧ r = u1000) ∧ ((y = empty_class ∧ z = ym_window u1000 u1) ∧ w = bytes_one ma_zero)) ∧ u = ma_mapped J → ∃ y1 ∃ z1 ∃ w1 (((ym_page r ∧ ¬ paLT u800000000000 (pAdd r k)) ∧ inter_class y1 (ym_window r k) = empty_class ∧ z1 = union_class y1 (ym_window r k)) ∧ ym_fill r k (seq_rep mz k) (ym_new mz u1) empty_class w1 ∧ u = ym_state (yb_set (raw_word_names u8) u2 (pr (yb_bv u40) r)) (ym_deps_set empty_class u2 (ym_new mz u1)) empty_class mz (bytes_cat empty_class mz (bytes_cat (ym_two (ym_space_load y1 (ym_deps empty_class n) empty_class) (ym_space_store z1 (ym_deps empty_class n) empty_class)) u2 w1)) (pAdd mz (pAdd u2 k)) J)" (by exi k0 y z w))
				(k2 #"(((n = u1 ∧ k = u1) ∧ r = u1000) ∧ ((y = empty_class ∧ z = ym_window u1000 u1) ∧ w = bytes_one ma_zero)) ∧ u = ma_mapped J → (linux_amd64_mmap u1 = linux_amd64_mmap n ∧ yb_at (raw_word_names u8) n (yb_bv u40) k) ∧ ((linux_amd64_error r ∧ u = ym_state (yb_set (raw_word_names u8) u2 (pr (yb_bv u40) r)) (ym_deps_set empty_class u2 empty_class) empty_class mz empty_class mz J) ∨ ∃ y1 ∃ z1 ∃ w1 (((ym_page r ∧ ¬ paLT u800000000000 (pAdd r k)) ∧ inter_class y1 (ym_window r k) = empty_class ∧ z1 = union_class y1 (ym_window r k)) ∧ ym_fill r k (seq_rep mz k) (ym_new mz u1) empty_class w1 ∧ u = ym_state (yb_set (raw_word_names u8) u2 (pr (yb_bv u40) r)) (ym_deps_set empty_class u2 (ym_new mz u1)) empty_class mz (bytes_cat empty_class mz (bytes_cat (ym_two (ym_space_load y1 (ym_deps empty_class n) empty_class) (ym_space_store z1 (ym_deps empty_class n) empty_class)) u2 w1)) (pAdd mz (pAdd u2 k)) J))" (by taut a k1))
				(e #"(((n = u1 ∧ k = u1) ∧ r = u1000) ∧ ((y = empty_class ∧ z = ym_window u1000 u1) ∧ w = bytes_one ma_zero)) ∧ u = ma_mapped J → ym_mmap_step (raw_word_names u8) empty_class empty_class mz empty_class mz u2 (linux_amd64_mmap u1) J u" (by exi k2 n k r))
				(by taut e)))
		(theorem F ma_maps ((J class) (u set)) #"u = ma_mapped J → ym_mmap_step (raw_word_names u8) empty_class empty_class mz empty_class mz u2 (linux_amd64_mmap u1) J u"
			(put-sets '((n . raw_set1) (k . raw_set1) (r . ma_set_page) (y . empty_is_set) (z . ma_window_set) (w . (raw_one_set ym_action_set))) 'ma_maps0))
		(theorem F ma_fails0 ((n k r u set))
			#"n = u1 → k = u1 → u = ym_state (raw_update_names r) empty_class empty_class mz empty_class mz mz → linux_amd64_error r → ym_mmap_step (raw_word_names u8) empty_class empty_class mz empty_class mz u2 (linux_amd64_mmap u1) mz u"
			(proof
				(a #"n = u1 ∧ k = u1 → linux_amd64_mmap u1 = linux_amd64_mmap n ∧ yb_at (raw_word_names u8) n (yb_bv u40) k" ma_call)
				(e1 #"yb_set (raw_word_names u8) u2 (pr (yb_bv u40) r) = raw_update_names r" ma_names)
				(e2 #"ym_deps_set empty_class u2 empty_class = empty_class" (raw_deps_none raw_pairs_none raw_absent_none))
				(s #"T. → ym_state (yb_set (raw_word_names u8) u2 (pr (yb_bv u40) r)) (ym_deps_set empty_class u2 empty_class) empty_class mz empty_class mz mz = ym_state (raw_update_names r) empty_class empty_class mz empty_class mz mz" (by congr))
				(t #"u = ym_state (raw_update_names r) empty_class empty_class mz empty_class mz mz → ym_state (yb_set (raw_word_names u8) u2 (pr (yb_bv u40) r)) (ym_deps_set empty_class u2 empty_class) empty_class mz empty_class mz mz = ym_state (raw_update_names r) empty_class empty_class mz empty_class mz mz → u = ym_state (yb_set (raw_word_names u8) u2 (pr (yb_bv u40) r)) (ym_deps_set empty_class u2 empty_class) empty_class mz empty_class mz mz" (exp (mEqTrd anl (opsSym anr))))
				(k2 #"((n = u1 ∧ k = u1) ∧ u = ym_state (raw_update_names r) empty_class empty_class mz empty_class mz mz) ∧ linux_amd64_error r → (linux_amd64_mmap u1 = linux_amd64_mmap n ∧ yb_at (raw_word_names u8) n (yb_bv u40) k) ∧ ((linux_amd64_error r ∧ u = ym_state (yb_set (raw_word_names u8) u2 (pr (yb_bv u40) r)) (ym_deps_set empty_class u2 empty_class) empty_class mz empty_class mz mz) ∨ ∃ y1 ∃ z1 ∃ w1 (((ym_page r ∧ ¬ paLT u800000000000 (pAdd r k)) ∧ inter_class y1 (ym_window r k) = empty_class ∧ z1 = union_class y1 (ym_window r k)) ∧ ym_fill r k (seq_rep mz k) (ym_new mz u1) empty_class w1 ∧ u = ym_state (yb_set (raw_word_names u8) u2 (pr (yb_bv u40) r)) (ym_deps_set empty_class u2 (ym_new mz u1)) empty_class mz (bytes_cat empty_class mz (bytes_cat (ym_two (ym_space_load y1 (ym_deps empty_class n) empty_class) (ym_space_store z1 (ym_deps empty_class n) empty_class)) u2 w1)) (pAdd mz (pAdd u2 k)) mz))" (by taut a s t))
				(e #"((n = u1 ∧ k = u1) ∧ u = ym_state (raw_update_names r) empty_class empty_class mz empty_class mz mz) ∧ linux_amd64_error r → ym_mmap_step (raw_word_names u8) empty_class empty_class mz empty_class mz u2 (linux_amd64_mmap u1) mz u" (by exi k2 n k r))
				(by taut e)))
		(theorem F ma_fails ((r u set))
			#"u = ym_state (raw_update_names r) empty_class empty_class mz empty_class mz mz → linux_amd64_error r → ym_mmap_step (raw_word_names u8) empty_class empty_class mz empty_class mz u2 (linux_amd64_mmap u1) mz u"
			(put-sets '((n . raw_set1) (k . raw_set1)) 'ma_fails0))
		(theorem F ma_at_call ((P L M B class)) #"pr B (pr mz raw_mmap_block) ∈ P → raw_here P L M B (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_let u2 (linux_amd64_mmap u1) mz)"
			(proof
				(a #"pr B (pr mz (yb_let mz (yb_const u40 u8) (yb_let u1 (yb_const u40 u1) (yb_let u2 (linux_amd64_mmap u1) mz)))) ∈ P → raw_here P L M B (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_let u2 (linux_amd64_mmap u1) mz)" (rg_at_names raw_pr_set raw_set8 raw_bits_address))
				a))
		(theorem F ma_case_mmap ((P L M G D C E S N X F J class) (u set) (hx #"is_set X") (hf #"is_set F") (hj #"is_set J")) #"ym_mmap_step G D C E S N X F J u → raw_case P L M G D C E S N (yb_let X F J) u"
			(proof
				(a #"ym_lets P L M G D C E S N X F J u → raw_case P L M G D C E S N (yb_let X F J) u" (raw_case_lets hx hf hj))
				(by taut a (ym_lets P L M G D C E S N X F J u))))
		(theorem F ma_does_map ((P L M B J class) (hj #"is_set J"))
			#"raw_here P L M B (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_let u2 (linux_amd64_mmap u1) J) → raw_here P L M B (raw_update_names u1000) raw_update_deps empty_class mz raw_mmap_actions (Tb1 u1) J"
			(proof
				(m #"u = ma_mapped J → ym_mmap_step (raw_word_names u8) empty_class empty_class mz empty_class mz u2 (linux_amd64_mmap u1) J u" ma_maps)
				(c #"ym_mmap_step (raw_word_names u8) empty_class empty_class mz empty_class mz u2 (linux_amd64_mmap u1) J u → raw_case P L M (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_let u2 (linux_amd64_mmap u1) J) u" (ma_case_mmap raw_set2 raw_pr_set hj))
				(h0 #"u = ma_mapped J → T. → raw_case P L M (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_let u2 (linux_amd64_mmap u1) J) u" (by taut m c))
				(h #"u = ym_state (raw_update_names u1000) raw_update_deps empty_class mz raw_mmap_actions (Tb1 u1) J → T. → raw_case P L M (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_let u2 (linux_amd64_mmap u1) J) u" h0)
				(b #"raw_here P L M B (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_let u2 (linux_amd64_mmap u1) J) → T. → raw_here P L M B (raw_update_names u1000) raw_update_deps empty_class mz raw_mmap_actions (Tb1 u1) J" (!! raw_here_next u rg_word_names_set empty_is_set empty_is_set raw_set0 empty_is_set raw_set0 raw_pr_set h))
				(by taut b)))
		(theorem F pub raw_mmap_maps ((P L M B class) (bound s set))
			#"pr B (pr mz raw_mmap_block) ∈ P → ∃ s (s = ym_state (raw_update_names u1000) raw_update_deps empty_class mz raw_mmap_actions (Tb1 u1) mz ∧ ym_at P L M B s)"
			(proof
				(a #"pr B (pr mz raw_mmap_block) ∈ P → raw_here P L M B (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_let u2 (linux_amd64_mmap u1) mz)" ma_at_call)
				(b #"raw_here P L M B (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_let u2 (linux_amd64_mmap u1) mz) → raw_here P L M B (raw_update_names u1000) raw_update_deps empty_class mz raw_mmap_actions (Tb1 u1) mz" (ma_does_map raw_set0))
				(z #"raw_here P L M B (raw_update_names u1000) raw_update_deps empty_class mz raw_mmap_actions (Tb1 u1) mz → ∃ s (s = ym_state (raw_update_names u1000) raw_update_deps empty_class mz raw_mmap_actions (Tb1 u1) mz ∧ ym_at P L M B s)" Lid)
				(by taut a b z)))
		(theorem F pub raw_mmap_fails ((P L M B class) (r set) (bound s set))
			#"linux_amd64_error r → pr B (pr mz raw_mmap_block) ∈ P → ∃ s (s = ym_state (raw_update_names r) empty_class empty_class mz empty_class mz mz ∧ ym_at P L M B s)"
			(proof
				(a #"pr B (pr mz raw_mmap_block) ∈ P → raw_here P L M B (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_let u2 (linux_amd64_mmap u1) mz)" ma_at_call)
				(m #"u = ym_state (raw_update_names r) empty_class empty_class mz empty_class mz mz → linux_amd64_error r → ym_mmap_step (raw_word_names u8) empty_class empty_class mz empty_class mz u2 (linux_amd64_mmap u1) mz u" ma_fails)
				(c #"ym_mmap_step (raw_word_names u8) empty_class empty_class mz empty_class mz u2 (linux_amd64_mmap u1) mz u → raw_case P L M (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_let u2 (linux_amd64_mmap u1) mz) u" (ma_case_mmap raw_set2 raw_pr_set raw_set0))
				(h #"u = ym_state (raw_update_names r) empty_class empty_class mz empty_class mz mz → linux_amd64_error r → raw_case P L M (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_let u2 (linux_amd64_mmap u1) mz) u" (by taut m c))
				(b #"raw_here P L M B (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_let u2 (linux_amd64_mmap u1) mz) → linux_amd64_error r → raw_here P L M B (raw_update_names r) empty_class empty_class mz empty_class mz mz" (!! raw_here_next u rg_word_names_set empty_is_set empty_is_set raw_set0 empty_is_set raw_set0 raw_pr_set h))
				(z #"raw_here P L M B (raw_update_names r) empty_class empty_class mz empty_class mz mz → ∃ s (s = ym_state (raw_update_names r) empty_class empty_class mz empty_class mz mz ∧ ym_at P L M B s)" Lid)
				(by taut a b z)))
		# --munmap
		(def F pub raw_munmap_block ((A class)) class #"yb_let mz (yb_const u40 A) (yb_let u1 (yb_const u40 u1000) (yb_let u2 (ym_munmap mz u1) mz))")
		(def F pub raw_munmap_names ((A class)) class #"adjoin_class (adjoin_class empty_class (pair mz (pr (yb_bv u40) A))) (pair u1 (pr (yb_bv u40) u1000))")
		(theorem F ma_bits_page () #"yb_bits u40 u1000" (word64-bits 4096))
		(theorem F ma_bits_odd () #"yb_bits u40 (Tb1 u800)" (word64-bits 4097))
		(theorem F ma_set_odd () #"is_set (Tb1 u800)" (proof (n #"pNat (Tb1 u800)" (by lia)) (raw_nat_set n)))
		(theorem F ma_names_set ((A class)) #"is_set (raw_munmap_names A)" '(ax_mp (ax_mp empty_is_set ym_adjoin_set) ym_adjoin_set))
		(theorem F ma_pairs1 ((V class)) #"raw_pairs (adjoin_class empty_class (pair mz (pr (yb_bv u40) V)))" '(raw_pairs_adjoin raw_set0 raw_pr_set raw_pairs_none))
		(theorem F ma_pairs ((A class)) #"raw_pairs (raw_munmap_names A)" '(raw_pairs_adjoin raw_set1 raw_pr_set ma_pairs1))
		(theorem F ma_at_munmap ((P L M B A class) (ha #"is_set A") (hb #"yb_bits u40 A"))
			#"pr B (pr mz (raw_munmap_block A)) ∈ P → raw_here P L M B (raw_munmap_names A) empty_class empty_class mz empty_class mz (yb_let u2 (ym_munmap mz u1) mz)"
			(proof
				(a #"pr B (pr mz (raw_munmap_block A)) ∈ P → raw_here P L M B empty_class empty_class empty_class mz empty_class mz (raw_munmap_block A)" (raw_here_start raw_pr_set))
				(a2 #"raw_here P L M B empty_class empty_class empty_class mz empty_class mz (raw_munmap_block A) → raw_here P L M B empty_class empty_class empty_class mz empty_class mz (yb_let mz (yb_const u40 A) (yb_let u1 (yb_const u40 u1000) (yb_let u2 (ym_munmap mz u1) mz)))" Lid)
				(p1 #"ym_pure P L (yb_const u40 A) empty_class empty_class (pr (yb_bv u40) A) empty_class" (ax_mp hb (raw_const raw_set40 ha)))
				(e1 #"yb_set empty_class mz (pr (yb_bv u40) A) = adjoin_class empty_class (pair mz (pr (yb_bv u40) A))" (raw_set_new raw_set0 raw_pr_set raw_pairs_none raw_absent_none))
				(d1 #"ym_deps_set empty_class mz empty_class = empty_class" (raw_deps_none raw_pairs_none raw_absent_none))
				(b #"raw_here P L M B empty_class empty_class empty_class mz empty_class mz (yb_let mz (yb_const u40 A) (yb_let u1 (yb_const u40 u1000) (yb_let u2 (ym_munmap mz u1) mz))) → raw_here P L M B (adjoin_class empty_class (pair mz (pr (yb_bv u40) A))) empty_class empty_class mz empty_class mz (yb_let u1 (yb_const u40 u1000) (yb_let u2 (ym_munmap mz u1) mz))"
					(raw_here_pure empty_is_set empty_is_set empty_is_set raw_set0 empty_is_set raw_set0 raw_set0 raw_pr_set raw_pr_set raw_pr_set empty_is_set e1 d1 p1))
				(p2 #"ym_pure P L (yb_const u40 u1000) (adjoin_class empty_class (pair mz (pr (yb_bv u40) A))) empty_class (pr (yb_bv u40) u1000) empty_class" (ax_mp ma_bits_page (raw_const raw_set40 ma_set_page)))
				(e2 #"yb_set (adjoin_class empty_class (pair mz (pr (yb_bv u40) A))) u1 (pr (yb_bv u40) u1000) = raw_munmap_names A" (raw_set_new raw_set1 raw_pr_set ma_pairs1 (raw_absent_adjoin raw_absent_none raw_ne01)))
				(d2 #"ym_deps_set empty_class u1 empty_class = empty_class" (raw_deps_none raw_pairs_none raw_absent_none))
				(c #"raw_here P L M B (adjoin_class empty_class (pair mz (pr (yb_bv u40) A))) empty_class empty_class mz empty_class mz (yb_let u1 (yb_const u40 u1000) (yb_let u2 (ym_munmap mz u1) mz)) → raw_here P L M B (raw_munmap_names A) empty_class empty_class mz empty_class mz (yb_let u2 (ym_munmap mz u1) mz)"
					(raw_here_pure (ax_mp empty_is_set ym_adjoin_set) empty_is_set empty_is_set raw_set0 empty_is_set raw_set0 raw_set1 raw_pr_set raw_pr_set raw_pr_set empty_is_set e2 d2 p2))
				(by taut a a2 b c)))
		(theorem F ma_address ((A class)) #"yb_at (raw_munmap_names A) mz (yb_bv u40) A" (proof (a #"pr mz (pr (yb_bv u40) A) ∈ raw_munmap_names A" (raw_still (raw_last ym_pair_set))) a))
		(theorem F ma_length ((A class)) #"yb_at (raw_munmap_names A) u1 (yb_bv u40) u1000" (proof (a #"pr u1 (pr (yb_bv u40) u1000) ∈ raw_munmap_names A" (raw_last ym_pair_set)) a))
		(def F local ma_wrong ((Y class)) class #"ym_state (adjoin_class (raw_munmap_names u1000) (pair u2 (pr (yb_bv u40) mz))) raw_update_deps empty_class u1 (adjoin_class empty_class (pair mz (ym_space_load Y empty_class empty_class))) u1 mz")
		(theorem F ma_wrong_of ((a n r y set))
			#"(a = mz ∧ n = u1) ∧ r = mz → ym_state (yb_set (raw_munmap_names u1000) u2 (pr (yb_bv u40) r)) (ym_deps_set empty_class u2 (ym_new mz u1)) empty_class u1 (bytes_cat empty_class mz (bytes_one (ym_space_load y (union_class (ym_deps empty_class a) (ym_deps empty_class n)) empty_class))) (pAdd mz u1) mz = ma_wrong y"
			(proof
				(da #"ym_deps empty_class a = empty_class" raw_no_deps)
				(dn #"ym_deps empty_class n = empty_class" raw_no_deps)
				(uu #"union_class empty_class empty_class = empty_class" ma_union_none)
				(du0 #"T. → union_class (ym_deps empty_class a) (ym_deps empty_class n) = union_class empty_class empty_class" (by congr))
				(du #"union_class (ym_deps empty_class a) (ym_deps empty_class n) = empty_class" (ax_mp tru (mEqTrd du0 (La1i uu))))
				(e1 #"yb_set (raw_munmap_names u1000) u2 (pr (yb_bv u40) mz) = adjoin_class (raw_munmap_names u1000) (pair u2 (pr (yb_bv u40) mz))" (raw_set_new raw_set2 raw_pr_set ma_pairs (raw_absent_adjoin (raw_absent_adjoin raw_absent_none raw_ne02) raw_ne12)))
				(e2 #"ym_deps_set empty_class u2 (ym_new mz u1) = raw_update_deps" at_deps_new)
				(e3 #"bytes_cat empty_class mz (bytes_one (ym_space_load y empty_class empty_class)) = adjoin_class empty_class (pair mz (ym_space_load y empty_class empty_class))" (raw_cat_one pZeroNat ym_action_set raw_pairs_none))
				(e4 #"pAdd mz u1 = u1" (by lia))
				(c #"(a = mz ∧ n = u1) ∧ r = mz → ym_state (yb_set (raw_munmap_names u1000) u2 (pr (yb_bv u40) r)) (ym_deps_set empty_class u2 (ym_new mz u1)) empty_class u1 (bytes_cat empty_class mz (bytes_one (ym_space_load y (union_class (ym_deps empty_class a) (ym_deps empty_class n)) empty_class))) (pAdd mz u1) mz = ym_state (yb_set (raw_munmap_names u1000) u2 (pr (yb_bv u40) mz)) raw_update_deps empty_class u1 (bytes_cat empty_class mz (bytes_one (ym_space_load y empty_class empty_class))) u1 mz" (by congr))
				(d #"T. → ym_state (yb_set (raw_munmap_names u1000) u2 (pr (yb_bv u40) mz)) raw_update_deps empty_class u1 (bytes_cat empty_class mz (bytes_one (ym_space_load y empty_class empty_class))) u1 mz = ym_state (adjoin_class (raw_munmap_names u1000) (pair u2 (pr (yb_bv u40) mz))) raw_update_deps empty_class u1 (adjoin_class empty_class (pair mz (ym_space_load y empty_class empty_class))) u1 mz" (by congr))
				(d1 #"ym_state (yb_set (raw_munmap_names u1000) u2 (pr (yb_bv u40) mz)) raw_update_deps empty_class u1 (bytes_cat empty_class mz (bytes_one (ym_space_load y empty_class empty_class))) u1 mz = ma_wrong y" (ax_mp tru d))
				(mEqTrd c (La1i d1))))
		(theorem F ma_munmaps0 ((a n p k r y u set))
			#"a = mz → n = u1 → p = u1000 → k = u1000 → r = mz → u = ma_wrong y → ¬ ym_window u1000 u1000 ⊆ y → ym_munmap_step (raw_munmap_names u1000) empty_class empty_class mz empty_class mz u2 (ym_munmap mz u1) mz u"
			(proof
				(q #"a = mz ∧ n = u1 → ym_munmap a n = ym_munmap mz u1" (by congr))
				(fl #"ym_munmap a n = ym_munmap mz u1 → ym_munmap mz u1 = ym_munmap a n" Teqcom)
				(v #"a = mz ∧ p = u1000 → (yb_at (raw_munmap_names u1000) a (yb_bv u40) p ↔ yb_at (raw_munmap_names u1000) mz (yb_bv u40) u1000)" (by congr))
				(v1 #"yb_at (raw_munmap_names u1000) mz (yb_bv u40) u1000" ma_address)
				(w #"n = u1 ∧ k = u1000 → (yb_at (raw_munmap_names u1000) n (yb_bv u40) k ↔ yb_at (raw_munmap_names u1000) u1 (yb_bv u40) u1000)" (by congr))
				(w1 #"yb_at (raw_munmap_names u1000) u1 (yb_bv u40) u1000" ma_length)
				(g #"p = u1000 → (ym_page p ↔ ym_page u1000)" (by congr))
				(h #"k = u1000 → (ym_page k ↔ ym_page u1000)" (by congr))
				(g1 #"ym_page u1000" ma_page)
				(x #"p = u1000 ∧ k = u1000 → (ym_window p k ⊆ y ↔ ym_window u1000 u1000 ⊆ y)" (by congr))
				(s #"(a = mz ∧ n = u1) ∧ r = mz → ym_state (yb_set (raw_munmap_names u1000) u2 (pr (yb_bv u40) r)) (ym_deps_set empty_class u2 (ym_new mz u1)) empty_class u1 (bytes_cat empty_class mz (bytes_one (ym_space_load y (union_class (ym_deps empty_class a) (ym_deps empty_class n)) empty_class))) (pAdd mz u1) mz = ma_wrong y" ma_wrong_of)
				(t #"u = ma_wrong y → ym_state (yb_set (raw_munmap_names u1000) u2 (pr (yb_bv u40) r)) (ym_deps_set empty_class u2 (ym_new mz u1)) empty_class u1 (bytes_cat empty_class mz (bytes_one (ym_space_load y (union_class (ym_deps empty_class a) (ym_deps empty_class n)) empty_class))) (pAdd mz u1) mz = ma_wrong y → u = ym_state (yb_set (raw_munmap_names u1000) u2 (pr (yb_bv u40) r)) (ym_deps_set empty_class u2 (ym_new mz u1)) empty_class u1 (bytes_cat empty_class mz (bytes_one (ym_space_load y (union_class (ym_deps empty_class a) (ym_deps empty_class n)) empty_class))) (pAdd mz u1) mz" (exp (mEqTrd anl (opsSym anr))))
				(k0 #"((((a = mz ∧ n = u1) ∧ (p = u1000 ∧ k = u1000)) ∧ r = mz) ∧ u = ma_wrong y) ∧ ¬ ym_window u1000 u1000 ⊆ y → r = mz ∧ ((ym_window p k ⊆ y ∧ ∃ z (z = minus_class y (ym_window p k) ∧ u = ym_state (yb_set (raw_munmap_names u1000) u2 (pr (yb_bv u40) r)) (ym_deps_set empty_class u2 (ym_new mz u1)) empty_class mz (bytes_cat empty_class mz (ym_two (ym_space_load y (union_class (ym_deps empty_class a) (ym_deps empty_class n)) empty_class) (ym_space_store z (union_class (ym_deps empty_class a) (ym_deps empty_class n)) empty_class))) (pAdd mz u2) mz)) ∨ (¬ ym_window p k ⊆ y ∧ u = ym_state (yb_set (raw_munmap_names u1000) u2 (pr (yb_bv u40) r)) (ym_deps_set empty_class u2 (ym_new mz u1)) empty_class u1 (bytes_cat empty_class mz (bytes_one (ym_space_load y (union_class (ym_deps empty_class a) (ym_deps empty_class n)) empty_class))) (pAdd mz u1) mz))" (by taut x s t))
				(k1 #"((((a = mz ∧ n = u1) ∧ (p = u1000 ∧ k = u1000)) ∧ r = mz) ∧ u = ma_wrong y) ∧ ¬ ym_window u1000 u1000 ⊆ y → ∃ y1 (r = mz ∧ ((ym_window p k ⊆ y1 ∧ ∃ z (z = minus_class y1 (ym_window p k) ∧ u = ym_state (yb_set (raw_munmap_names u1000) u2 (pr (yb_bv u40) r)) (ym_deps_set empty_class u2 (ym_new mz u1)) empty_class mz (bytes_cat empty_class mz (ym_two (ym_space_load y1 (union_class (ym_deps empty_class a) (ym_deps empty_class n)) empty_class) (ym_space_store z (union_class (ym_deps empty_class a) (ym_deps empty_class n)) empty_class))) (pAdd mz u2) mz)) ∨ (¬ ym_window p k ⊆ y1 ∧ u = ym_state (yb_set (raw_munmap_names u1000) u2 (pr (yb_bv u40) r)) (ym_deps_set empty_class u2 (ym_new mz u1)) empty_class u1 (bytes_cat empty_class mz (bytes_one (ym_space_load y1 (union_class (ym_deps empty_class a) (ym_deps empty_class n)) empty_class))) (pAdd mz u1) mz)))" (by exi k0 y))
				(k2 #"((((a = mz ∧ n = u1) ∧ (p = u1000 ∧ k = u1000)) ∧ r = mz) ∧ u = ma_wrong y) ∧ ¬ ym_window u1000 u1000 ⊆ y → ((ym_munmap mz u1 = ym_munmap a n ∧ yb_at (raw_munmap_names u1000) a (yb_bv u40) p ∧ yb_at (raw_munmap_names u1000) n (yb_bv u40) k) ∧ (ym_page p ∧ ym_page k)) ∧ ((linux_amd64_error r ∧ u = ym_state (yb_set (raw_munmap_names u1000) u2 (pr (yb_bv u40) r)) (ym_deps_set empty_class u2 empty_class) empty_class mz empty_class mz mz) ∨ ∃ y1 (r = mz ∧ ((ym_window p k ⊆ y1 ∧ ∃ z (z = minus_class y1 (ym_window p k) ∧ u = ym_state (yb_set (raw_munmap_names u1000) u2 (pr (yb_bv u40) r)) (ym_deps_set empty_class u2 (ym_new mz u1)) empty_class mz (bytes_cat empty_class mz (ym_two (ym_space_load y1 (union_class (ym_deps empty_class a) (ym_deps empty_class n)) empty_class) (ym_space_store z (union_class (ym_deps empty_class a) (ym_deps empty_class n)) empty_class))) (pAdd mz u2) mz)) ∨ (¬ ym_window p k ⊆ y1 ∧ u = ym_state (yb_set (raw_munmap_names u1000) u2 (pr (yb_bv u40) r)) (ym_deps_set empty_class u2 (ym_new mz u1)) empty_class u1 (bytes_cat empty_class mz (bytes_one (ym_space_load y1 (union_class (ym_deps empty_class a) (ym_deps empty_class n)) empty_class))) (pAdd mz u1) mz))))" (by taut q fl v v1 w w1 g h g1 k1))
				(e #"((((a = mz ∧ n = u1) ∧ (p = u1000 ∧ k = u1000)) ∧ r = mz) ∧ u = ma_wrong y) ∧ ¬ ym_window u1000 u1000 ⊆ y → ym_munmap_step (raw_munmap_names u1000) empty_class empty_class mz empty_class mz u2 (ym_munmap mz u1) mz u" (by exi k2 a n p k r))
				(by taut e)))
		(theorem F ma_munmaps ((y u set))
			#"u = ma_wrong y → ¬ ym_window u1000 u1000 ⊆ y → ym_munmap_step (raw_munmap_names u1000) empty_class empty_class mz empty_class mz u2 (ym_munmap mz u1) mz u"
			(put-sets '((a . raw_set0) (n . raw_set1) (p . ma_set_page) (k . ma_set_page) (r . raw_set0)) 'ma_munmaps0))
		(theorem F ma_is_wrong0 ((s g d c t n k set) (G D C S N K class)) #"g = G → d = D → c = C → t = S → n = N → k = K → s = ym_state G D C u1 S N K → ym_wrong s"
			(proof
				(q #"((g = G ∧ d = D) ∧ c = C) ∧ ((t = S ∧ n = N) ∧ k = K) → ym_state g d c u1 t n k = ym_state G D C u1 S N K" (by congr))
				(tr #"s = ym_state G D C u1 S N K → ym_state g d c u1 t n k = ym_state G D C u1 S N K → s = ym_state g d c u1 t n k" (exp (mEqTrd anl (opsSym anr))))
				(a #"(((g = G ∧ d = D) ∧ c = C) ∧ ((t = S ∧ n = N) ∧ k = K)) ∧ s = ym_state G D C u1 S N K → s = ym_state g d c u1 t n k" (by taut q tr))
				(b #"(((g = G ∧ d = D) ∧ c = C) ∧ ((t = S ∧ n = N) ∧ k = K)) ∧ s = ym_state G D C u1 S N K → ym_wrong s" (by exi a g d c t n k))
				(by taut b)))
		(theorem F ma_is_wrong ((s set) (G D C S N K class) (hg #"is_set G") (hd #"is_set D") (hc #"is_set C") (ht #"is_set S") (hn #"is_set N") (hk #"is_set K")) #"s = ym_state G D C u1 S N K → ym_wrong s"
			(put-sets '((g . hg) (d . hd) (c . hc) (t . ht) (n . hn) (k . hk)) 'ma_is_wrong0))
		(theorem F pub raw_munmap_wrong ((P L M B class) (y set) (bound s set))
			#"¬ ym_window u1000 u1000 ⊆ y → pr B (pr mz (raw_munmap_block u1000)) ∈ P → ∃ s ((s = ym_state (adjoin_class (raw_munmap_names u1000) (pair u2 (pr (yb_bv u40) mz))) raw_update_deps empty_class u1 (adjoin_class empty_class (pair mz (ym_space_load y empty_class empty_class))) u1 mz ∧ ym_at P L M B s) ∧ ym_wrong s)"
			(proof
				(a #"pr B (pr mz (raw_munmap_block u1000)) ∈ P → raw_here P L M B (raw_munmap_names u1000) empty_class empty_class mz empty_class mz (yb_let u2 (ym_munmap mz u1) mz)" (ma_at_munmap ma_set_page ma_bits_page))
				(m0 #"u = ma_wrong y → ¬ ym_window u1000 u1000 ⊆ y → ym_munmap_step (raw_munmap_names u1000) empty_class empty_class mz empty_class mz u2 (ym_munmap mz u1) mz u" ma_munmaps)
				(m #"u = ym_state (adjoin_class (raw_munmap_names u1000) (pair u2 (pr (yb_bv u40) mz))) raw_update_deps empty_class u1 (adjoin_class empty_class (pair mz (ym_space_load y empty_class empty_class))) u1 mz → ¬ ym_window u1000 u1000 ⊆ y → ym_munmap_step (raw_munmap_names u1000) empty_class empty_class mz empty_class mz u2 (ym_munmap mz u1) mz u" m0)
				(c #"ym_lets P L M (raw_munmap_names u1000) empty_class empty_class mz empty_class mz u2 (ym_munmap mz u1) mz u → raw_case P L M (raw_munmap_names u1000) empty_class empty_class mz empty_class mz (yb_let u2 (ym_munmap mz u1) mz) u" (raw_case_lets raw_set2 raw_pr_set raw_set0))
				(h #"u = ym_state (adjoin_class (raw_munmap_names u1000) (pair u2 (pr (yb_bv u40) mz))) raw_update_deps empty_class u1 (adjoin_class empty_class (pair mz (ym_space_load y empty_class empty_class))) u1 mz → ¬ ym_window u1000 u1000 ⊆ y → raw_case P L M (raw_munmap_names u1000) empty_class empty_class mz empty_class mz (yb_let u2 (ym_munmap mz u1) mz) u" (by taut m c (ym_lets P L M (raw_munmap_names u1000) empty_class empty_class mz empty_class mz u2 (ym_munmap mz u1) mz u)))
				(b #"raw_here P L M B (raw_munmap_names u1000) empty_class empty_class mz empty_class mz (yb_let u2 (ym_munmap mz u1) mz) → ¬ ym_window u1000 u1000 ⊆ y → raw_here P L M B (adjoin_class (raw_munmap_names u1000) (pair u2 (pr (yb_bv u40) mz))) raw_update_deps empty_class u1 (adjoin_class empty_class (pair mz (ym_space_load y empty_class empty_class))) u1 mz" (!! raw_here_next u ma_names_set empty_is_set empty_is_set raw_set0 empty_is_set raw_set0 raw_pr_set h))
				(z #"raw_here P L M B (adjoin_class (raw_munmap_names u1000) (pair u2 (pr (yb_bv u40) mz))) raw_update_deps empty_class u1 (adjoin_class empty_class (pair mz (ym_space_load y empty_class empty_class))) u1 mz → ∃ s (s = ym_state (adjoin_class (raw_munmap_names u1000) (pair u2 (pr (yb_bv u40) mz))) raw_update_deps empty_class u1 (adjoin_class empty_class (pair mz (ym_space_load y empty_class empty_class))) u1 mz ∧ ym_at P L M B s)" Lid)
				(w #"s = ym_state (adjoin_class (raw_munmap_names u1000) (pair u2 (pr (yb_bv u40) mz))) raw_update_deps empty_class u1 (adjoin_class empty_class (pair mz (ym_space_load y empty_class empty_class))) u1 mz → ym_wrong s" (ma_is_wrong (ax_mp ma_names_set ym_adjoin_set) at_2nd_ds empty_is_set (ax_mp empty_is_set ym_adjoin_set) raw_set1 raw_set0))
				(k #"s = ym_state (adjoin_class (raw_munmap_names u1000) (pair u2 (pr (yb_bv u40) mz))) raw_update_deps empty_class u1 (adjoin_class empty_class (pair mz (ym_space_load y empty_class empty_class))) u1 mz ∧ ym_at P L M B s → (s = ym_state (adjoin_class (raw_munmap_names u1000) (pair u2 (pr (yb_bv u40) mz))) raw_update_deps empty_class u1 (adjoin_class empty_class (pair mz (ym_space_load y empty_class empty_class))) u1 mz ∧ ym_at P L M B s) ∧ ym_wrong s" (by taut w))
				(k2 #"∃ s (s = ym_state (adjoin_class (raw_munmap_names u1000) (pair u2 (pr (yb_bv u40) mz))) raw_update_deps empty_class u1 (adjoin_class empty_class (pair mz (ym_space_load y empty_class empty_class))) u1 mz ∧ ym_at P L M B s) → ∃ s ((s = ym_state (adjoin_class (raw_munmap_names u1000) (pair u2 (pr (yb_bv u40) mz))) raw_update_deps empty_class u1 (adjoin_class empty_class (pair mz (ym_space_load y empty_class empty_class))) u1 mz ∧ ym_at P L M B s) ∧ ym_wrong s)" (!! eximi s k))
				(by taut a b z k2)))
		(theorem F ma_page_has0 ((i j set)) #"j = mz → i = u1000 → i ∈ ym_window u1000 u1000"
			(proof
				(n #"j = mz → (pNat j ↔ pNat mz)" (by congr))
				(l #"j = mz → (paLT j u1000 ↔ paLT mz u1000)" (by congr))
				(n1 #"pNat mz" (by lia))
				(l1 #"paLT mz u1000" (by lia))
				(f #"pNat j → finiteNat j" lit_fin)
				(b #"finiteNat j ∧ paLT j u1000 → word_below u1000 j" Lid)
				(p1 #"j = mz → pAdd u1000 j = pAdd u1000 mz" (by congr))
				(p2 #"pAdd u1000 mz = u1000" (by lia))
				(p3 #"pAdd u1000 j = pAdd u1000 mz → pAdd u1000 mz = u1000 → pAdd u1000 j = u1000" Teqtr)
				(p4 #"pAdd u1000 j = u1000 → i = u1000 → pAdd u1000 j = i" (exp (mEqTrd anl (opsSym anr))))
				(g #"j = mz ∧ i = u1000 → word_below u1000 j ∧ pAdd u1000 j = i" (by taut n l n1 l1 f b p1 p2 p3 p4))
				(g2 #"j = mz ∧ i = u1000 → seq_win u1000 u1000 i" (by exi g j))
				(m #"i ∈ ym_window u1000 u1000 ↔ seq_win u1000 u1000 i" ma_window_at)
				(by taut g2 m)))
		(theorem F pub raw_page_not_mapped () #"¬ ym_window u1000 u1000 ⊆ empty_class"
			(proof
				(a #"i = u1000 → i ∈ ym_window u1000 u1000" (ax_mp raw_set0 (!! eex j ma_page_has0)))
				(s #"ym_window u1000 u1000 ⊆ empty_class → i ∈ ym_window u1000 u1000 → i ∈ empty_class" sub_mem)
				(n #"¬ i ∈ empty_class" in_empty)
				(k #"i = u1000 → ¬ ym_window u1000 u1000 ⊆ empty_class" (by taut a s n))
				(ax_mp ma_set_page (!! eex i k))))
		# --munmap of the octets at 4097 has no step
		(theorem F ma_odd ((n set)) #"finiteNat n → ¬ Tb1 u800 = pMul u1000 n"
			(proof
				(f #"finiteNat n → pNat n" bNatCv)
				(a #"(pNat n ∧ Tb1 u800 = pMul u1000 n) ∧ paLT n u2 → paLT mz mz" (by lia :cert ((0 1) (1 4096))))
				(b #"pNat n ∧ ¬ paLT n u2 → ¬ paLT (pMul u1000 n) u2000" (by lia :cert ((0 4096))))
				(c #"Tb1 u800 = pMul u1000 n → (paLT (Tb1 u800) u2000 ↔ paLT (pMul u1000 n) u2000)" (by congr))
				(l #"paLT (Tb1 u800) u2000" (by lia))
				(z #"¬ paLT mz mz" (by lia))
				(by taut f a b c l z)))
		(theorem F ma_odd_page ((p set)) #"p = Tb1 u800 → ¬ ym_page p"
			(proof
				(t #"p = Tb1 u800 → p = pMul u1000 j → Tb1 u800 = pMul u1000 j" Teqtr3)
				(z #"finiteNat j → ¬ Tb1 u800 = pMul u1000 j" ma_odd)
				(a #"p = Tb1 u800 → (finiteNat j ∧ p = pMul u1000 j → ¬ T.)" (by taut t z))
				(b #"p = Tb1 u800 → (∃ j (finiteNat j ∧ p = pMul u1000 j) → ¬ T.)" (!! opsElim j a))
				(d #"ym_page p → ∃ j (finiteNat j ∧ p = pMul u1000 j)" Lid)
				(by taut b d)))
		(theorem F ma_address_is ((A W class) (p set) (ha #"is_set A") (hw #"is_set W")) #"yb_at (raw_munmap_names A) mz W p → p = A"
			(proof
				(m #"pair mz (pr W p) ∈ raw_munmap_names A ↔ pair mz (pr W p) ∈ adjoin_class empty_class (pair mz (pr (yb_bv u40) A)) ∨ pair mz (pr W p) = pair u1 (pr (yb_bv u40) u1000)" (raw_in_adjoin ym_pair_set))
				(m1 #"pair mz (pr W p) ∈ adjoin_class empty_class (pair mz (pr (yb_bv u40) A)) ↔ pair mz (pr W p) ∈ empty_class ∨ pair mz (pr W p) = pair mz (pr (yb_bv u40) A)" (raw_in_adjoin ym_pair_set))
				(n #"¬ pair mz (pr W p) ∈ empty_class" not_in_empty)
				(i1 #"pair mz (pr W p) = pair u1 (pr (yb_bv u40) u1000) → mz = u1 ∧ pr W p = pr (yb_bv u40) u1000" (pair_inj raw_set0 raw_pr_set raw_set1 raw_pr_set))
				(n1 #"¬ mz = u1" (by lia))
				(i2 #"pair mz (pr W p) = pair mz (pr (yb_bv u40) A) → mz = mz ∧ pr W p = pr (yb_bv u40) A" (pair_inj raw_set0 raw_pr_set raw_set0 raw_pr_set))
				(e #"pair W p = pair (yb_bv u40) A → p = A" (rg_pair_right ha hw raw_pr_set))
				(e1 #"pr W p = pr (yb_bv u40) A → p = A" e)
				(d #"yb_at (raw_munmap_names A) mz W p → pair mz (pr W p) ∈ raw_munmap_names A" Lid)
				(by taut m m1 n i1 n1 i2 e1 d)))
		(theorem F ma_far () #"at_far u4" (proof (a #"¬ u4 = mz" (by lia)) (b #"¬ u4 = u1" (by lia)) (c #"¬ u4 = Tb1 u1" (by lia)) (by taut a b c (at_far u4))))
		(theorem F ma_no_memory ((X Y class)) #"¬ pr u4 X = pr u2 Y" (proof (n #"¬ u4 = u2" (by lia)) (raw_kinds raw_set2 n)))
		# A system call has no step of its own as an op with a value or as an update
		(theorem F ma_no_let ((P L M G D C E S N X J R class) (u set)) #"¬ ym_let_step P L M G D C E S N X (pr u4 R) J u"
			(proof
				(a0 #"¬ ym_pure P L (pr u4 R) G D v r" (at_no_pure ma_far))
				(a1 #"ym_pure P L (pr u4 R) G D v r ∧ u = ym_state (yb_set G X v) (ym_deps_set D X r) C E S N J → ¬ T." (by taut a0))
				(aa #"raw_let_op P L G D C E S N X (pr u4 R) J u → ¬ T." (!! eex v (!! eex r a1)))
				(b0 #"¬ ym_false P L (pr u4 R) G v" (at_no_false ma_far))
				(b1 #"ym_false P L (pr u4 R) G v ∧ r = {i | ∃ a ((ym_int_name (pr u4 R) a ∨ ym_ptr_name (pr u4 R) a) ∧ pair a i ∈ D)} ∧ u = ym_state (yb_set G X v) (ym_deps_set D X r) C u1 S N J → ¬ T." (by taut b0))
				(b #"raw_let_false P L G D C S N X (pr u4 R) J u → ¬ T." (!! eex v (!! eex r b1)))
				(i1 #"¬ pr u4 R = ym_load a k l o" ma_no_memory)
				(c1 #"(pr u4 R = ym_load a k l o ∧ yb_at G a (yb_bv u40) p) ∧ (ym_access p k l o ∧ ym_mapped M p k ∧ ym_load_order o) ∧ ∃ y ∃ w ∃ m (yb_bits (pMul u8 k) y ∧ ym_actions kind_read p k o y empty_class (ym_deps D a) C w m ∧ u = ym_state (yb_set G X (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set D X (ym_new N m)) C E (bytes_cat S N w) (pAdd N m) J) → ¬ T." (by taut i1))
				(c #"raw_let_word M G D C E S N X (pr u4 R) J u → ¬ T." (!! eex a (!! eex k (!! eex l (!! eex o (!! eex p c1))))))
				(d #"ym_let_step P L M G D C E S N X (pr u4 R) J u → raw_let_op P L G D C E S N X (pr u4 R) J u ∨ raw_let_false P L G D C S N X (pr u4 R) J u ∨ raw_let_word M G D C E S N X (pr u4 R) J u" Lid)
				(by taut aa b c d)))
		(theorem F ma_no_way ((G D C R class) (a k b p y h m q set)) #"¬ (ym_rmw_way (pr u4 R) D C a k b p y h m q ∨ ym_cas_way G (pr u4 R) D C a k b p y h m q)"
			(proof
				(n #"¬ pr u4 R = ym_rmw t a k b o" ma_no_memory)
				(r0 #"(pr u4 R = ym_rmw t a k b o ∧ ym_update_orders o r w ∧ ym_combine t (pMul u8 k) y h z) ∧ (m = u2 ∧ q = ym_two (ym_ex kind_read p k r y empty_class (ym_deps D a) C) (ym_ex kind_write p k w z (ym_deps D b) (ym_deps D a) C)) → ¬ T." (by taut n))
				(r1 #"ym_rmw_way (pr u4 R) D C a k b p y h m q → ¬ T." (!! eex t (!! eex o (!! eex r (!! eex w (!! eex z r0))))))
				(n2 #"¬ pr u4 R = ym_cas a k b c o t" ma_no_memory)
				(c0 #"(pr u4 R = ym_cas a k b c o t ∧ (t = ord_rlx ∨ t = ord_acq)) ∧ (yb_at G c (yb_bv (pMul u8 k)) z ∧ yb_bits (pMul u8 k) z ∧ ∃ r ∃ w (ym_update_orders o r w ∧ ym_cas_does D c C a k b p y h z r w t m q)) → ¬ T." (by taut n2))
				(c1 #"ym_cas_way G (pr u4 R) D C a k b p y h m q → ¬ T." (!! eex c (!! eex o (!! eex t (!! eex z c0)))))
				(by taut r1 c1)))
		(theorem F ma_no_update ((M G D C E S N X J R class) (u set)) #"¬ ym_update_step M G D C E S N X (pr u4 R) J u"
			(proof
				(w #"¬ (ym_rmw_way (pr u4 R) D C a k b p y h m q ∨ ym_cas_way G (pr u4 R) D C a k b p y h m q)" ma_no_way)
				(w1 #"(ym_rmw_way (pr u4 R) D C a k b p y h m q ∨ ym_cas_way G (pr u4 R) D C a k b p y h m q) ∧ u = ym_state (yb_set G X (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set D X (ym_new N u1)) C E (bytes_cat S N q) (pAdd N m) J → ¬ T." (by taut w))
				(w2 #"∃ m ∃ q ((ym_rmw_way (pr u4 R) D C a k b p y h m q ∨ ym_cas_way G (pr u4 R) D C a k b p y h m q) ∧ u = ym_state (yb_set G X (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set D X (ym_new N u1)) C E (bytes_cat S N q) (pAdd N m) J) → ¬ T." (!! eex m (!! eex q w1)))
				(k0 #"(yb_at G a (yb_bv u40) p ∧ yb_at G b (yb_bv (pMul u8 k)) h) ∧ (ym_access p k k ord_rlx ∧ ym_mapped M p k) ∧ yb_bits (pMul u8 k) y ∧ ∃ m ∃ q ((ym_rmw_way (pr u4 R) D C a k b p y h m q ∨ ym_cas_way G (pr u4 R) D C a k b p y h m q) ∧ u = ym_state (yb_set G X (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set D X (ym_new N u1)) C E (bytes_cat S N q) (pAdd N m) J) → ¬ T." (by taut w2))
				(k1 #"∃ a ∃ k ∃ b ∃ p ∃ y ∃ h ((yb_at G a (yb_bv u40) p ∧ yb_at G b (yb_bv (pMul u8 k)) h) ∧ (ym_access p k k ord_rlx ∧ ym_mapped M p k) ∧ yb_bits (pMul u8 k) y ∧ ∃ m ∃ q ((ym_rmw_way (pr u4 R) D C a k b p y h m q ∨ ym_cas_way G (pr u4 R) D C a k b p y h m q) ∧ u = ym_state (yb_set G X (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set D X (ym_new N u1)) C E (bytes_cat S N q) (pAdd N m) J)) → ¬ T." (!! eex a (!! eex k (!! eex b (!! eex p (!! eex y (!! eex h k0)))))))
				(d #"ym_update_step M G D C E S N X (pr u4 R) J u ↔ ∃ a ∃ k ∃ b ∃ p ∃ y ∃ h ((yb_at G a (yb_bv u40) p ∧ yb_at G b (yb_bv (pMul u8 k)) h) ∧ (ym_access p k k ord_rlx ∧ ym_mapped M p k) ∧ yb_bits (pMul u8 k) y ∧ ∃ m ∃ q ((ym_rmw_way (pr u4 R) D C a k b p y h m q ∨ ym_cas_way G (pr u4 R) D C a k b p y h m q) ∧ u = ym_state (yb_set G X (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set D X (ym_new N u1)) C E (bytes_cat S N q) (pAdd N m) J))" (!! ym_update_ways a k b p y h m q))
				(by taut k1 d)))
		(theorem F ma_call_same ((X Y V W class)) #"pr u4 (pr X Y) = pr u4 (pr V W) → pr X Y = pr V W"
			(proof (i #"pair u4 (pr X Y) = pair u4 (pr V W) → u4 = u4 ∧ pr X Y = pr V W" (pair_inj raw_set4 raw_pr_set raw_set4 raw_pr_set)) (i1 #"pr u4 (pr X Y) = pr u4 (pr V W) → u4 = u4 ∧ pr X Y = pr V W" i) (by taut i1)))
		(theorem F ma_munmap_no_mmap ((A K N class)) #"¬ ym_munmap A K = linux_amd64_mmap N"
			(proof
				(n0 #"¬ Tb0 (Tb1 u1) = u2" (by lia))
				(n #"¬ pr (Tb0 (Tb1 u1)) (pr A K) = pr u2 N" (raw_kinds raw_set2 n0))
				(p #"pr u4 (pr (Tb0 (Tb1 u1)) (pr A K)) = pr u4 (pr u2 N) → pr (Tb0 (Tb1 u1)) (pr A K) = pr u2 N" ma_call_same)
				(d #"ym_munmap A K = linux_amd64_mmap N → pr u4 (pr (Tb0 (Tb1 u1)) (pr A K)) = pr u4 (pr u2 N)" Lid)
				(by taut n p d)))
		(theorem F ma_munmap_same ((A K class) (a n set) (ha #"is_set A") (hk #"is_set K")) #"ym_munmap A K = ym_munmap a n → A = a ∧ K = n"
			(proof
				(p #"pr u4 (pr (Tb0 (Tb1 u1)) (pr A K)) = pr u4 (pr (Tb0 (Tb1 u1)) (pr a n)) → pr (Tb0 (Tb1 u1)) (pr A K) = pr (Tb0 (Tb1 u1)) (pr a n)" ma_call_same)
				(p1 #"ym_munmap A K = ym_munmap a n → pair (Tb0 (Tb1 u1)) (pair A K) = pair (Tb0 (Tb1 u1)) (pair a n)" p)
				(p2 #"pair (Tb0 (Tb1 u1)) (pair A K) = pair (Tb0 (Tb1 u1)) (pair a n) → Tb0 (Tb1 u1) = Tb0 (Tb1 u1) ∧ pair A K = pair a n" (pair_inj raw_set6 ym_pair_set raw_set6 ym_pair_set))
				(p3 #"pair A K = pair a n → A = a ∧ K = n" (pair_inj ha hk set_is_set set_is_set))
				(by taut p1 p2 p3)))
		(theorem F ma_no_mmap ((G D C E S N X J A K class) (u set)) #"¬ ym_mmap_step G D C E S N X (ym_munmap A K) J u"
			(proof
				(n1 #"¬ ym_munmap A K = linux_amd64_mmap n" ma_munmap_no_mmap)
				(a #"(ym_munmap A K = linux_amd64_mmap n ∧ yb_at G n (yb_bv u40) k) ∧ ((linux_amd64_error r ∧ u = ym_state (yb_set G X (pr (yb_bv u40) r)) (ym_deps_set D X empty_class) C E S N J) ∨ ∃ y ∃ z ∃ w (((ym_page r ∧ ¬ paLT u800000000000 (pAdd r k)) ∧ inter_class y (ym_window r k) = empty_class ∧ z = union_class y (ym_window r k)) ∧ ym_fill r k (seq_rep mz k) (ym_new N u1) C w ∧ u = ym_state (yb_set G X (pr (yb_bv u40) r)) (ym_deps_set D X (ym_new N u1)) C E (bytes_cat S N (bytes_cat (ym_two (ym_space_load y (ym_deps D n) C) (ym_space_store z (ym_deps D n) C)) u2 w)) (pAdd N (pAdd u2 k)) J)) → ¬ T." (by taut n1))
				(b #"ym_mmap_step G D C E S N X (ym_munmap A K) J u → ¬ T." (!! eex n (!! eex k (!! eex r a))))
				(by taut b)))
		(theorem F ma_odd_munmap ((D C E S N X J class) (g u set)) #"raw_munmap_names (Tb1 u800) = g → ¬ ym_munmap_step g D C E S N X (ym_munmap mz u1) J u"
			(proof
				(s #"ym_munmap mz u1 = ym_munmap a n → mz = a ∧ u1 = n" (ma_munmap_same raw_set0 raw_set1))
				(c #"raw_munmap_names (Tb1 u800) = g ∧ mz = a → (yb_at (raw_munmap_names (Tb1 u800)) mz (yb_bv u40) p ↔ yb_at g a (yb_bv u40) p)" (by congr))
				(v #"yb_at (raw_munmap_names (Tb1 u800)) mz (yb_bv u40) p → p = Tb1 u800" (ma_address_is ma_set_odd raw_pr_set))
				(x #"p = Tb1 u800 → ¬ ym_page p" ma_odd_page)
				(k0 #"raw_munmap_names (Tb1 u800) = g → (((ym_munmap mz u1 = ym_munmap a n ∧ yb_at g a (yb_bv u40) p ∧ yb_at g n (yb_bv u40) k) ∧ (ym_page p ∧ ym_page k)) ∧ ((linux_amd64_error r ∧ u = ym_state (yb_set g X (pr (yb_bv u40) r)) (ym_deps_set D X empty_class) C E S N J) ∨ ∃ y (r = mz ∧ ((ym_window p k ⊆ y ∧ ∃ z (z = minus_class y (ym_window p k) ∧ u = ym_state (yb_set g X (pr (yb_bv u40) r)) (ym_deps_set D X (ym_new N u1)) C E (bytes_cat S N (ym_two (ym_space_load y (union_class (ym_deps D a) (ym_deps D n)) C) (ym_space_store z (union_class (ym_deps D a) (ym_deps D n)) C))) (pAdd N u2) J)) ∨ (¬ ym_window p k ⊆ y ∧ u = ym_state (yb_set g X (pr (yb_bv u40) r)) (ym_deps_set D X (ym_new N u1)) C u1 (bytes_cat S N (bytes_one (ym_space_load y (union_class (ym_deps D a) (ym_deps D n)) C))) (pAdd N u1) J)))) → ¬ T.)" (by taut s c v x))
				(k1 #"raw_munmap_names (Tb1 u800) = g → (ym_munmap_step g D C E S N X (ym_munmap mz u1) J u → ¬ T.)" (!! opsElim a (!! opsElim n (!! opsElim p (!! opsElim k (!! opsElim r k0))))))
				(by taut k1)))
		(theorem F ma_munmap_no_call ((A K T R class) (ht #"is_set T") (n0 #"¬ Tb0 (Tb1 u1) = T")) #"¬ ym_munmap A K = pr u4 (pr T R)"
			(proof
				(n #"¬ pr (Tb0 (Tb1 u1)) (pr A K) = pr T R" (raw_kinds ht n0))
				(p #"pr u4 (pr (Tb0 (Tb1 u1)) (pr A K)) = pr u4 (pr T R) → pr (Tb0 (Tb1 u1)) (pr A K) = pr T R" ma_call_same)
				(d #"ym_munmap A K = pr u4 (pr T R) → pr u4 (pr (Tb0 (Tb1 u1)) (pr A K)) = pr u4 (pr T R)" Lid)
				(by taut n p d)))
		(theorem F ma_no_read ((M G D C E S N X J A K class) (u set)) #"¬ ym_read_step M G D C E S N X (ym_munmap A K) J u"
			(proof
				(n1 #"¬ Tb0 (Tb1 u1) = mz" (by lia))
				(n2 #"¬ Tb0 (Tb1 u1) = Tb1 u2" (by lia))
				(r #"¬ ym_munmap A K = linux_amd64_read i a b" (ma_munmap_no_call raw_set0 n1))
				(l #"¬ ym_munmap A K = linux_amd64_list i a b" (ma_munmap_no_call (raw_nat_set (gd1 tu2)) n2))
				(h #"T. → ¬ ym_read_step M G D C E S N X (ym_munmap A K) J u" (!! raw_read_else i a b (La1i r) (La1i l)))
				(ax_mp tru h)))
		(theorem F ma_no_write ((M G D C E S N X J A K class) (u set)) #"¬ ym_write_step M G D C E S N X (ym_munmap A K) J u"
			(proof
				(n1 #"¬ Tb0 (Tb1 u1) = u1" (by lia))
				(r #"¬ ym_munmap A K = linux_amd64_write i a b" (ma_munmap_no_call raw_set1 n1))
				(h #"T. → ¬ ym_write_step M G D C E S N X (ym_munmap A K) J u" (!! raw_write_else i a b (La1i r)))
				(ax_mp tru h)))
		(theorem F ma_odd_lets ((P L M D C E S N X J class) (g f u set)) #"raw_munmap_names (Tb1 u800) = g ∧ ym_munmap mz u1 = f → ¬ ym_lets P L M g D C E S N X f J u"
			(proof
				(a #"¬ ym_let_step P L M g D C E S N X (ym_munmap mz u1) J u" ma_no_let)
				(b #"¬ ym_update_step M g D C E S N X (ym_munmap mz u1) J u" ma_no_update)
				(d #"¬ ym_mmap_step g D C E S N X (ym_munmap mz u1) J u" ma_no_mmap)
				(e #"raw_munmap_names (Tb1 u800) = g → ¬ ym_munmap_step g D C E S N X (ym_munmap mz u1) J u" ma_odd_munmap)
				(c #"ym_munmap mz u1 = f → (ym_lets P L M g D C E S N X (ym_munmap mz u1) J u ↔ ym_lets P L M g D C E S N X f J u)" (by congr))
				(r #"¬ ym_read_step M g D C E S N X (ym_munmap mz u1) J u" ma_no_read)
				(w #"¬ ym_write_step M g D C E S N X (ym_munmap mz u1) J u" ma_no_write)
				(by taut a b d e r w c (ym_lets P L M g D C E S N X (ym_munmap mz u1) J u))))
		(theorem F pub raw_munmap_odd ((P L M B class) (bound s set)) #"pr B (pr mz (raw_munmap_block (Tb1 u800))) ∈ P → ∃ s (ym_at P L M B s ∧ ym_stuck P L M s)"
			(proof
				(a #"pr B (pr mz (raw_munmap_block (Tb1 u800))) ∈ P → raw_here P L M B (raw_munmap_names (Tb1 u800)) empty_class empty_class mz empty_class mz (yb_let u2 (ym_munmap mz u1) mz)" (ma_at_munmap ma_set_odd ma_bits_odd))
				(b #"raw_here P L M B (raw_munmap_names (Tb1 u800)) empty_class empty_class mz empty_class mz (yb_let u2 (ym_munmap mz u1) mz) → ∃ s (s = ym_state (raw_munmap_names (Tb1 u800)) empty_class empty_class mz empty_class mz (yb_let u2 (ym_munmap mz u1) mz) ∧ ym_at P L M B s)" Lid)
				(h #"raw_munmap_names (Tb1 u800) = g ∧ ym_munmap mz u1 = f → ¬ ym_lets P L M g d c e t n x f j u" ma_odd_lets)
				(w #"s = ym_state (raw_munmap_names (Tb1 u800)) empty_class empty_class mz empty_class mz (yb_let u2 (ym_munmap mz u1) mz) → ym_stuck P L M s" (!! at_let_stuck g d c e t n x f j u raw_set2 raw_pr_set raw_set0 h))
				(k #"s = ym_state (raw_munmap_names (Tb1 u800)) empty_class empty_class mz empty_class mz (yb_let u2 (ym_munmap mz u1) mz) ∧ ym_at P L M B s → ym_at P L M B s ∧ ym_stuck P L M s" (by taut w))
				(k2 #"∃ s (s = ym_state (raw_munmap_names (Tb1 u800)) empty_class empty_class mz empty_class mz (yb_let u2 (ym_munmap mz u1) mz) ∧ ym_at P L M B s) → ∃ s (ym_at P L M B s ∧ ym_stuck P L M s)" (!! eximi s k))
				(by taut a b k2)))
		# --ym_forget
		(theorem F ma_rep_set ((x set)) #"is_set (seq_rep x u1)"
			(proof
				(n #"pNat u1" (by lia))
				(o #"pNat u1 → x ∈_class seq_univ → seq_of (seq_rep x u1) u1 seq_univ" seq_repSeq)
				(i #"x ∈_class seq_univ" seq_univAt)
				(s #"seq_of (seq_rep x u1) u1 seq_univ → ∃ s1 s1 = seq_rep x u1" (!! seq_materialize s1))
				(d #"∃ s1 s1 = seq_rep x u1 → is_set (seq_rep x u1)" Lid)
				(by taut n o i s d)))
		(def F local ma_forgot ((x set)) class #"ym_action (ym_label kind_write (ym_octet u8) ord_na x) empty_class empty_class empty_class")
		(def F local ma_after ((x set)) class #"ym_state (raw_word_names u8) empty_class empty_class mz (adjoin_class empty_class (pair mz (ma_forgot x))) u1 mz")
		(theorem F ma_forgets0 ((M class) (a n p k z w x u set))
			#"a = mz → n = u1 → p = u8 → k = u1 → z = seq_rep x u1 → w = bytes_one (ma_forgot x) → u = ma_after x → word_below word_mod8 x ∧ value_defined M u8 → ym_forget_step M (raw_word_names u8) empty_class empty_class mz empty_class mz (ym_forget mz u1) mz u"
			(proof
				(q #"a = mz ∧ n = u1 → ym_forget a n = ym_forget mz u1" (by congr))
				(fl #"ym_forget a n = ym_forget mz u1 → ym_forget mz u1 = ym_forget a n" Teqcom)
				(v #"a = mz ∧ p = u8 → (yb_at (raw_word_names u8) a (yb_bv u40) p ↔ yb_at (raw_word_names u8) mz (yb_bv u40) u8)" (by congr))
				(v1 #"yb_at (raw_word_names u8) mz (yb_bv u40) u8" rg_word_address)
				(c #"n = u1 ∧ k = u1 → (yb_at (raw_word_names u8) n (yb_bv u40) k ↔ yb_at (raw_word_names u8) u1 (yb_bv u40) u1)" (by congr))
				(c1 #"yb_at (raw_word_names u8) u1 (yb_bv u40) u1" rg_word_value)
				(l #"p = u8 ∧ k = u1 → (paLT word_mod64 (pAdd p k) ↔ paLT word_mod64 (pAdd u8 u1))" (by congr))
				(l1 #"¬ paLT word_mod64 (pAdd u8 u1)" (by lia))
				(m #"p = u8 ∧ k = u1 → (ym_mapped M p k ↔ ym_mapped M u8 u1)" (by congr))
				(m1 #"value_defined M u8 → ym_mapped M u8 u1" raw_mapped)
				(f #"((p = u8 ∧ k = u1) ∧ z = seq_rep x u1) ∧ w = bytes_one (ma_forgot x) → (ym_fill p k z empty_class empty_class w ↔ ym_fill u8 u1 (seq_rep x u1) empty_class empty_class (bytes_one (ma_forgot x)))" (by congr))
				(f0 #"word_below word_mod8 x → ym_fill u8 u1 (seq_rep x u1) empty_class empty_class (bytes_one (ym_action (ym_label kind_write (ym_octet u8) ord_na x) empty_class empty_class empty_class))" (ma_fill tu8))
				(f1 #"word_below word_mod8 x → ym_fill u8 u1 (seq_rep x u1) empty_class empty_class (bytes_one (ma_forgot x))" f0)
				(e3 #"bytes_cat empty_class mz (bytes_one (ma_forgot x)) = adjoin_class empty_class (pair mz (ma_forgot x))" (raw_cat_one pZeroNat ym_action_set raw_pairs_none))
				(e4 #"pAdd mz u1 = u1" (by lia))
				(s1 #"k = u1 ∧ w = bytes_one (ma_forgot x) → ym_state (raw_word_names u8) empty_class empty_class mz (bytes_cat empty_class mz w) (pAdd mz k) mz = ym_state (raw_word_names u8) empty_class empty_class mz (bytes_cat empty_class mz (bytes_one (ma_forgot x))) (pAdd mz u1) mz" (by congr))
				(s2 #"T. → ym_state (raw_word_names u8) empty_class empty_class mz (bytes_cat empty_class mz (bytes_one (ma_forgot x))) (pAdd mz u1) mz = ym_state (raw_word_names u8) empty_class empty_class mz (adjoin_class empty_class (pair mz (ma_forgot x))) u1 mz" (by congr))
				(s3 #"ym_state (raw_word_names u8) empty_class empty_class mz (bytes_cat empty_class mz (bytes_one (ma_forgot x))) (pAdd mz u1) mz = ma_after x" (ax_mp tru s2))
				(s #"k = u1 ∧ w = bytes_one (ma_forgot x) → ym_state (raw_word_names u8) empty_class empty_class mz (bytes_cat empty_class mz w) (pAdd mz k) mz = ma_after x" (mEqTrd s1 (La1i s3)))
				(t #"u = ma_after x → ym_state (raw_word_names u8) empty_class empty_class mz (bytes_cat empty_class mz w) (pAdd mz k) mz = ma_after x → u = ym_state (raw_word_names u8) empty_class empty_class mz (bytes_cat empty_class mz w) (pAdd mz k) mz" (exp (mEqTrd anl (opsSym anr))))
				(k0 #"((((a = mz ∧ n = u1) ∧ (p = u8 ∧ k = u1)) ∧ (z = seq_rep x u1 ∧ w = bytes_one (ma_forgot x))) ∧ u = ma_after x) ∧ (word_below word_mod8 x ∧ value_defined M u8) → ym_fill p k z empty_class empty_class w ∧ u = ym_state (raw_word_names u8) empty_class empty_class mz (bytes_cat empty_class mz w) (pAdd mz k) mz" (by taut f f1 s t))
				(k1 #"((((a = mz ∧ n = u1) ∧ (p = u8 ∧ k = u1)) ∧ (z = seq_rep x u1 ∧ w = bytes_one (ma_forgot x))) ∧ u = ma_after x) ∧ (word_below word_mod8 x ∧ value_defined M u8) → ∃ z1 ∃ w1 (ym_fill p k z1 empty_class empty_class w1 ∧ u = ym_state (raw_word_names u8) empty_class empty_class mz (bytes_cat empty_class mz w1) (pAdd mz k) mz)" (by exi k0 z w))
				(k2 #"((((a = mz ∧ n = u1) ∧ (p = u8 ∧ k = u1)) ∧ (z = seq_rep x u1 ∧ w = bytes_one (ma_forgot x))) ∧ u = ma_after x) ∧ (word_below word_mod8 x ∧ value_defined M u8) → (ym_forget mz u1 = ym_forget a n ∧ yb_at (raw_word_names u8) a (yb_bv u40) p ∧ yb_at (raw_word_names u8) n (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k) ∧ ∃ z1 ∃ w1 (ym_fill p k z1 empty_class empty_class w1 ∧ u = ym_state (raw_word_names u8) empty_class empty_class mz (bytes_cat empty_class mz w1) (pAdd mz k) mz)" (by taut q fl v v1 c c1 l l1 m m1 k1))
				(e #"((((a = mz ∧ n = u1) ∧ (p = u8 ∧ k = u1)) ∧ (z = seq_rep x u1 ∧ w = bytes_one (ma_forgot x))) ∧ u = ma_after x) ∧ (word_below word_mod8 x ∧ value_defined M u8) → ym_forget_step M (raw_word_names u8) empty_class empty_class mz empty_class mz (ym_forget mz u1) mz u" (by exi k2 a n p k))
				(by taut e)))
		(theorem F ma_forgets ((M class) (x u set)) #"u = ma_after x → word_below word_mod8 x ∧ value_defined M u8 → ym_forget_step M (raw_word_names u8) empty_class empty_class mz empty_class mz (ym_forget mz u1) mz u"
			(put-sets '((a . raw_set0) (n . raw_set1) (p . raw_set8) (k . raw_set1) (z . ma_rep_set) (w . (raw_one_set ym_action_set))) 'ma_forgets0))
		(theorem F pub raw_forget_stores ((P L M B class) (x set) (bound s set))
			#"word_below word_mod8 x → pr B (pr mz (raw_update_block u8 (yb_do (ym_forget mz u1) mz))) ∈ P ∧ value_defined M u8 → ∃ s (s = ym_state (raw_word_names u8) empty_class empty_class mz (adjoin_class empty_class (pair mz (ym_action (ym_label kind_write (ym_octet u8) ord_na x) empty_class empty_class empty_class))) u1 mz ∧ ym_at P L M B s)"
			(proof
				(a0 #"pr B (pr mz (yb_let mz (yb_const u40 u8) (yb_let u1 (yb_const u40 u1) (yb_do (ym_forget mz u1) mz)))) ∈ P → raw_here P L M B (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_do (ym_forget mz u1) mz)" (rg_at_names raw_pr_set raw_set8 raw_bits_address))
				(a #"pr B (pr mz (raw_update_block u8 (yb_do (ym_forget mz u1) mz))) ∈ P → raw_here P L M B (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_do (ym_forget mz u1) mz)" a0)
				(m0 #"u = ma_after x → word_below word_mod8 x ∧ value_defined M u8 → ym_forget_step M (raw_word_names u8) empty_class empty_class mz empty_class mz (ym_forget mz u1) mz u" ma_forgets)
				(m #"u = ym_state (raw_word_names u8) empty_class empty_class mz (adjoin_class empty_class (pair mz (ym_action (ym_label kind_write (ym_octet u8) ord_na x) empty_class empty_class empty_class))) u1 mz → word_below word_mod8 x ∧ value_defined M u8 → ym_forget_step M (raw_word_names u8) empty_class empty_class mz empty_class mz (ym_forget mz u1) mz u" m0)
				(c #"ym_dos M (raw_word_names u8) empty_class empty_class mz empty_class mz (ym_forget mz u1) mz u → raw_case P L M (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_do (ym_forget mz u1) mz) u" (raw_case_dos raw_pr_set raw_set0))
				(h #"u = ym_state (raw_word_names u8) empty_class empty_class mz (adjoin_class empty_class (pair mz (ym_action (ym_label kind_write (ym_octet u8) ord_na x) empty_class empty_class empty_class))) u1 mz → word_below word_mod8 x ∧ value_defined M u8 → raw_case P L M (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_do (ym_forget mz u1) mz) u" (by taut m c (ym_dos M (raw_word_names u8) empty_class empty_class mz empty_class mz (ym_forget mz u1) mz u)))
				(b #"raw_here P L M B (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_do (ym_forget mz u1) mz) → word_below word_mod8 x ∧ value_defined M u8 → raw_here P L M B (raw_word_names u8) empty_class empty_class mz (adjoin_class empty_class (pair mz (ym_action (ym_label kind_write (ym_octet u8) ord_na x) empty_class empty_class empty_class))) u1 mz" (!! raw_here_next u rg_word_names_set empty_is_set empty_is_set raw_set0 empty_is_set raw_set0 raw_pr_set h))
				(z #"raw_here P L M B (raw_word_names u8) empty_class empty_class mz (adjoin_class empty_class (pair mz (ym_action (ym_label kind_write (ym_octet u8) ord_na x) empty_class empty_class empty_class))) u1 mz → ∃ s (s = ym_state (raw_word_names u8) empty_class empty_class mz (adjoin_class empty_class (pair mz (ym_action (ym_label kind_write (ym_octet u8) ord_na x) empty_class empty_class empty_class))) u1 mz ∧ ym_at P L M B s)" Lid)
				(by taut a b z)))
		# --Accesses of octets that are not mapped then
		(theorem F ma_not_live ((G M class) (a c u set) (bound m set)) #"(ym_unmaps G c u ∧ ¬ related (imm_hb G) a u) ∧ ∀ m (ym_maps G c m → m ∈ ex_init G ∧ related (ex_mo G) m u) → ¬ ym_live G M c a"
			(proof
				(i0 #"∀ v (ym_unmaps G c v → related (imm_hb G) a v) → ∀ v (ym_unmaps G c v → related (imm_hb G) a v)" Lid)
				(i #"∀ v (ym_unmaps G c v → related (imm_hb G) a v) → (ym_unmaps G c u → related (imm_hb G) a u)" (by inst i0 u))
				(n0 #"∀ m (ym_maps G c m → m ∈ ex_init G ∧ related (ex_mo G) m u) → ∀ m (ym_maps G c m → m ∈ ex_init G ∧ related (ex_mo G) m u)" Lid)
				(n1 #"∀ m (ym_maps G c m → m ∈ ex_init G ∧ related (ex_mo G) m u) → (ym_maps G c n → n ∈ ex_init G ∧ related (ex_mo G) n u)" (by inst n0 n))
				(v0 #"∀ v (ym_unmaps G c v ∧ related (ex_mo G) n v → related (imm_hb G) a v) → ∀ v (ym_unmaps G c v ∧ related (ex_mo G) n v → related (imm_hb G) a v)" Lid)
				(v1 #"∀ v (ym_unmaps G c v ∧ related (ex_mo G) n v → related (imm_hb G) a v) → (ym_unmaps G c u ∧ related (ex_mo G) n u → related (imm_hb G) a u)" (by inst v0 u))
				(k #"(ym_unmaps G c u ∧ ¬ related (imm_hb G) a u) ∧ ∀ m (ym_maps G c m → m ∈ ex_init G ∧ related (ex_mo G) m u) → ((ym_maps G c n ∧ related (raw_seen G) n a) ∧ ∀ v (ym_unmaps G c v ∧ related (ex_mo G) n v → related (imm_hb G) a v) → ¬ T.)" (by taut n1 v1))
				(k1 #"(ym_unmaps G c u ∧ ¬ related (imm_hb G) a u) ∧ ∀ m (ym_maps G c m → m ∈ ex_init G ∧ related (ex_mo G) m u) → (∃ n ((ym_maps G c n ∧ related (raw_seen G) n a) ∧ ∀ v (ym_unmaps G c v ∧ related (ex_mo G) n v → related (imm_hb G) a v)) → ¬ T.)" (!! opsElim n k))
				(d #"ym_live G M c a → (value_defined M c ∧ ∀ v (ym_unmaps G c v → related (imm_hb G) a v)) ∨ ∃ n ((ym_maps G c n ∧ related (raw_seen G) n a) ∧ ∀ v (ym_unmaps G c v ∧ related (ex_mo G) n v → related (imm_hb G) a v))" Lid)
				(by taut i k1 d)))
		(theorem F pub raw_loose_access ((G M class) (a c u set) (bound m set))
			#"value_defined M c ∧ (raw_own G a ∧ ym_touches G c a) ∧ (ym_unmaps G c u ∧ ¬ related (imm_hb G) a u) ∧ ∀ m (ym_maps G c m → m ∈ ex_init G ∧ related (ex_mo G) m u) → ym_loose G M"
			(proof
				(l #"(ym_unmaps G c u ∧ ¬ related (imm_hb G) a u) ∧ ∀ m (ym_maps G c m → m ∈ ex_init G ∧ related (ex_mo G) m u) → ¬ ym_live G M c a" (!! ma_not_live m))
				(k #"value_defined M c ∧ (raw_own G a ∧ ym_touches G c a) ∧ (ym_unmaps G c u ∧ ¬ related (imm_hb G) a u) ∧ ∀ m (ym_maps G c m → m ∈ ex_init G ∧ related (ex_mo G) m u) → (raw_own G a ∧ ym_touches G c a) ∧ ¬ ym_live G M c a" (by taut l))
				(by exi k a c)))
		(theorem F pub raw_live_not_loose ((G M class) (bound a c set)) #"∀ a ∀ c (raw_own G a ∧ ym_touches G c a → ym_live G M c a) → ¬ ym_loose G M"
			(proof
				(i0 #"∀ a ∀ c (raw_own G a ∧ ym_touches G c a → ym_live G M c a) → ∀ a ∀ c (raw_own G a ∧ ym_touches G c a → ym_live G M c a)" Lid)
				(i #"∀ a ∀ c (raw_own G a ∧ ym_touches G c a → ym_live G M c a) → (raw_own G x ∧ ym_touches G y x → ym_live G M y x)" (by inst i0 x y))
				(k #"∀ a ∀ c (raw_own G a ∧ ym_touches G c a → ym_live G M c a) → ((raw_own G x ∧ ym_touches G y x) ∧ ¬ ym_live G M y x → ¬ T.)" (by taut i))
				(k1 #"∀ a ∀ c (raw_own G a ∧ ym_touches G c a → ym_live G M c a) → (∃ x ∃ y ((raw_own G x ∧ ym_touches G y x) ∧ ¬ ym_live G M y x) → ¬ T.)" (!! opsElim x (!! opsElim y k)))
				(d #"ym_loose G M → ∃ x ∃ y ((raw_own G x ∧ ym_touches G y x) ∧ ¬ ym_live G M y x)" Lid)
				(by taut k1 d)))
	))
