(define-library (model yair raw tests io)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model yair raw tests raw) word64-bits)
		(only (model yair raw tests events) put-sets)
		(prefix (only (model yair raw tests mapping) F) model/yair/raw/tests/mapping:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/tests/io"))
		(import-unit F model/yair/raw/tests/mapping:F)
		(def F pub raw_exit_block () class
			#"raw_update_block u8 (yb_let u2 (linux_amd64_write u1 mz u1) (yb_let (Tb1 u1) (yb_const u40 mz) (linux_amd64_exit (Tb1 u1))))")
		(def F pub raw_exit_names () class #"adjoin_class (raw_update_names u1) (pair (Tb1 u1) (pr (yb_bv u40) mz))")
		(def F pub raw_sent ((R X class)) class #"linux_amd64_writeEvent u1 (seq_rep X u1) R")
		(def F pub raw_write_actions ((R X class)) class
			#"adjoin_class (adjoin_class (adjoin_class empty_class (pair mz (ym_action (ym_label kind_read (ym_octet u8) ord_na X) empty_class empty_class empty_class))) (pair u1 (ym_action (ym_label_ex kind_read ym_io ord_rlx mz) empty_class empty_class empty_class))) (pair u2 (ym_action (ym_label_ex kind_write ym_io ord_rlx (pr (raw_sent R X) mz)) (single_class mz) empty_class empty_class))")
		(def F pub raw_exit_actions ((X class)) class
			#"adjoin_class (adjoin_class (raw_write_actions u1 X) (pair (Tb1 u1) (ym_action (ym_label_ex kind_read ym_io ord_rlx (pr (raw_sent u1 X) mz)) empty_class empty_class empty_class))) (pair u4 (ym_action (ym_label_ex kind_write ym_io ord_rlx (pr (linux_amd64_exitEvent mz) (pr (raw_sent u1 X) mz))) empty_class empty_class empty_class))")
		(def F local io_load ((X class)) class #"ym_action (ym_label kind_read (ym_octet u8) ord_na X) empty_class empty_class empty_class")
		(def F local io_store ((X class)) class #"ym_action (ym_label kind_write (ym_octet u8) ord_na X) empty_class (single_class mz) empty_class")
		(def F local io_see ((Y class)) class #"ym_action (ym_label_ex kind_read ym_io ord_rlx Y) empty_class empty_class empty_class")
		(def F local io_put ((E Y D class)) class #"ym_action (ym_label_ex kind_write ym_io ord_rlx (pr E Y)) D empty_class empty_class")
		(def F local io_deps () class #"adjoin_class empty_class (pair u2 u1)")
		# --Traces without `exit`
		(theorem F io_pair_some ((A class) (t set) (ha #"is_set A")) #"¬ pr A t = mz"
			(proof
				(m #"s ∈_class pair a t ↔ upair a a s ∨ upair a t s" pair_at)
				(n #"¬ s ∈_class mz" mNoBits)
				(c #"pair a t = mz → (s ∈_class pair a t ↔ s ∈_class mz)" bCEval)
				(k #"upair a a s → ¬ pair a t = mz" (by taut m n c))
				(p #"∃ s upair a a s" (! pairExists a a s))
				(k1 #"∃ s upair a a s → ¬ pair a t = mz" (!! eex s k))
				(q #"a = A → pair a t = pair A t" (by congr))
				(r #"pair a t = pair A t → pair A t = mz → pair a t = mz" Teqtr)
				(f #"a = A → ¬ pair A t = mz" (by taut k1 p q r))
				(f1 #"¬ pair A t = mz" (ax_mp ha (!! eex a f)))
				f1))
		(theorem F io_runs_none () #"ym_running mz"
			(proof
				(s #"is_set (linux_amd64_exitEvent c)" raw_pr_set)
				(p #"¬ pr (linux_amd64_exitEvent c) t = mz" (io_pair_some s))
				(q #"mz = pr (linux_amd64_exitEvent c) t → pr (linux_amd64_exitEvent c) t = mz" Teqcom)
				(n #"mz = pr (linux_amd64_exitEvent c) t → ¬ T." (by taut p q))
				(n2 #"∃ c ∃ t mz = pr (linux_amd64_exitEvent c) t → ¬ T." (!! eex c (!! eex t n)))
				(d #"¬ ∃ c ∃ t mz = pr (linux_amd64_exitEvent c) t → ym_running mz" Lid)
				(by taut n2 d)))
		(theorem F io_exit_tag () #"is_set (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 u1)))))" (proof (n #"pNat (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 u1)))))" (by lia)) (raw_nat_set n)))
		(theorem F io_runs_sent ((X Y class)) #"ym_running (pr (raw_sent u1 X) Y)"
			(proof
				(n0 #"¬ u1 = Tb0 (Tb0 (Tb1 (Tb1 (Tb1 u1))))" (by lia))
				(n1 #"¬ raw_sent u1 X = linux_amd64_exitEvent c" (raw_kinds io_exit_tag n0))
				(s #"is_set (linux_amd64_exitEvent c)" raw_pr_set)
				(k #"¬ pr (raw_sent u1 X) Y = pr (linux_amd64_exitEvent c) t" (raw_kinds s n1))
				(n #"pr (raw_sent u1 X) Y = pr (linux_amd64_exitEvent c) t → ¬ T." (by taut k))
				(n2 #"∃ c ∃ t pr (raw_sent u1 X) Y = pr (linux_amd64_exitEvent c) t → ¬ T." (!! eex c (!! eex t n)))
				(d #"¬ ∃ c ∃ t pr (raw_sent u1 X) Y = pr (linux_amd64_exitEvent c) t → ym_running (pr (raw_sent u1 X) Y)" Lid)
				(by taut n2 d)))
		# --Dependencies and actions
		(theorem F io_no_dep ((h f set)) #"h = empty_class → h = ym_deps empty_class f"
			(proof (d #"ym_deps empty_class f = empty_class" raw_no_deps) (mEqTrd Lid (opsSym (La1i d)))))
		(theorem F io_no_deps((q f a n set)) #"q = empty_class → q = union_class (ym_deps empty_class f) (union_class (ym_deps empty_class a) (ym_deps empty_class n))"
			(proof
				(d1 #"ym_deps empty_class f = empty_class" raw_no_deps)
				(d2 #"ym_deps empty_class a = empty_class" raw_no_deps)
				(d3 #"ym_deps empty_class n = empty_class" raw_no_deps)
				(c #"T. → union_class (ym_deps empty_class f) (union_class (ym_deps empty_class a) (ym_deps empty_class n)) = union_class empty_class (union_class empty_class empty_class)" (by congr))
				(u1 #"union_class empty_class (union_class empty_class empty_class) = union_class empty_class empty_class" ma_union_none)
				(u2 #"union_class empty_class empty_class = empty_class" ma_union_none)
				(s #"T. → empty_class = union_class (ym_deps empty_class f) (union_class (ym_deps empty_class a) (ym_deps empty_class n))" (opsSym (mEqTrd c (mEqTrd (La1i u1) (La1i u2)))))
				(t #"q = empty_class → empty_class = union_class (ym_deps empty_class f) (union_class (ym_deps empty_class a) (ym_deps empty_class n)) → q = union_class (ym_deps empty_class f) (union_class (ym_deps empty_class a) (ym_deps empty_class n))" Teqtr)
				(by taut s t)))
		(theorem F io_first () #"union_class empty_class (ym_new mz u1) = single_class mz"
			(proof
				(u #"union_class empty_class (ym_new mz u1) = ym_new mz u1" ma_union_none)
				(n #"ym_new mz u1 = single_class mz" (at_new_one pZeroNat))
				(ax_mp tru (mEqTrd (La1i u) (La1i n)))))
		(theorem F io_three ((V R W class) (hv #"is_set V") (hr #"is_set R") (hw #"is_set W"))
			#"bytes_cat empty_class mz (bytes_cat (bytes_one V) u1 (ym_two R W)) = adjoin_class (adjoin_class (adjoin_class empty_class (pair mz V)) (pair u1 R)) (pair u2 W)"
			(proof
				(s0 #"seq_of empty_class mz seq_univ" ma_none_seq)
				(o #"seq_of (bytes_one V) (ms mz) seq_univ" (ma_one_seq hv))
				(o1 #"ms mz = u1" (by lia))
				(o2 #"ms mz = u1 → (seq_of (bytes_one V) (ms mz) seq_univ ↔ seq_of (bytes_one V) u1 seq_univ)" (by congr))
				(s1 #"seq_of (bytes_one V) u1 seq_univ" (by taut o o1 o2))
				(s2 #"seq_of (ym_two R W) u2 seq_univ" (ym_two_seq hr hw))
				(a #"bytes_cat (bytes_cat empty_class mz (bytes_one V)) (pAdd mz u1) (ym_two R W) = bytes_cat empty_class mz (bytes_cat (bytes_one V) u1 (ym_two R W))" (ax_mp s2 (ax_mp s1 (ax_mp s0 ym_cat_assoc))))
				(b #"bytes_cat empty_class mz (bytes_one V) = adjoin_class empty_class (pair mz V)" (raw_cat_one pZeroNat hv raw_pairs_none))
				(n #"pAdd mz u1 = u1" (by lia))
				(c #"T. → bytes_cat (bytes_cat empty_class mz (bytes_one V)) (pAdd mz u1) (ym_two R W) = bytes_cat (adjoin_class empty_class (pair mz V)) u1 (ym_two R W)" (by congr))
				(d #"bytes_cat (adjoin_class empty_class (pair mz V)) u1 (ym_two R W) = adjoin_class (adjoin_class (adjoin_class empty_class (pair mz V)) (pair u1 R)) (pair u2 W)" (at_cat_two tu1 (by lia) raw_set2 hr hw (raw_pairs_adjoin raw_set0 hv raw_pairs_none)))
				(ax_mp tru (mEqTrd (opsSym (La1i a)) (mEqTrd c (La1i d))))))
		# --write
		(theorem F io_count () #"linux_amd64_count u1 u1"
			(proof
				(a #"pNat u1" (by lia))
				(b #"¬ paLT u1 u1" (by lia))
				(d #"pNat u1 ∧ ¬ paLT u1 u1 → linux_amd64_count u1 u1" Lid)
				(by taut a b d)))
		(theorem F io_take ((x set)) #"word_below word_mod8 x → ym_take u8 u1 (seq_rep x u1) empty_class empty_class (bytes_one (io_load x))"
			(proof
				(a #"word_below word_mod8 x → seq_of (seq_rep x u1) u1 seq_octets" ma_rep_octets)
				(q #"bytes_seq (seq_rep x u1) u1 ↔ seq_of (seq_rep x u1) u1 seq_octets" seq_bytes)
				(e #"bytes_one (io_load x) = relationClass i1 v1 (word_below u1 i1 ∧ ∃ b (bytes_at (seq_rep x u1) i1 b ∧ v1 = ym_action (ym_label kind_read (ym_octet (pAdd u8 i1)) ord_na b) empty_class empty_class empty_class))" (!! ma_fill_is i1 v1 b tu8))
				(d #"bytes_seq (seq_rep x u1) u1 ∧ bytes_one (io_load x) = relationClass i1 v1 (word_below u1 i1 ∧ ∃ b (bytes_at (seq_rep x u1) i1 b ∧ v1 = ym_action (ym_label kind_read (ym_octet (pAdd u8 i1)) ord_na b) empty_class empty_class empty_class)) → ym_take u8 u1 (seq_rep x u1) empty_class empty_class (bytes_one (io_load x))" Lid)
				(by taut a q e d)))
		(theorem F io_write_deps () #"ym_deps_set empty_class u2 (ym_new (pAdd mz u1) u1) = io_deps"
			(proof
				(m #"pAdd mz u1 = u1" (by lia))
				(c #"T. → ym_new (pAdd mz u1) u1 = ym_new u1 u1" (by congr))
				(n #"ym_new (pAdd mz u1) u1 = single_class u1" (ax_mp tru (mEqTrd c (La1i raw_new_one))))
				(e #"ym_deps_set empty_class u2 (ym_new (pAdd mz u1) u1) = adjoin_class empty_class (pair u2 u1)" (raw_deps_one raw_set2 raw_set1 n raw_pairs_none raw_absent_none))
				e))
		(theorem F io_write_actions ((R class) (x set))
			#"bytes_cat empty_class mz (bytes_cat (bytes_one (io_load x)) u1 (ym_emit mz (raw_sent R x) (union_class empty_class (ym_new mz u1)) empty_class)) = raw_write_actions R x"
			(proof
				(f #"union_class empty_class (ym_new mz u1) = single_class mz" io_first)
				(c #"T. → bytes_cat empty_class mz (bytes_cat (bytes_one (io_load x)) u1 (ym_emit mz (raw_sent R x) (union_class empty_class (ym_new mz u1)) empty_class)) = bytes_cat empty_class mz (bytes_cat (bytes_one (io_load x)) u1 (ym_emit mz (raw_sent R x) (single_class mz) empty_class))" (by congr))
				(d #"bytes_cat empty_class mz (bytes_cat (bytes_one (io_load x)) u1 (ym_emit mz (raw_sent R x) (single_class mz) empty_class)) = raw_write_actions R x" (io_three ym_action_set ym_action_set ym_action_set))
				(ax_mp tru (mEqTrd c (La1i d)))))
		(theorem F io_write_state ((J R class) (v k r y z w q x set))
			#"(((v = u1 ∧ k = u1) ∧ (r = R ∧ y = mz)) ∧ (z = seq_rep x u1 ∧ w = bytes_one (io_load x))) ∧ q = empty_class → ym_state (yb_set (raw_word_names u8) u2 (pr (yb_bv u40) r)) (ym_deps_set empty_class u2 (ym_new (pAdd mz k) u1)) empty_class mz (bytes_cat empty_class mz (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v z r) (union_class q (ym_new mz k)) empty_class))) (pAdd mz (pAdd k u2)) J = ym_state (raw_update_names R) io_deps empty_class mz (raw_write_actions R x) (Tb1 u1) J"
			(proof
				(c #"(((v = u1 ∧ k = u1) ∧ (r = R ∧ y = mz)) ∧ (z = seq_rep x u1 ∧ w = bytes_one (io_load x))) ∧ q = empty_class → ym_state (yb_set (raw_word_names u8) u2 (pr (yb_bv u40) r)) (ym_deps_set empty_class u2 (ym_new (pAdd mz k) u1)) empty_class mz (bytes_cat empty_class mz (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v z r) (union_class q (ym_new mz k)) empty_class))) (pAdd mz (pAdd k u2)) J = ym_state (yb_set (raw_word_names u8) u2 (pr (yb_bv u40) R)) (ym_deps_set empty_class u2 (ym_new (pAdd mz u1) u1)) empty_class mz (bytes_cat empty_class mz (bytes_cat (bytes_one (io_load x)) u1 (ym_emit mz (linux_amd64_writeEvent u1 (seq_rep x u1) R) (union_class empty_class (ym_new mz u1)) empty_class))) (pAdd mz (pAdd u1 u2)) J" (by congr))
				(e1 #"yb_set (raw_word_names u8) u2 (pr (yb_bv u40) R) = raw_update_names R" at_names_new)
				(e2 #"ym_deps_set empty_class u2 (ym_new (pAdd mz u1) u1) = io_deps" io_write_deps)
				(e3 #"bytes_cat empty_class mz (bytes_cat (bytes_one (io_load x)) u1 (ym_emit mz (linux_amd64_writeEvent u1 (seq_rep x u1) R) (union_class empty_class (ym_new mz u1)) empty_class)) = raw_write_actions R x" io_write_actions)
				(e4 #"pAdd mz (pAdd u1 u2) = Tb1 u1" (by lia))
				(s #"T. → ym_state (yb_set (raw_word_names u8) u2 (pr (yb_bv u40) R)) (ym_deps_set empty_class u2 (ym_new (pAdd mz u1) u1)) empty_class mz (bytes_cat empty_class mz (bytes_cat (bytes_one (io_load x)) u1 (ym_emit mz (linux_amd64_writeEvent u1 (seq_rep x u1) R) (union_class empty_class (ym_new mz u1)) empty_class))) (pAdd mz (pAdd u1 u2)) J = ym_state (raw_update_names R) io_deps empty_class mz (raw_write_actions R x) (Tb1 u1) J" (by congr))
				(mEqTrd c (La1i (ax_mp tru s)))))
		(theorem F io_writes0 ((M J R class) (f a n v p k r y z w q h x u set))
			#"f = u1 → a = mz → n = u1 → v = u1 → p = u8 → k = u1 → r = R → y = mz → z = seq_rep x u1 → w = bytes_one (io_load x) → q = empty_class → h = empty_class → u = ym_state (raw_update_names R) io_deps empty_class mz (raw_write_actions R x) (Tb1 u1) J → (word_below word_mod8 x ∧ value_defined M u8) ∧ (linux_amd64_count u1 R ∨ linux_amd64_error R) → ym_write_step M (raw_word_names u8) empty_class empty_class mz empty_class mz u2 (linux_amd64_write u1 mz u1) J u"
			(proof
				(o #"(f = u1 ∧ a = mz) ∧ n = u1 → linux_amd64_write f a n = linux_amd64_write u1 mz u1" (by congr))
				(o1 #"linux_amd64_write f a n = linux_amd64_write u1 mz u1 → linux_amd64_write u1 mz u1 = linux_amd64_write f a n" Teqcom)
				(vf #"f = u1 ∧ v = u1 → (yb_at (raw_word_names u8) f (yb_bv u40) v ↔ yb_at (raw_word_names u8) u1 (yb_bv u40) u1)" (by congr))
				(va #"a = mz ∧ p = u8 → (yb_at (raw_word_names u8) a (yb_bv u40) p ↔ yb_at (raw_word_names u8) mz (yb_bv u40) u8)" (by congr))
				(vn #"n = u1 ∧ k = u1 → (yb_at (raw_word_names u8) n (yb_bv u40) k ↔ yb_at (raw_word_names u8) u1 (yb_bv u40) u1)" (by congr))
				(v0 #"yb_at (raw_word_names u8) mz (yb_bv u40) u8" rg_word_address)
				(v1 #"yb_at (raw_word_names u8) u1 (yb_bv u40) u1" rg_word_value)
				(l #"p = u8 ∧ k = u1 → (paLT word_mod64 (pAdd p k) ↔ paLT word_mod64 (pAdd u8 u1))" (by congr))
				(l1 #"¬ paLT word_mod64 (pAdd u8 u1)" (by lia))
				(m #"p = u8 ∧ k = u1 → (ym_mapped M p k ↔ ym_mapped M u8 u1)" (by congr))
				(m1 #"value_defined M u8 → ym_mapped M u8 u1" raw_mapped)
				(g #"y = mz → (ym_running y ↔ ym_running mz)" (by congr))
				(g1 #"ym_running mz" io_runs_none)
				(c #"k = u1 ∧ r = R → (linux_amd64_count k r ↔ linux_amd64_count u1 R)" (by congr))
				(c1 #"r = R → (linux_amd64_error r ↔ linux_amd64_error R)" (by congr))
				(h1 #"h = empty_class → q = empty_class → h = q" (exp (mEqTrd anl (opsSym anr))))
				(h2 #"h = empty_class → h = ym_deps empty_class f" io_no_dep)
				(d #"q = empty_class → q = union_class (ym_deps empty_class f) (union_class (ym_deps empty_class a) (ym_deps empty_class n))" io_no_deps)
				(t #"((p = u8 ∧ k = u1) ∧ (z = seq_rep x u1 ∧ h = empty_class)) ∧ w = bytes_one (io_load x) → (ym_take p k z h empty_class w ↔ ym_take u8 u1 (seq_rep x u1) empty_class empty_class (bytes_one (io_load x)))" (by congr))
				(t1 #"word_below word_mod8 x → ym_take u8 u1 (seq_rep x u1) empty_class empty_class (bytes_one (io_load x))" io_take)
				(s #"(((v = u1 ∧ k = u1) ∧ (r = R ∧ y = mz)) ∧ (z = seq_rep x u1 ∧ w = bytes_one (io_load x))) ∧ q = empty_class → ym_state (yb_set (raw_word_names u8) u2 (pr (yb_bv u40) r)) (ym_deps_set empty_class u2 (ym_new (pAdd mz k) u1)) empty_class mz (bytes_cat empty_class mz (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v z r) (union_class q (ym_new mz k)) empty_class))) (pAdd mz (pAdd k u2)) J = ym_state (raw_update_names R) io_deps empty_class mz (raw_write_actions R x) (Tb1 u1) J" io_write_state)
				(s1 #"u = ym_state (raw_update_names R) io_deps empty_class mz (raw_write_actions R x) (Tb1 u1) J → ym_state (yb_set (raw_word_names u8) u2 (pr (yb_bv u40) r)) (ym_deps_set empty_class u2 (ym_new (pAdd mz k) u1)) empty_class mz (bytes_cat empty_class mz (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v z r) (union_class q (ym_new mz k)) empty_class))) (pAdd mz (pAdd k u2)) J = ym_state (raw_update_names R) io_deps empty_class mz (raw_write_actions R x) (Tb1 u1) J → u = ym_state (yb_set (raw_word_names u8) u2 (pr (yb_bv u40) r)) (ym_deps_set empty_class u2 (ym_new (pAdd mz k) u1)) empty_class mz (bytes_cat empty_class mz (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v z r) (union_class q (ym_new mz k)) empty_class))) (pAdd mz (pAdd k u2)) J" (exp (mEqTrd anl (opsSym anr))))
				(k0 #"((((f = u1 ∧ a = mz) ∧ (n = u1 ∧ v = u1)) ∧ (p = u8 ∧ k = u1)) ∧ (((r = R ∧ y = mz) ∧ (z = seq_rep x u1 ∧ w = bytes_one (io_load x))) ∧ (q = empty_class ∧ h = empty_class))) ∧ (u = ym_state (raw_update_names R) io_deps empty_class mz (raw_write_actions R x) (Tb1 u1) J ∧ ((word_below word_mod8 x ∧ value_defined M u8) ∧ (linux_amd64_count u1 R ∨ linux_amd64_error R))) → (ym_running y ∧ ((linux_amd64_count k r ∧ h = q) ∨ (linux_amd64_error r ∧ h = ym_deps empty_class f))) ∧ q = union_class (ym_deps empty_class f) (union_class (ym_deps empty_class a) (ym_deps empty_class n)) ∧ ym_take p k z h empty_class w ∧ u = ym_state (yb_set (raw_word_names u8) u2 (pr (yb_bv u40) r)) (ym_deps_set empty_class u2 (ym_new (pAdd mz k) u1)) empty_class mz (bytes_cat empty_class mz (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v z r) (union_class q (ym_new mz k)) empty_class))) (pAdd mz (pAdd k u2)) J" (by taut g g1 c c1 h1 h2 d t t1 s s1))
				(k1 #"((((f = u1 ∧ a = mz) ∧ (n = u1 ∧ v = u1)) ∧ (p = u8 ∧ k = u1)) ∧ (((r = R ∧ y = mz) ∧ (z = seq_rep x u1 ∧ w = bytes_one (io_load x))) ∧ (q = empty_class ∧ h = empty_class))) ∧ (u = ym_state (raw_update_names R) io_deps empty_class mz (raw_write_actions R x) (Tb1 u1) J ∧ ((word_below word_mod8 x ∧ value_defined M u8) ∧ (linux_amd64_count u1 R ∨ linux_amd64_error R))) → ∃ r1 ∃ y1 ∃ z1 ∃ w1 ∃ q1 ∃ h3 ((ym_running y1 ∧ ((linux_amd64_count k r1 ∧ h3 = q1) ∨ (linux_amd64_error r1 ∧ h3 = ym_deps empty_class f))) ∧ q1 = union_class (ym_deps empty_class f) (union_class (ym_deps empty_class a) (ym_deps empty_class n)) ∧ ym_take p k z1 h3 empty_class w1 ∧ u = ym_state (yb_set (raw_word_names u8) u2 (pr (yb_bv u40) r1)) (ym_deps_set empty_class u2 (ym_new (pAdd mz k) u1)) empty_class mz (bytes_cat empty_class mz (bytes_cat w1 k (ym_emit y1 (linux_amd64_writeEvent v z1 r1) (union_class q1 (ym_new mz k)) empty_class))) (pAdd mz (pAdd k u2)) J)" (by exi k0 r y z w q h))
				(k2 #"((((f = u1 ∧ a = mz) ∧ (n = u1 ∧ v = u1)) ∧ (p = u8 ∧ k = u1)) ∧ (((r = R ∧ y = mz) ∧ (z = seq_rep x u1 ∧ w = bytes_one (io_load x))) ∧ (q = empty_class ∧ h = empty_class))) ∧ (u = ym_state (raw_update_names R) io_deps empty_class mz (raw_write_actions R x) (Tb1 u1) J ∧ ((word_below word_mod8 x ∧ value_defined M u8) ∧ (linux_amd64_count u1 R ∨ linux_amd64_error R))) → (linux_amd64_write u1 mz u1 = linux_amd64_write f a n ∧ yb_at (raw_word_names u8) f (yb_bv u40) v ∧ yb_at (raw_word_names u8) a (yb_bv u40) p ∧ yb_at (raw_word_names u8) n (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k) ∧ ∃ r1 ∃ y1 ∃ z1 ∃ w1 ∃ q1 ∃ h3 ((ym_running y1 ∧ ((linux_amd64_count k r1 ∧ h3 = q1) ∨ (linux_amd64_error r1 ∧ h3 = ym_deps empty_class f))) ∧ q1 = union_class (ym_deps empty_class f) (union_class (ym_deps empty_class a) (ym_deps empty_class n)) ∧ ym_take p k z1 h3 empty_class w1 ∧ u = ym_state (yb_set (raw_word_names u8) u2 (pr (yb_bv u40) r1)) (ym_deps_set empty_class u2 (ym_new (pAdd mz k) u1)) empty_class mz (bytes_cat empty_class mz (bytes_cat w1 k (ym_emit y1 (linux_amd64_writeEvent v z1 r1) (union_class q1 (ym_new mz k)) empty_class))) (pAdd mz (pAdd k u2)) J)" (by taut o o1 vf va vn v0 v1 l l1 m m1 k1))
				(e #"((((f = u1 ∧ a = mz) ∧ (n = u1 ∧ v = u1)) ∧ (p = u8 ∧ k = u1)) ∧ (((r = R ∧ y = mz) ∧ (z = seq_rep x u1 ∧ w = bytes_one (io_load x))) ∧ (q = empty_class ∧ h = empty_class))) ∧ (u = ym_state (raw_update_names R) io_deps empty_class mz (raw_write_actions R x) (Tb1 u1) J ∧ ((word_below word_mod8 x ∧ value_defined M u8) ∧ (linux_amd64_count u1 R ∨ linux_amd64_error R))) → ym_write_step M (raw_word_names u8) empty_class empty_class mz empty_class mz u2 (linux_amd64_write u1 mz u1) J u" (by exi k2 f a n v p k))
				(by taut e)))
		(theorem F io_writes ((M J R class) (x u set) (hr #"is_set R"))
			#"u = ym_state (raw_update_names R) io_deps empty_class mz (raw_write_actions R x) (Tb1 u1) J → (word_below word_mod8 x ∧ value_defined M u8) ∧ (linux_amd64_count u1 R ∨ linux_amd64_error R) → ym_write_step M (raw_word_names u8) empty_class empty_class mz empty_class mz u2 (linux_amd64_write u1 mz u1) J u"
			(put-sets '((f . raw_set1) (a . raw_set0) (n . raw_set1) (v . raw_set1) (p . raw_set8) (k . raw_set1) (r . hr) (y . raw_set0) (z . ma_rep_set) (w . (raw_one_set ym_action_set)) (q . empty_is_set) (h . empty_is_set)) 'io_writes0))
		(theorem F io_at_write ((P L M B J R class) (x set) (hr #"is_set R") (hj #"is_set J"))
			#"raw_here P L M B (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_let u2 (linux_amd64_write u1 mz u1) J) → (word_below word_mod8 x ∧ value_defined M u8) ∧ (linux_amd64_count u1 R ∨ linux_amd64_error R) → raw_here P L M B (raw_update_names R) io_deps empty_class mz (raw_write_actions R x) (Tb1 u1) J"
			(proof
				(m #"u = ym_state (raw_update_names R) io_deps empty_class mz (raw_write_actions R x) (Tb1 u1) J → (word_below word_mod8 x ∧ value_defined M u8) ∧ (linux_amd64_count u1 R ∨ linux_amd64_error R) → ym_write_step M (raw_word_names u8) empty_class empty_class mz empty_class mz u2 (linux_amd64_write u1 mz u1) J u" (io_writes hr))
				(c #"ym_lets P L M (raw_word_names u8) empty_class empty_class mz empty_class mz u2 (linux_amd64_write u1 mz u1) J u → raw_case P L M (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_let u2 (linux_amd64_write u1 mz u1) J) u" (raw_case_lets raw_set2 raw_pr_set hj))
				(h #"u = ym_state (raw_update_names R) io_deps empty_class mz (raw_write_actions R x) (Tb1 u1) J → (word_below word_mod8 x ∧ value_defined M u8) ∧ (linux_amd64_count u1 R ∨ linux_amd64_error R) → raw_case P L M (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_let u2 (linux_amd64_write u1 mz u1) J) u" (by taut m c (ym_lets P L M (raw_word_names u8) empty_class empty_class mz empty_class mz u2 (linux_amd64_write u1 mz u1) J u)))
				(!! raw_here_next u rg_word_names_set empty_is_set empty_is_set raw_set0 empty_is_set raw_set0 raw_pr_set h)))
		# --exit
		(theorem F io_bits_zero () #"yb_bits u40 mz" (word64-bits 0))
		(theorem F io_deps_set () #"is_set io_deps" (proof (a #"is_set (adjoin_class empty_class (pair u2 u1))" (ax_mp empty_is_set ym_adjoin_set)) a))
		(theorem F io_deps_pairs () #"raw_pairs io_deps" (proof (a #"raw_pairs (adjoin_class empty_class (pair u2 u1))" (raw_pairs_adjoin raw_set2 raw_set1 raw_pairs_none)) a))
		(theorem F io_deps_new () #"raw_absent io_deps (Tb1 u1)" (proof (a #"raw_absent (adjoin_class empty_class (pair u2 u1)) (Tb1 u1)" (raw_absent_adjoin raw_absent_none raw_ne23)) a))
		(theorem F io_deps_zero () #"ym_deps io_deps (Tb1 u1) = empty_class"
			(proof (n #"¬ Tb1 u1 = u2" (by lia)) (a #"ym_deps (adjoin_class empty_class (pair u2 u1)) (Tb1 u1) = empty_class" (at_deps_other raw_set2 raw_set1 raw_set3 n)) a))
		(theorem F io_exit_names_set () #"is_set raw_exit_names" (proof (a #"is_set (adjoin_class (raw_update_names u1) (pair (Tb1 u1) (pr (yb_bv u40) mz)))" (ax_mp at_2nd_gs ym_adjoin_set)) a))
		(theorem F io_exit_zero () #"yb_at raw_exit_names (Tb1 u1) (yb_bv u40) mz" (proof (a #"pr (Tb1 u1) (pr (yb_bv u40) mz) ∈ adjoin_class (raw_update_names u1) (pair (Tb1 u1) (pr (yb_bv u40) mz))" (raw_last ym_pair_set)) a))
		(theorem F io_wrote_set ((x set)) #"is_set (raw_write_actions u1 x)"
			(proof (a #"is_set (adjoin_class (adjoin_class (adjoin_class empty_class (pair mz (io_load x))) (pair u1 (io_see mz))) (pair u2 (io_put (raw_sent u1 x) mz (single_class mz))))" (ax_mp (ax_mp (ax_mp empty_is_set ym_adjoin_set) ym_adjoin_set) ym_adjoin_set)) a))
		(theorem F io_wrote_pairs ((x set)) #"raw_pairs (raw_write_actions u1 x)"
			(proof (a #"raw_pairs (adjoin_class (adjoin_class (adjoin_class empty_class (pair mz (io_load x))) (pair u1 (io_see mz))) (pair u2 (io_put (raw_sent u1 x) mz (single_class mz))))" (raw_pairs_adjoin raw_set2 ym_action_set (raw_pairs_adjoin raw_set1 ym_action_set (raw_pairs_adjoin raw_set0 ym_action_set raw_pairs_none)))) a))
		(theorem F io_at_zero ((P L M B class) (x set))
			#"raw_here P L M B (raw_update_names u1) io_deps empty_class mz (raw_write_actions u1 x) (Tb1 u1) (yb_let (Tb1 u1) (yb_const u40 mz) (linux_amd64_exit (Tb1 u1))) → raw_here P L M B raw_exit_names io_deps empty_class mz (raw_write_actions u1 x) (Tb1 u1) (linux_amd64_exit (Tb1 u1))"
			(proof
				(e1 #"yb_set (raw_update_names u1) (Tb1 u1) (pr (yb_bv u40) mz) = raw_exit_names" (raw_set_new raw_set3 raw_pr_set at_2nd_gp at_2nd_ga))
				(e2 #"ym_deps_set io_deps (Tb1 u1) empty_class = io_deps" (raw_deps_none io_deps_pairs io_deps_new))
				(p #"ym_pure P L (yb_const u40 mz) (raw_update_names u1) io_deps (pr (yb_bv u40) mz) empty_class" (ax_mp io_bits_zero (raw_const raw_set40 raw_set0)))
				(raw_here_pure at_2nd_gs io_deps_set empty_is_set raw_set0 io_wrote_set raw_set3 raw_set3 raw_pr_set raw_pr_set raw_pr_set empty_is_set e1 e2 p)))
		(theorem F io_exit_all ((x set))
			#"bytes_cat (raw_write_actions u1 x) (Tb1 u1) (ym_emit (pr (raw_sent u1 x) mz) (linux_amd64_exitEvent mz) empty_class empty_class) = raw_exit_actions x"
			(proof
				(a #"bytes_cat (raw_write_actions u1 x) (Tb1 u1) (ym_two (io_see (pr (raw_sent u1 x) mz)) (io_put (linux_amd64_exitEvent mz) (pr (raw_sent u1 x) mz) empty_class)) = adjoin_class (adjoin_class (raw_write_actions u1 x) (pair (Tb1 u1) (io_see (pr (raw_sent u1 x) mz)))) (pair u4 (io_put (linux_amd64_exitEvent mz) (pr (raw_sent u1 x) mz) empty_class))" (at_cat_two (gd1 tu1) (by lia) raw_set4 ym_action_set ym_action_set io_wrote_pairs))
				a))
		(theorem F io_exits0 ((c v y x u set))
			#"c = Tb1 u1 → v = mz → y = pr (raw_sent u1 x) mz → u = ym_state raw_exit_names io_deps empty_class mz (raw_exit_actions x) (Tb1 u2) mz → ym_exit_step raw_exit_names io_deps empty_class mz (raw_write_actions u1 x) (Tb1 u1) (linux_amd64_exit (Tb1 u1)) u"
			(proof
				(o #"c = Tb1 u1 → linux_amd64_exit c = linux_amd64_exit (Tb1 u1)" (by congr))
				(o1 #"linux_amd64_exit c = linux_amd64_exit (Tb1 u1) → linux_amd64_exit (Tb1 u1) = linux_amd64_exit c" Teqcom)
				(a #"c = Tb1 u1 ∧ v = mz → (yb_at raw_exit_names c (yb_bv u40) v ↔ yb_at raw_exit_names (Tb1 u1) (yb_bv u40) mz)" (by congr))
				(a1 #"yb_at raw_exit_names (Tb1 u1) (yb_bv u40) mz" io_exit_zero)
				(g #"y = pr (raw_sent u1 x) mz → (ym_running y ↔ ym_running (pr (raw_sent u1 x) mz))" (by congr))
				(g1 #"ym_running (pr (raw_sent u1 x) mz)" io_runs_sent)
				(s #"(c = Tb1 u1 ∧ v = mz) ∧ y = pr (raw_sent u1 x) mz → ym_state raw_exit_names io_deps empty_class mz (bytes_cat (raw_write_actions u1 x) (Tb1 u1) (ym_emit y (linux_amd64_exitEvent v) (ym_deps io_deps c) empty_class)) (pAdd (Tb1 u1) u2) mz = ym_state raw_exit_names io_deps empty_class mz (bytes_cat (raw_write_actions u1 x) (Tb1 u1) (ym_emit (pr (raw_sent u1 x) mz) (linux_amd64_exitEvent mz) (ym_deps io_deps (Tb1 u1)) empty_class)) (pAdd (Tb1 u1) u2) mz" (by congr))
				(e1 #"ym_deps io_deps (Tb1 u1) = empty_class" io_deps_zero)
				(e2 #"T. → bytes_cat (raw_write_actions u1 x) (Tb1 u1) (ym_emit (pr (raw_sent u1 x) mz) (linux_amd64_exitEvent mz) (ym_deps io_deps (Tb1 u1)) empty_class) = bytes_cat (raw_write_actions u1 x) (Tb1 u1) (ym_emit (pr (raw_sent u1 x) mz) (linux_amd64_exitEvent mz) empty_class empty_class)" (by congr))
				(e3 #"bytes_cat (raw_write_actions u1 x) (Tb1 u1) (ym_emit (pr (raw_sent u1 x) mz) (linux_amd64_exitEvent mz) (ym_deps io_deps (Tb1 u1)) empty_class) = raw_exit_actions x" (ax_mp tru (mEqTrd e2 (La1i io_exit_all))))
				(e4 #"pAdd (Tb1 u1) u2 = Tb1 u2" (by lia))
				(s1 #"T. → ym_state raw_exit_names io_deps empty_class mz (bytes_cat (raw_write_actions u1 x) (Tb1 u1) (ym_emit (pr (raw_sent u1 x) mz) (linux_amd64_exitEvent mz) (ym_deps io_deps (Tb1 u1)) empty_class)) (pAdd (Tb1 u1) u2) mz = ym_state raw_exit_names io_deps empty_class mz (raw_exit_actions x) (Tb1 u2) mz" (by congr))
				(s2 #"(c = Tb1 u1 ∧ v = mz) ∧ y = pr (raw_sent u1 x) mz → ym_state raw_exit_names io_deps empty_class mz (bytes_cat (raw_write_actions u1 x) (Tb1 u1) (ym_emit y (linux_amd64_exitEvent v) (ym_deps io_deps c) empty_class)) (pAdd (Tb1 u1) u2) mz = ym_state raw_exit_names io_deps empty_class mz (raw_exit_actions x) (Tb1 u2) mz" (mEqTrd s (La1i (ax_mp tru s1))))
				(t #"u = ym_state raw_exit_names io_deps empty_class mz (raw_exit_actions x) (Tb1 u2) mz → ym_state raw_exit_names io_deps empty_class mz (bytes_cat (raw_write_actions u1 x) (Tb1 u1) (ym_emit y (linux_amd64_exitEvent v) (ym_deps io_deps c) empty_class)) (pAdd (Tb1 u1) u2) mz = ym_state raw_exit_names io_deps empty_class mz (raw_exit_actions x) (Tb1 u2) mz → u = ym_state raw_exit_names io_deps empty_class mz (bytes_cat (raw_write_actions u1 x) (Tb1 u1) (ym_emit y (linux_amd64_exitEvent v) (ym_deps io_deps c) empty_class)) (pAdd (Tb1 u1) u2) mz" (exp (mEqTrd anl (opsSym anr))))
				(k #"((c = Tb1 u1 ∧ v = mz) ∧ y = pr (raw_sent u1 x) mz) ∧ u = ym_state raw_exit_names io_deps empty_class mz (raw_exit_actions x) (Tb1 u2) mz → (linux_amd64_exit (Tb1 u1) = linux_amd64_exit c ∧ yb_at raw_exit_names c (yb_bv u40) v) ∧ ym_running y ∧ u = ym_state raw_exit_names io_deps empty_class mz (bytes_cat (raw_write_actions u1 x) (Tb1 u1) (ym_emit y (linux_amd64_exitEvent v) (ym_deps io_deps c) empty_class)) (pAdd (Tb1 u1) u2) mz" (by taut o o1 a a1 g g1 s2 t))
				(e #"((c = Tb1 u1 ∧ v = mz) ∧ y = pr (raw_sent u1 x) mz) ∧ u = ym_state raw_exit_names io_deps empty_class mz (raw_exit_actions x) (Tb1 u2) mz → ym_exit_step raw_exit_names io_deps empty_class mz (raw_write_actions u1 x) (Tb1 u1) (linux_amd64_exit (Tb1 u1)) u" (by exi k c v y))
				(by taut e)))
		(theorem F io_exits ((x u set))
			#"u = ym_state raw_exit_names io_deps empty_class mz (raw_exit_actions x) (Tb1 u2) mz → ym_exit_step raw_exit_names io_deps empty_class mz (raw_write_actions u1 x) (Tb1 u1) (linux_amd64_exit (Tb1 u1)) u"
			(put-sets '((c . raw_set3) (v . raw_set0) (y . raw_pr_set)) 'io_exits0))
		(theorem F pub raw_exit_ends ((P L M B class) (x set) (bound s set))
			#"word_below word_mod8 x → pr B (pr mz raw_exit_block) ∈ P ∧ value_defined M u8 → ∃ s (s = ym_state raw_exit_names (adjoin_class empty_class (pair u2 u1)) empty_class mz (raw_exit_actions x) (Tb1 u2) mz ∧ ym_at P L M B s)"
			(proof
				(a0 #"pr B (pr mz (yb_let mz (yb_const u40 u8) (yb_let u1 (yb_const u40 u1) (yb_let u2 (linux_amd64_write u1 mz u1) (yb_let (Tb1 u1) (yb_const u40 mz) (linux_amd64_exit (Tb1 u1))))))) ∈ P → raw_here P L M B (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_let u2 (linux_amd64_write u1 mz u1) (yb_let (Tb1 u1) (yb_const u40 mz) (linux_amd64_exit (Tb1 u1))))" (rg_at_names raw_pr_set raw_set8 raw_bits_address))
				(a #"pr B (pr mz raw_exit_block) ∈ P → raw_here P L M B (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_let u2 (linux_amd64_write u1 mz u1) (yb_let (Tb1 u1) (yb_const u40 mz) (linux_amd64_exit (Tb1 u1))))" a0)
				(b #"raw_here P L M B (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_let u2 (linux_amd64_write u1 mz u1) (yb_let (Tb1 u1) (yb_const u40 mz) (linux_amd64_exit (Tb1 u1)))) → (word_below word_mod8 x ∧ value_defined M u8) ∧ (linux_amd64_count u1 u1 ∨ linux_amd64_error u1) → raw_here P L M B (raw_update_names u1) io_deps empty_class mz (raw_write_actions u1 x) (Tb1 u1) (yb_let (Tb1 u1) (yb_const u40 mz) (linux_amd64_exit (Tb1 u1)))" (io_at_write raw_set1 raw_pr_set))
				(n #"linux_amd64_count u1 u1" io_count)
				(c #"raw_here P L M B (raw_update_names u1) io_deps empty_class mz (raw_write_actions u1 x) (Tb1 u1) (yb_let (Tb1 u1) (yb_const u40 mz) (linux_amd64_exit (Tb1 u1))) → raw_here P L M B raw_exit_names io_deps empty_class mz (raw_write_actions u1 x) (Tb1 u1) (linux_amd64_exit (Tb1 u1))" io_at_zero)
				(e #"u = ym_state raw_exit_names io_deps empty_class mz (raw_exit_actions x) (Tb1 u2) mz → ym_exit_step raw_exit_names io_deps empty_class mz (raw_write_actions u1 x) (Tb1 u1) (linux_amd64_exit (Tb1 u1)) u" io_exits)
				(f #"ym_exit_step raw_exit_names io_deps empty_class mz (raw_write_actions u1 x) (Tb1 u1) (linux_amd64_exit (Tb1 u1)) u → raw_case P L M raw_exit_names io_deps empty_class mz (raw_write_actions u1 x) (Tb1 u1) (linux_amd64_exit (Tb1 u1)) u" raw_case_exit)
				(h #"u = ym_state raw_exit_names io_deps empty_class mz (raw_exit_actions x) (Tb1 u2) mz → T. → raw_case P L M raw_exit_names io_deps empty_class mz (raw_write_actions u1 x) (Tb1 u1) (linux_amd64_exit (Tb1 u1)) u" (by taut e f))
				(d #"raw_here P L M B raw_exit_names io_deps empty_class mz (raw_write_actions u1 x) (Tb1 u1) (linux_amd64_exit (Tb1 u1)) → T. → raw_here P L M B raw_exit_names io_deps empty_class mz (raw_exit_actions x) (Tb1 u2) mz" (!! raw_here_next u io_exit_names_set io_deps_set empty_is_set raw_set0 io_wrote_set raw_set3 raw_pr_set h))
				(z #"raw_here P L M B raw_exit_names io_deps empty_class mz (raw_exit_actions x) (Tb1 u2) mz → ∃ s (s = ym_state raw_exit_names (adjoin_class empty_class (pair u2 u1)) empty_class mz (raw_exit_actions x) (Tb1 u2) mz ∧ ym_at P L M B s)" Lid)
				(by taut a b n c d z)))
		(def F pub raw_write_block () class #"raw_update_block u8 (yb_let u2 (linux_amd64_write u1 mz u1) mz)")
		(theorem F pub raw_write_fails ((P L M B class) (x r set) (bound s set))
			#"word_below word_mod8 x ∧ linux_amd64_error r → pr B (pr mz raw_write_block) ∈ P ∧ value_defined M u8 → ∃ s (s = ym_state (raw_update_names r) (adjoin_class empty_class (pair u2 u1)) empty_class mz (raw_write_actions r x) (Tb1 u1) mz ∧ ym_at P L M B s)"
			(proof
				(a0 #"pr B (pr mz (yb_let mz (yb_const u40 u8) (yb_let u1 (yb_const u40 u1) (yb_let u2 (linux_amd64_write u1 mz u1) mz)))) ∈ P → raw_here P L M B (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_let u2 (linux_amd64_write u1 mz u1) mz)" (rg_at_names raw_pr_set raw_set8 raw_bits_address))
				(a #"pr B (pr mz raw_write_block) ∈ P → raw_here P L M B (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_let u2 (linux_amd64_write u1 mz u1) mz)" a0)
				(b #"raw_here P L M B (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_let u2 (linux_amd64_write u1 mz u1) mz) → (word_below word_mod8 x ∧ value_defined M u8) ∧ (linux_amd64_count u1 r ∨ linux_amd64_error r) → raw_here P L M B (raw_update_names r) io_deps empty_class mz (raw_write_actions r x) (Tb1 u1) mz" (io_at_write set_is_set raw_set0))
				(z #"raw_here P L M B (raw_update_names r) io_deps empty_class mz (raw_write_actions r x) (Tb1 u1) mz → ∃ s (s = ym_state (raw_update_names r) (adjoin_class empty_class (pair u2 u1)) empty_class mz (raw_write_actions r x) (Tb1 u1) mz ∧ ym_at P L M B s)" Lid)
				(by taut a b z)))
		# --read
		(def F pub raw_read_block () class
			#"raw_update_block u8 (yb_let u2 (yb_const u40 mz) (yb_let (Tb1 u1) (linux_amd64_read u2 mz u1) mz))")
		(def F pub raw_read_end ((R D X class)) class
			#"ym_state (adjoin_class (raw_update_names mz) (pair (Tb1 u1) (pr (yb_bv u40) R))) (adjoin_class empty_class (pair (Tb1 u1) mz)) empty_class mz (adjoin_class (adjoin_class (adjoin_class empty_class (pair mz (ym_action (ym_label_ex kind_read ym_io ord_rlx mz) empty_class empty_class empty_class))) (pair u1 (ym_action (ym_label_ex kind_write ym_io ord_rlx (pr (linux_amd64_readEvent mz u1 R D) mz)) empty_class empty_class empty_class))) (pair u2 (ym_action (ym_label kind_write (ym_octet u8) ord_na X) empty_class (single_class mz) empty_class))) (Tb1 u1) mz")
		(theorem F io_slice_at ((Z K class) (i b set)) #"bytes_at (bytes_slice Z mz K) i b ↔ word_below K i ∧ bytes_at Z i b"
			(proof
				(p #"bytes_at (bytes_slice Z mz K) i b ↔ pair i b ∈ relationClass i1 b1 (word_below K i1 ∧ ∃ j (pAdd mz i1 = j ∧ bytes_at Z j b1))" raw_at_pair)
				(c #"i1 = i ∧ b1 = b → ((word_below K i1 ∧ ∃ j (pAdd mz i1 = j ∧ bytes_at Z j b1)) ↔ (word_below K i ∧ ∃ j (pAdd mz i = j ∧ bytes_at Z j b)))" (by subst))
				(l #"pair i b ∈ relationClass i1 b1 (word_below K i1 ∧ ∃ j (pAdd mz i1 = j ∧ bytes_at Z j b1)) ↔ (word_below K i ∧ ∃ j (pAdd mz i = j ∧ bytes_at Z j b))" (!! ym_rel_class i1 b1 c))
				(w #"word_below K i → finiteNat i ∧ paLT i K" Lid)
				(n #"finiteNat i → pNat i" indNatCv)
				(z #"pNat i → pAdd mz i = i" (Dadd01 Lid))
				(f0 #"pAdd mz i = j → pAdd mz i = i → j = i" Teqtr3)
				(f1 #"j = i → (bytes_at Z j b ↔ bytes_at Z i b)" (by subst))
				(f #"word_below K i → (pAdd mz i = j ∧ bytes_at Z j b → bytes_at Z i b)" (by taut w n z f0 f1))
				(f2 #"word_below K i → (∃ j (pAdd mz i = j ∧ bytes_at Z j b) → bytes_at Z i b)" (!! opsElim j f))
				(g #"word_below K i ∧ bytes_at Z i b → pAdd mz i = i ∧ bytes_at Z i b" (by taut w n z))
				(g2 #"word_below K i ∧ bytes_at Z i b → ∃ j (pAdd mz i = j ∧ bytes_at Z j b)" (by exi g i))
				(by taut p l f2 g2)))
		(theorem F io_slice_all ((Z K V class)) #"pNat K → seq_of Z K V → bytes_slice Z mz K = Z"
			(proof
				(s #"seq_of Z K V → pNat mz → pNat K → (pAdd mz K = K ∨ paLT (pAdd mz K) K) → seq_of (bytes_slice Z mz K) K V" seq_sliceSeq)
				(z #"pNat K → pAdd mz K = K" (Dadd01 Lid))
				(n #"pNat mz" pZeroNat)
				(w #"seq_of Z K V → bytes_at Z i b → word_below K i ∧ b ∈_class V" seq_bound)
				(a #"bytes_at (bytes_slice Z mz K) i b ↔ word_below K i ∧ bytes_at Z i b" io_slice_at)
				(e #"seq_of Z K V → (bytes_at (bytes_slice Z mz K) i b ↔ bytes_at Z i b)" (by taut w a))
				(q #"seq_of Z K V → ∀ i ∀ b (bytes_at (bytes_slice Z mz K) i b ↔ bytes_at Z i b)" (!! iald i (!! iald b e)))
				(x #"seq_of (bytes_slice Z mz K) K V → seq_of Z K V → ∀ i ∀ b (bytes_at (bytes_slice Z mz K) i b ↔ bytes_at Z i b) → bytes_slice Z mz K = Z" seq_ext)
				(by taut s z n q x)))
		(theorem F pub raw_read_all ((Z K class)) #"pNat K → bytes_seq Z K → bytes_slice Z mz K = Z"
			(proof
				(s #"pNat K → seq_of Z K seq_octets → bytes_slice Z mz K = Z" io_slice_all)
				(o #"bytes_seq Z K ↔ seq_of Z K seq_octets" seq_bytes)
				(by taut s o)))
		(theorem F io_rep ((x set)) #"seq_of (seq_rep x u1) u1 seq_univ"
			(proof
				(n #"pNat u1" (by lia))
				(o #"pNat u1 → x ∈_class seq_univ → seq_of (seq_rep x u1) u1 seq_univ" seq_repSeq)
				(i #"x ∈_class seq_univ" seq_univAt)
				(by taut n o i)))
		(theorem F io_slice_one ((x set)) #"seq_rep x u1 = bytes_slice (seq_rep x u1) mz u1"
			(proof
				(n #"pNat u1" (by lia))
				(o #"seq_of (seq_rep x u1) u1 seq_univ" io_rep)
				(s #"pNat u1 → seq_of (seq_rep x u1) u1 seq_univ → bytes_slice (seq_rep x u1) mz u1 = seq_rep x u1" io_slice_all)
				(t #"bytes_slice (seq_rep x u1) mz u1 = seq_rep x u1 → seq_rep x u1 = bytes_slice (seq_rep x u1) mz u1" Teqcom)
				(by taut n o s t)))
		(theorem F io_slice_none ((x set)) #"bytes_empty = bytes_slice (seq_rep x u1) mz mz"
			(proof
				(o #"seq_of (seq_rep x u1) u1 seq_univ" io_rep)
				(s #"seq_of (seq_rep x u1) u1 seq_univ → pNat mz → pNat mz → (pAdd mz mz = u1 ∨ paLT (pAdd mz mz) u1) → seq_of (bytes_slice (seq_rep x u1) mz mz) mz seq_univ" seq_sliceSeq)
				(n #"pNat mz" pZeroNat)
				(l #"paLT (pAdd mz mz) u1" (by lia))
				(s1 #"seq_of bytes_empty mz seq_univ" seq_emptySeq)
				(a #"bytes_at (bytes_slice (seq_rep x u1) mz mz) i b ↔ word_below mz i ∧ bytes_at (seq_rep x u1) i b" io_slice_at)
				(a0 #"¬ word_below mz i" bytes_noZeroIndex)
				(a1 #"¬ bytes_at bytes_empty i b" bytes_emptyAt)
				(e #"bytes_at bytes_empty i b ↔ bytes_at (bytes_slice (seq_rep x u1) mz mz) i b" (by taut a a0 a1))
				(q #"∀ i ∀ b (bytes_at bytes_empty i b ↔ bytes_at (bytes_slice (seq_rep x u1) mz mz) i b)" (!! ax_gen i (!! ax_gen b e)))
				(t #"seq_of bytes_empty mz seq_univ → seq_of (bytes_slice (seq_rep x u1) mz mz) mz seq_univ → ∀ i ∀ b (bytes_at bytes_empty i b ↔ bytes_at (bytes_slice (seq_rep x u1) mz mz) i b) → bytes_empty = bytes_slice (seq_rep x u1) mz mz" seq_ext)
				(by taut o s n l s1 q t)))
		(def F local io_got ((R V X class)) class
			#"adjoin_class (adjoin_class (adjoin_class empty_class (pair mz (io_see mz))) (pair u1 (io_put (linux_amd64_readEvent mz u1 R V) mz empty_class))) (pair u2 (io_store X))")
		(def F local io_after ((R V X class)) class
			#"ym_state (adjoin_class (raw_update_names mz) (pair (Tb1 u1) (pr (yb_bv u40) R))) (adjoin_class empty_class (pair (Tb1 u1) mz)) empty_class mz (io_got R V X) (Tb1 u1) mz")
		(theorem F io_fill ((x set)) #"word_below word_mod8 x → ym_fill u8 u1 (seq_rep x u1) (union_class empty_class (ym_new mz u1)) empty_class (bytes_one (io_store x))"
			(proof
				(e #"union_class empty_class (ym_new mz u1) = single_class mz" io_first)
				(c #"T. → (ym_fill u8 u1 (seq_rep x u1) (union_class empty_class (ym_new mz u1)) empty_class (bytes_one (io_store x)) ↔ ym_fill u8 u1 (seq_rep x u1) (single_class mz) empty_class (bytes_one (io_store x)))" (by congr))
				(f #"word_below word_mod8 x → ym_fill u8 u1 (seq_rep x u1) (single_class mz) empty_class (bytes_one (io_store x))" (ma_fill tu8))
				(by taut c f)))
		(theorem F io_read_state ((R V class) (k r y e w q x set))
			#"((k = u1 ∧ r = R) ∧ (y = mz ∧ e = linux_amd64_readEvent mz u1 R V)) ∧ (w = bytes_one (io_store x) ∧ q = empty_class) → ym_state (yb_set (raw_update_names mz) (Tb1 u1) (pr (yb_bv u40) r)) (ym_deps_set empty_class (Tb1 u1) (ym_new mz u1)) empty_class mz (bytes_cat empty_class mz (bytes_cat (ym_emit y e q empty_class) u2 w)) (pAdd mz (pAdd u2 k)) mz = io_after R V x"
			(proof
				(c #"((k = u1 ∧ r = R) ∧ (y = mz ∧ e = linux_amd64_readEvent mz u1 R V)) ∧ (w = bytes_one (io_store x) ∧ q = empty_class) → ym_state (yb_set (raw_update_names mz) (Tb1 u1) (pr (yb_bv u40) r)) (ym_deps_set empty_class (Tb1 u1) (ym_new mz u1)) empty_class mz (bytes_cat empty_class mz (bytes_cat (ym_emit y e q empty_class) u2 w)) (pAdd mz (pAdd u2 k)) mz = ym_state (yb_set (raw_update_names mz) (Tb1 u1) (pr (yb_bv u40) R)) (ym_deps_set empty_class (Tb1 u1) (ym_new mz u1)) empty_class mz (bytes_cat empty_class mz (bytes_cat (ym_emit mz (linux_amd64_readEvent mz u1 R V) empty_class empty_class) u2 (bytes_one (io_store x)))) (pAdd mz (pAdd u2 u1)) mz" (by congr))
				(e1 #"yb_set (raw_update_names mz) (Tb1 u1) (pr (yb_bv u40) R) = adjoin_class (raw_update_names mz) (pair (Tb1 u1) (pr (yb_bv u40) R))" (raw_set_new raw_set3 raw_pr_set at_2nd_gp at_2nd_ga))
				(e2 #"ym_deps_set empty_class (Tb1 u1) (ym_new mz u1) = adjoin_class empty_class (pair (Tb1 u1) mz)" (raw_deps_one raw_set3 raw_set0 (at_new_one pZeroNat) raw_pairs_none raw_absent_none))
				(e3 #"bytes_cat empty_class mz (bytes_cat (ym_emit mz (linux_amd64_readEvent mz u1 R V) empty_class empty_class) u2 (bytes_one (io_store x))) = io_got R V x" (ma_three ym_action_set ym_action_set ym_action_set))
				(e4 #"pAdd mz (pAdd u2 u1) = Tb1 u1" (by lia))
				(s #"T. → ym_state (yb_set (raw_update_names mz) (Tb1 u1) (pr (yb_bv u40) R)) (ym_deps_set empty_class (Tb1 u1) (ym_new mz u1)) empty_class mz (bytes_cat empty_class mz (bytes_cat (ym_emit mz (linux_amd64_readEvent mz u1 R V) empty_class empty_class) u2 (bytes_one (io_store x)))) (pAdd mz (pAdd u2 u1)) mz = ym_state (adjoin_class (raw_update_names mz) (pair (Tb1 u1) (pr (yb_bv u40) R))) (adjoin_class empty_class (pair (Tb1 u1) mz)) empty_class mz (io_got R V x) (Tb1 u1) mz" (by congr))
				(s1 #"ym_state (yb_set (raw_update_names mz) (Tb1 u1) (pr (yb_bv u40) R)) (ym_deps_set empty_class (Tb1 u1) (ym_new mz u1)) empty_class mz (bytes_cat empty_class mz (bytes_cat (ym_emit mz (linux_amd64_readEvent mz u1 R V) empty_class empty_class) u2 (bytes_one (io_store x)))) (pAdd mz (pAdd u2 u1)) mz = io_after R V x" (ax_mp tru s))
				(mEqTrd c (La1i s1))))
		(theorem F io_reads0 ((M R V class) (f a n v p k r y z d e w q h x u set)
				(ho #"(linux_amd64_count u1 R ∧ V = bytes_slice (seq_rep x u1) mz R) ∨ (linux_amd64_error R ∧ V = bytes_empty)"))
			#"f = u2 → a = mz → n = u1 → v = mz → p = u8 → k = u1 → r = R → y = mz → z = seq_rep x u1 → d = V → e = linux_amd64_readEvent mz u1 R V → w = bytes_one (io_store x) → q = empty_class → h = empty_class → u = io_after R V x → word_below word_mod8 x ∧ value_defined M u8 → ym_read_step M (raw_update_names mz) empty_class empty_class mz empty_class mz (Tb1 u1) (linux_amd64_read u2 mz u1) mz u"
			(proof
				(o #"(f = u2 ∧ a = mz) ∧ n = u1 → linux_amd64_read f a n = linux_amd64_read u2 mz u1" (by congr))
				(o1 #"linux_amd64_read f a n = linux_amd64_read u2 mz u1 → linux_amd64_read u2 mz u1 = linux_amd64_read f a n" Teqcom)
				(vf #"f = u2 ∧ v = mz → (yb_at (raw_update_names mz) f (yb_bv u40) v ↔ yb_at (raw_update_names mz) u2 (yb_bv u40) mz)" (by congr))
				(va #"a = mz ∧ p = u8 → (yb_at (raw_update_names mz) a (yb_bv u40) p ↔ yb_at (raw_update_names mz) mz (yb_bv u40) u8)" (by congr))
				(vn #"n = u1 ∧ k = u1 → (yb_at (raw_update_names mz) n (yb_bv u40) k ↔ yb_at (raw_update_names mz) u1 (yb_bv u40) u1)" (by congr))
				(v0 #"yb_at (raw_update_names mz) mz (yb_bv u40) u8" (at_names_old rg_word_address))
				(v1 #"yb_at (raw_update_names mz) u1 (yb_bv u40) u1" (at_names_old rg_word_value))
				(v2 #"yb_at (raw_update_names mz) u2 (yb_bv u40) mz" at_2nd_v2)
				(l #"p = u8 ∧ k = u1 → (paLT word_mod64 (pAdd p k) ↔ paLT word_mod64 (pAdd u8 u1))" (by congr))
				(l1 #"¬ paLT word_mod64 (pAdd u8 u1)" (by lia))
				(m #"p = u8 ∧ k = u1 → (ym_mapped M p k ↔ ym_mapped M u8 u1)" (by congr))
				(m1 #"value_defined M u8 → ym_mapped M u8 u1" raw_mapped)
				(g #"y = mz → (ym_running y ↔ ym_running mz)" (by congr))
				(g1 #"ym_running mz" io_runs_none)
				(b #"k = u1 ∧ z = seq_rep x u1 → (bytes_seq z k ↔ bytes_seq (seq_rep x u1) u1)" (by congr))
				(b1 #"word_below word_mod8 x → seq_of (seq_rep x u1) u1 seq_octets" ma_rep_octets)
				(b2 #"bytes_seq (seq_rep x u1) u1 ↔ seq_of (seq_rep x u1) u1 seq_octets" seq_bytes)
				(h1 #"h = empty_class → q = empty_class → h = q" (exp (mEqTrd anl (opsSym anr))))
				(h2 #"h = empty_class → h = ym_deps empty_class f" io_no_dep)
				(c #"(k = u1 ∧ r = R) ∧ (z = seq_rep x u1 ∧ d = V) → (((linux_amd64_count k r ∧ d = bytes_slice z mz r) ∨ (linux_amd64_error r ∧ d = bytes_empty)) ↔ ((linux_amd64_count u1 R ∧ V = bytes_slice (seq_rep x u1) mz R) ∨ (linux_amd64_error R ∧ V = bytes_empty)))" (by congr))
				(i #"(v = mz ∧ k = u1) ∧ (r = R ∧ d = V) → linux_amd64_readEvent v k r d = linux_amd64_readEvent mz u1 R V" (by congr))
				(i1 #"e = linux_amd64_readEvent mz u1 R V → linux_amd64_readEvent v k r d = linux_amd64_readEvent mz u1 R V → e = linux_amd64_readEvent v k r d" (exp (mEqTrd anl (opsSym anr))))
				(j #"q = empty_class → q = union_class (ym_deps empty_class f) (union_class (ym_deps empty_class a) (ym_deps empty_class n))" io_no_deps)
				(t #"((p = u8 ∧ k = u1) ∧ (z = seq_rep x u1 ∧ h = empty_class)) ∧ w = bytes_one (io_store x) → (ym_fill p k z (union_class h (ym_new mz u1)) empty_class w ↔ ym_fill u8 u1 (seq_rep x u1) (union_class empty_class (ym_new mz u1)) empty_class (bytes_one (io_store x)))" (by congr))
				(t1 #"word_below word_mod8 x → ym_fill u8 u1 (seq_rep x u1) (union_class empty_class (ym_new mz u1)) empty_class (bytes_one (io_store x))" io_fill)
				(s #"((k = u1 ∧ r = R) ∧ (y = mz ∧ e = linux_amd64_readEvent mz u1 R V)) ∧ (w = bytes_one (io_store x) ∧ q = empty_class) → ym_state (yb_set (raw_update_names mz) (Tb1 u1) (pr (yb_bv u40) r)) (ym_deps_set empty_class (Tb1 u1) (ym_new mz u1)) empty_class mz (bytes_cat empty_class mz (bytes_cat (ym_emit y e q empty_class) u2 w)) (pAdd mz (pAdd u2 k)) mz = io_after R V x" io_read_state)
				(s1 #"u = io_after R V x → ym_state (yb_set (raw_update_names mz) (Tb1 u1) (pr (yb_bv u40) r)) (ym_deps_set empty_class (Tb1 u1) (ym_new mz u1)) empty_class mz (bytes_cat empty_class mz (bytes_cat (ym_emit y e q empty_class) u2 w)) (pAdd mz (pAdd u2 k)) mz = io_after R V x → u = ym_state (yb_set (raw_update_names mz) (Tb1 u1) (pr (yb_bv u40) r)) (ym_deps_set empty_class (Tb1 u1) (ym_new mz u1)) empty_class mz (bytes_cat empty_class mz (bytes_cat (ym_emit y e q empty_class) u2 w)) (pAdd mz (pAdd u2 k)) mz" (exp (mEqTrd anl (opsSym anr))))
				(k0 #"((((f = u2 ∧ a = mz) ∧ (n = u1 ∧ v = mz)) ∧ ((p = u8 ∧ k = u1) ∧ (r = R ∧ y = mz))) ∧ (((z = seq_rep x u1 ∧ d = V) ∧ e = linux_amd64_readEvent mz u1 R V) ∧ (w = bytes_one (io_store x) ∧ (q = empty_class ∧ h = empty_class)))) ∧ (u = io_after R V x ∧ (word_below word_mod8 x ∧ value_defined M u8)) → (ym_running y ∧ bytes_seq z k) ∧ ((linux_amd64_count k r ∧ d = bytes_slice z mz r ∧ h = q) ∨ (linux_amd64_error r ∧ d = bytes_empty ∧ h = ym_deps empty_class f)) ∧ ((linux_amd64_read u2 mz u1 = linux_amd64_read f a n ∧ e = linux_amd64_readEvent v k r d) ∨ (linux_amd64_read u2 mz u1 = linux_amd64_list f a n ∧ e = linux_amd64_listEvent v k r d)) ∧ q = union_class (ym_deps empty_class f) (union_class (ym_deps empty_class a) (ym_deps empty_class n)) ∧ ym_fill p k z (union_class h (ym_new mz u1)) empty_class w ∧ u = ym_state (yb_set (raw_update_names mz) (Tb1 u1) (pr (yb_bv u40) r)) (ym_deps_set empty_class (Tb1 u1) (ym_new mz u1)) empty_class mz (bytes_cat empty_class mz (bytes_cat (ym_emit y e q empty_class) u2 w)) (pAdd mz (pAdd u2 k)) mz" (by taut ho o o1 g g1 b b1 b2 c h1 h2 i i1 j t t1 s s1))
				(k1 #"((((f = u2 ∧ a = mz) ∧ (n = u1 ∧ v = mz)) ∧ ((p = u8 ∧ k = u1) ∧ (r = R ∧ y = mz))) ∧ (((z = seq_rep x u1 ∧ d = V) ∧ e = linux_amd64_readEvent mz u1 R V) ∧ (w = bytes_one (io_store x) ∧ (q = empty_class ∧ h = empty_class)))) ∧ (u = io_after R V x ∧ (word_below word_mod8 x ∧ value_defined M u8)) → ∃ r1 ∃ y1 ∃ z1 ∃ d1 ∃ e1 ∃ w1 ∃ q1 ∃ h3 ((ym_running y1 ∧ bytes_seq z1 k) ∧ ((linux_amd64_count k r1 ∧ d1 = bytes_slice z1 mz r1 ∧ h3 = q1) ∨ (linux_amd64_error r1 ∧ d1 = bytes_empty ∧ h3 = ym_deps empty_class f)) ∧ ((linux_amd64_read u2 mz u1 = linux_amd64_read f a n ∧ e1 = linux_amd64_readEvent v k r1 d1) ∨ (linux_amd64_read u2 mz u1 = linux_amd64_list f a n ∧ e1 = linux_amd64_listEvent v k r1 d1)) ∧ q1 = union_class (ym_deps empty_class f) (union_class (ym_deps empty_class a) (ym_deps empty_class n)) ∧ ym_fill p k z1 (union_class h3 (ym_new mz u1)) empty_class w1 ∧ u = ym_state (yb_set (raw_update_names mz) (Tb1 u1) (pr (yb_bv u40) r1)) (ym_deps_set empty_class (Tb1 u1) (ym_new mz u1)) empty_class mz (bytes_cat empty_class mz (bytes_cat (ym_emit y1 e1 q1 empty_class) u2 w1)) (pAdd mz (pAdd u2 k)) mz)" (by exi k0 r y z d e w q h))
				(k2 #"((((f = u2 ∧ a = mz) ∧ (n = u1 ∧ v = mz)) ∧ ((p = u8 ∧ k = u1) ∧ (r = R ∧ y = mz))) ∧ (((z = seq_rep x u1 ∧ d = V) ∧ e = linux_amd64_readEvent mz u1 R V) ∧ (w = bytes_one (io_store x) ∧ (q = empty_class ∧ h = empty_class)))) ∧ (u = io_after R V x ∧ (word_below word_mod8 x ∧ value_defined M u8)) → (yb_at (raw_update_names mz) f (yb_bv u40) v ∧ yb_at (raw_update_names mz) a (yb_bv u40) p ∧ yb_at (raw_update_names mz) n (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k) ∧ ∃ r1 ∃ y1 ∃ z1 ∃ d1 ∃ e1 ∃ w1 ∃ q1 ∃ h3 ((ym_running y1 ∧ bytes_seq z1 k) ∧ ((linux_amd64_count k r1 ∧ d1 = bytes_slice z1 mz r1 ∧ h3 = q1) ∨ (linux_amd64_error r1 ∧ d1 = bytes_empty ∧ h3 = ym_deps empty_class f)) ∧ ((linux_amd64_read u2 mz u1 = linux_amd64_read f a n ∧ e1 = linux_amd64_readEvent v k r1 d1) ∨ (linux_amd64_read u2 mz u1 = linux_amd64_list f a n ∧ e1 = linux_amd64_listEvent v k r1 d1)) ∧ q1 = union_class (ym_deps empty_class f) (union_class (ym_deps empty_class a) (ym_deps empty_class n)) ∧ ym_fill p k z1 (union_class h3 (ym_new mz u1)) empty_class w1 ∧ u = ym_state (yb_set (raw_update_names mz) (Tb1 u1) (pr (yb_bv u40) r1)) (ym_deps_set empty_class (Tb1 u1) (ym_new mz u1)) empty_class mz (bytes_cat empty_class mz (bytes_cat (ym_emit y1 e1 q1 empty_class) u2 w1)) (pAdd mz (pAdd u2 k)) mz)" (by taut vf va vn v0 v1 v2 l l1 m m1 k1))
				(k3 #"((((f = u2 ∧ a = mz) ∧ (n = u1 ∧ v = mz)) ∧ ((p = u8 ∧ k = u1) ∧ (r = R ∧ y = mz))) ∧ (((z = seq_rep x u1 ∧ d = V) ∧ e = linux_amd64_readEvent mz u1 R V) ∧ (w = bytes_one (io_store x) ∧ (q = empty_class ∧ h = empty_class)))) ∧ (u = io_after R V x ∧ (word_below word_mod8 x ∧ value_defined M u8)) → ym_read_step M (raw_update_names mz) empty_class empty_class mz empty_class mz (Tb1 u1) (linux_amd64_read u2 mz u1) mz u" (by exi k2 f a n v p k))
				(by taut k3)))
		(theorem F io_reads ((M R V class) (x u set) (hr #"is_set R") (hv #"is_set V")
				(ho #"(linux_amd64_count u1 R ∧ V = bytes_slice (seq_rep x u1) mz R) ∨ (linux_amd64_error R ∧ V = bytes_empty)"))
			#"u = io_after R V x → word_below word_mod8 x ∧ value_defined M u8 → ym_read_step M (raw_update_names mz) empty_class empty_class mz empty_class mz (Tb1 u1) (linux_amd64_read u2 mz u1) mz u"
			(put-sets '((f . raw_set2) (a . raw_set0) (n . raw_set1) (v . raw_set0) (p . raw_set8) (k . raw_set1) (r . hr) (y . raw_set0) (z . ma_rep_set) (d . hv) (e . raw_pr_set) (w . (raw_one_set ym_action_set)) (q . empty_is_set) (h . empty_is_set)) '(io_reads0 ho)))
		(theorem F io_at_read ((P L M B class))
			#"pr B (pr mz raw_read_block) ∈ P → raw_here P L M B (raw_update_names mz) empty_class empty_class mz empty_class mz (yb_let (Tb1 u1) (linux_amd64_read u2 mz u1) mz)"
			(proof
				(a0 #"pr B (pr mz (yb_let mz (yb_const u40 u8) (yb_let u1 (yb_const u40 u1) (yb_let u2 (yb_const u40 mz) (yb_let (Tb1 u1) (linux_amd64_read u2 mz u1) mz))))) ∈ P → raw_here P L M B (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_let u2 (yb_const u40 mz) (yb_let (Tb1 u1) (linux_amd64_read u2 mz u1) mz))" (rg_at_names raw_pr_set raw_set8 raw_bits_address))
				(a #"pr B (pr mz raw_read_block) ∈ P → raw_here P L M B (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_let u2 (yb_const u40 mz) (yb_let (Tb1 u1) (linux_amd64_read u2 mz u1) mz))" a0)
				(e2 #"ym_deps_set empty_class u2 empty_class = empty_class" (raw_deps_none raw_pairs_none raw_absent_none))
				(p #"ym_pure P L (yb_const u40 mz) (raw_word_names u8) empty_class (pr (yb_bv u40) mz) empty_class" (ax_mp io_bits_zero (raw_const raw_set40 raw_set0)))
				(b #"raw_here P L M B (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_let u2 (yb_const u40 mz) (yb_let (Tb1 u1) (linux_amd64_read u2 mz u1) mz)) → raw_here P L M B (raw_update_names mz) empty_class empty_class mz empty_class mz (yb_let (Tb1 u1) (linux_amd64_read u2 mz u1) mz)" (raw_here_pure rg_word_names_set empty_is_set empty_is_set raw_set0 empty_is_set raw_set0 raw_set2 raw_pr_set raw_pr_set raw_pr_set empty_is_set at_names_new e2 p))
				(by taut a b)))
		(theorem F io_read_ends ((P L M B R V class) (x set) (bound s set) (hr #"is_set R") (hv #"is_set V")
				(ho #"(linux_amd64_count u1 R ∧ V = bytes_slice (seq_rep x u1) mz R) ∨ (linux_amd64_error R ∧ V = bytes_empty)"))
			#"word_below word_mod8 x → pr B (pr mz raw_read_block) ∈ P ∧ value_defined M u8 → ∃ s (s = raw_read_end R V x ∧ ym_at P L M B s)"
			(proof
				(a #"pr B (pr mz raw_read_block) ∈ P → raw_here P L M B (raw_update_names mz) empty_class empty_class mz empty_class mz (yb_let (Tb1 u1) (linux_amd64_read u2 mz u1) mz)" io_at_read)
				(m #"u = io_after R V x → word_below word_mod8 x ∧ value_defined M u8 → ym_read_step M (raw_update_names mz) empty_class empty_class mz empty_class mz (Tb1 u1) (linux_amd64_read u2 mz u1) mz u" (io_reads hr hv ho))
				(c #"ym_lets P L M (raw_update_names mz) empty_class empty_class mz empty_class mz (Tb1 u1) (linux_amd64_read u2 mz u1) mz u → raw_case P L M (raw_update_names mz) empty_class empty_class mz empty_class mz (yb_let (Tb1 u1) (linux_amd64_read u2 mz u1) mz) u" (raw_case_lets raw_set3 raw_pr_set raw_set0))
				(h0 #"u = io_after R V x → word_below word_mod8 x ∧ value_defined M u8 → raw_case P L M (raw_update_names mz) empty_class empty_class mz empty_class mz (yb_let (Tb1 u1) (linux_amd64_read u2 mz u1) mz) u" (by taut m c (ym_lets P L M (raw_update_names mz) empty_class empty_class mz empty_class mz (Tb1 u1) (linux_amd64_read u2 mz u1) mz u)))
				(h #"u = ym_state (adjoin_class (raw_update_names mz) (pair (Tb1 u1) (pr (yb_bv u40) R))) (adjoin_class empty_class (pair (Tb1 u1) mz)) empty_class mz (io_got R V x) (Tb1 u1) mz → word_below word_mod8 x ∧ value_defined M u8 → raw_case P L M (raw_update_names mz) empty_class empty_class mz empty_class mz (yb_let (Tb1 u1) (linux_amd64_read u2 mz u1) mz) u" h0)
				(b #"raw_here P L M B (raw_update_names mz) empty_class empty_class mz empty_class mz (yb_let (Tb1 u1) (linux_amd64_read u2 mz u1) mz) → word_below word_mod8 x ∧ value_defined M u8 → raw_here P L M B (adjoin_class (raw_update_names mz) (pair (Tb1 u1) (pr (yb_bv u40) R))) (adjoin_class empty_class (pair (Tb1 u1) mz)) empty_class mz (io_got R V x) (Tb1 u1) mz" (!! raw_here_next u at_2nd_gs empty_is_set empty_is_set raw_set0 empty_is_set raw_set0 raw_pr_set h))
				(z #"raw_here P L M B (adjoin_class (raw_update_names mz) (pair (Tb1 u1) (pr (yb_bv u40) R))) (adjoin_class empty_class (pair (Tb1 u1) mz)) empty_class mz (io_got R V x) (Tb1 u1) mz → ∃ s (s = raw_read_end R V x ∧ ym_at P L M B s)" Lid)
				(by taut a b z)))
		(theorem F pub raw_read_one ((P L M B class) (x set) (bound s set))
			#"word_below word_mod8 x → pr B (pr mz raw_read_block) ∈ P ∧ value_defined M u8 → ∃ s (s = raw_read_end u1 (seq_rep x u1) x ∧ ym_at P L M B s)"
			(proof
				(c #"linux_amd64_count u1 u1" io_count)
				(s1 #"seq_rep x u1 = bytes_slice (seq_rep x u1) mz u1" io_slice_one)
				(o #"(linux_amd64_count u1 u1 ∧ seq_rep x u1 = bytes_slice (seq_rep x u1) mz u1) ∨ (linux_amd64_error u1 ∧ seq_rep x u1 = bytes_empty)" (by taut c s1))
				(!! io_read_ends s raw_set1 ma_rep_set o)))
		(theorem F pub raw_read_none ((P L M B class) (x set) (bound s set))
			#"word_below word_mod8 x → pr B (pr mz raw_read_block) ∈ P ∧ value_defined M u8 → ∃ s (s = raw_read_end mz bytes_empty x ∧ ym_at P L M B s)"
			(proof
				(n #"pNat mz" pZeroNat)
				(l #"¬ paLT u1 mz" (by lia))
				(d #"pNat mz ∧ ¬ paLT u1 mz → linux_amd64_count u1 mz" Lid)
				(s1 #"bytes_empty = bytes_slice (seq_rep x u1) mz mz" io_slice_none)
				(o #"(linux_amd64_count u1 mz ∧ bytes_empty = bytes_slice (seq_rep x u1) mz mz) ∨ (linux_amd64_error mz ∧ bytes_empty = bytes_empty)" (by taut n l d s1))
				(e #"is_set bytes_empty" raw_set0)
				(!! io_read_ends s raw_set0 e o)))
		# --Traces of runs
		(define F (congr-lemmas F '((ym_runs 5 #true) (ym_trace 2 #true) (yb_layout 2 #true))))
		(theorem F pub raw_trace_none ((G H class) (bound x set)) #"¬ ∃ x (x ∈ ex_W G ∧ ex_loc G x = ym_io) → (ym_trace G H ↔ H = mz)"
			(proof
				(d #"ym_trace G H ↔ (H = mz ∧ ¬ ∃ x (x ∈ ex_W G ∧ ex_loc G x = ym_io)) ∨ ∃ x ((x ∈ ex_W G ∧ ex_loc G x = ym_io) ∧ ex_val G x = H ∧ ¬ ∃ y related (ex_mo G) x y)" Lbiid)
				(p #"(x ∈ ex_W G ∧ ex_loc G x = ym_io) ∧ ex_val G x = H ∧ ¬ ∃ y related (ex_mo G) x y → x ∈ ex_W G ∧ ex_loc G x = ym_io" (by taut))
				(q #"∃ x ((x ∈ ex_W G ∧ ex_loc G x = ym_io) ∧ ex_val G x = H ∧ ¬ ∃ y related (ex_mo G) x y) → ∃ x (x ∈ ex_W G ∧ ex_loc G x = ym_io)" (!! eximi x p))
				(by taut d q)))
		(theorem F io_trace_empty ((H class)) #"ym_trace empty_class H ↔ H = mz"
			(proof
				(m #"x ∈ ex_thread empty_class (ex_tid empty_class x) ↔ x ∈ ex_E empty_class ∧ ex_tid empty_class x = ex_tid empty_class x" in_ex_thread)
				(n #"¬ x ∈ ex_thread empty_class (ex_tid empty_class x)" raw_no_event)
				(r #"ex_tid empty_class x = ex_tid empty_class x" mEqId)
				(w #"x ∈ ex_W empty_class ↔ x ∈ ex_E empty_class ∧ ex_kind empty_class x = kind_write" in_ex_W)
				(k #"x ∈ ex_W empty_class ∧ ex_loc empty_class x = ym_io → ¬ T." (by taut m n r w))
				(k1 #"∃ x (x ∈ ex_W empty_class ∧ ex_loc empty_class x = ym_io) → ¬ T." (!! eex x k))
				(t #"¬ ∃ x (x ∈ ex_W empty_class ∧ ex_loc empty_class x = ym_io) → (ym_trace empty_class H ↔ H = mz)" (!! raw_trace_none x))
				(by taut k1 t)))
		(theorem F io_traces_empty0 ((P T M class) (h g set)) #"g = empty_class → h = mz → ym_wf P T M → h ∈ ym_traces P T M"
			(proof
				(w0 #"ym_wf P T M → ∀ p1 (p1 ∈ T → ∃ t ∃ b (p1 = pair t b ∧ ¬ t = tid_init ∧ value T t = b ∧ value_defined T t ∧ ∃ k pr b (pr mz k) ∈ P)) ∧ ∀ p1 (p1 ∈ M → ∃ a ∃ v (p1 = pair a v ∧ word_below word_mod64 a ∧ word_below word_mod8 v ∧ value_defined M a)) ∧ ∃ l yb_layout P l" Lid)
				(w #"ym_wf P T M → ∃ l yb_layout P l" (by taut w0))
				(r #"ym_wf P T M → ym_runs P l T M empty_class" raw_runs_empty)
				(rc #"g = empty_class → (ym_runs P l T M g ↔ ym_runs P l T M empty_class)" (by congr))
				(e #"ym_trace empty_class h ↔ h = mz" io_trace_empty)
				(tc #"g = empty_class → (ym_trace g h ↔ ym_trace empty_class h)" (by congr))
				(k0 #"((h = mz ∧ g = empty_class) ∧ ym_wf P T M) ∧ yb_layout P l → (yb_layout P l ∧ ym_runs P l T M g) ∧ ym_trace g h" (by taut r rc e tc))
				(k1 #"((h = mz ∧ g = empty_class) ∧ ym_wf P T M) ∧ yb_layout P l → ∃ l1 ∃ g1 ((yb_layout P l1 ∧ ym_runs P l1 T M g1) ∧ ym_trace g1 h)" (by exi k0 l g))
				(k2 #"(h = mz ∧ g = empty_class) ∧ ym_wf P T M → (∃ l yb_layout P l → ∃ l1 ∃ g1 ((yb_layout P l1 ∧ ym_runs P l1 T M g1) ∧ ym_trace g1 h))" (!! opsElim l (exp k1)))
				(c #"h1 = h → (∃ l1 ∃ g1 ((yb_layout P l1 ∧ ym_runs P l1 T M g1) ∧ ym_trace g1 h1) ↔ ∃ l1 ∃ g1 ((yb_layout P l1 ∧ ym_runs P l1 T M g1) ∧ ym_trace g1 h))" (by congr))
				(m #"h ∈ ym_traces P T M ↔ ∃ l1 ∃ g1 ((yb_layout P l1 ∧ ym_runs P l1 T M g1) ∧ ym_trace g1 h)" (!! in_abs h1 c))
				(by taut w k2 m)))
		(theorem F pub raw_traces_empty ((P T M class)) #"ym_wf P T M → mz ∈ ym_traces P T M"
			(proof
				(a #"h = mz → ym_wf P T M → h ∈ ym_traces P T M" (ax_mp empty_is_set (!! eex g io_traces_empty0)))
				(c #"h = mz → (h ∈ ym_traces P T M ↔ mz ∈ ym_traces P T M)" (by congr))
				(k #"h = mz → ym_wf P T M → mz ∈ ym_traces P T M" (by taut a c))
				(ax_mp raw_set0 (!! eex h k))))))
