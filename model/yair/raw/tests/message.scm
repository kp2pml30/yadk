(define-library (model yair raw tests message)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model yair raw tests raw) word64-bits)
		(only (model yair raw tests events) put-sets)
		(only (model memory litmus graph) each-event ev lit)
		(prefix (only (model yair raw tests runs) F) model/yair/raw/tests/runs:)
		(only (model yair raw tests runs) labelled add-fits chain-cases))
	(export F)
	(begin
		(define F (unit "model/yair/raw/tests/message"))
		(import-unit F model/yair/raw/tests/runs:F)
		(def F pub raw_send_block () class
			#"yb_let mz (yb_const u40 u8) (yb_let u1 (yb_const u8 u1) (yb_let u2 (yb_const u40 u10) (yb_let (Tb1 u1) (yb_const u40 u1) (yb_do (ym_store mz u1 u1 u1 ord_na) (yb_do (ym_store u2 u8 u8 (Tb1 u1) ord_rel) mz)))))")
		(def F pub raw_receive_block () class
			#"yb_let mz (yb_const u40 u10) (yb_let u1 (yb_const u40 u8) (yb_let u2 (ym_load mz u8 u8 ord_acq) (yb_let (Tb1 u1) (ym_load u1 u1 u1 ord_na) mz)))")
		(def F pub raw_message_prog () class #"adjoin_class (adjoin_class empty_class (pr mz (pr mz raw_send_block))) (pr u1 (pr mz raw_receive_block))")
		(def F pub raw_message_layout () class #"adjoin_class (adjoin_class empty_class (pr mz mz)) (pr u1 u1)")
		(def F pub raw_message_threads () class #"adjoin_class (adjoin_class empty_class (pair u1 mz)) (pair u2 u1)")
		(def F pub raw_message_mem ((dummy a v set)) class #"relationClass a v (v = mz ∧ (word_below u20 a ∧ ¬ paLT a u8))")
		(def F pub raw_message_events () class
			#"put_node (put_node (put_node (put_node (put_node (put_node empty_class mz tid_init kind_write (ym_octet u8) ord_rlx mz excl_no) u1 tid_init kind_write (ym_word u10 u8) ord_rlx mz excl_no) u2 u1 kind_write (ym_octet u8) ord_na u1 excl_no) u4 u1 kind_write (ym_word u10 u8) ord_rel u1 excl_no) u8 u2 kind_read (ym_word u10 u8) ord_acq u1 excl_no) u10 u2 kind_read (ym_octet u8) ord_na u1 excl_no")
		(def F pub raw_message_po () class
			#"put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po raw_message_events mz u2) mz u4) mz u8) mz u10) u1 u2) u1 u4) u1 u8) u1 u10) u2 u4) u8 u10")
		(def F pub raw_message_graph () class #"put_mo (put_mo (put_rf (put_rf raw_message_po u4 u8) u2 u10) mz u2) u1 u4")
		(theorem F rm_nat16 () #"pNat u10" (proof (by lia)))
		(theorem F rm_set16 () #"is_set u10" '(raw_nat_set rm_nat16))
		(theorem F rm_bits16 () #"yb_bits u40 u10" (word64-bits 16))
		(theorem F rm_apart ((A B K class) (ha #"is_set A") (hb #"is_set B")) #"¬ ym_octet A = ym_word B K"
			(proof
				(i #"pair mz A = pair (ms mz) (pair B K) → mz = ms mz ∧ A = pair B K" (pair_inj raw_set0 ha (raw_nat_set (ax_mp pZeroNat pSuccNat)) ym_pair_set))
				(i1 #"ym_octet A = ym_word B K → mz = ms mz ∧ A = pair B K" i)
				(n #"¬ mz = ms mz" (by lia))
				(by taut i1 n)))
		(theorem F rm_apart_com ((A B K class) (ha #"is_set A") (hb #"is_set B")) #"¬ ym_word B K = ym_octet A"
			(proof
				(n #"¬ ym_octet A = ym_word B K" (rm_apart ha hb))
				(c #"ym_word B K = ym_octet A → ym_octet A = ym_word B K" Teqcom)
				(by taut n c)))
		(define message
			'("raw_message_graph" "rmg"
				((0 0 w 1048576 0) (1 0 w 2097152 0) (2 1 w 1048576 1 na) (4 1 w 2097152 1 rel) (8 2 r 2097152 1 acq) (16 2 r 1048576 1 na))
				((0 2) (0 4) (0 8) (0 16) (1 2) (1 4) (1 8) (1 16) (2 4) (8 16)) ((4 8) (2 16)) ((0 2) (1 4)) () () () ()))
		(define F
			(labelled F message '((1048576 "(ym_octet u8)" . ym_pair_set) (2097152 "(ym_word u10 u8)" . ym_pair_set))
				'((1048576 2097152 . (rm_apart raw_set8 rm_set16)) (2097152 1048576 . (rm_apart_com raw_set8 rm_set16)))))
		# --The program, its layout and its memory
		(theorem F rm_pairs ((A V B W class) (a v set) (hv #"is_set V") (hw #"is_set W"))
			#"pair a v ∈ adjoin_class (adjoin_class empty_class (pair A V)) (pair B W) ↔ (a = A ∧ v = V) ∨ (a = B ∧ v = W)"
			(proof
				(m #"pair a v ∈ adjoin_class (adjoin_class empty_class (pair A V)) (pair B W) ↔ pair a v ∈ adjoin_class empty_class (pair A V) ∨ pair a v = pair B W" (raw_in_adjoin ym_pair_set))
				(o #"pair a v ∈ adjoin_class empty_class (pair A V) ↔ a = A ∧ v = V" (rg_one hv))
				(e #"pair a v = pair B W ↔ a = B ∧ v = W" (raw_pair_iff hw))
				(by taut m o e)))
		(theorem F rm_in_prog ((b d set)) #"pr b d ∈ raw_message_prog ↔ (b = mz ∧ d = pr mz raw_send_block) ∨ (b = u1 ∧ d = pr mz raw_receive_block)"
			(proof
				(a #"pair b d ∈ adjoin_class (adjoin_class empty_class (pair mz (pr mz raw_send_block))) (pair u1 (pr mz raw_receive_block)) ↔ (b = mz ∧ d = pr mz raw_send_block) ∨ (b = u1 ∧ d = pr mz raw_receive_block)" (rm_pairs raw_pr_set raw_pr_set))
				a))
		(theorem F rm_in_layout ((b d set)) #"pr b d ∈ raw_message_layout ↔ (b = mz ∧ d = mz) ∨ (b = u1 ∧ d = u1)"
			(proof
				(a #"pair b d ∈ adjoin_class (adjoin_class empty_class (pair mz mz)) (pair u1 u1) ↔ (b = mz ∧ d = mz) ∨ (b = u1 ∧ d = u1)" (rm_pairs raw_set0 raw_set1))
				a))
		(theorem F rm_same ((A class) (x y set)) #"x = A → y = A → x = y" '(exp (mEqTrd anl (opsSym anr))))
		(theorem F rm_word_of ((V class) (b set) (bound v w set) (hv #"is_set V") (h #"v = V → word_below word_mod64 v") (n #"V = mz ∨ V = u1"))
			#"b = V → ∃ w (pr b w ∈ raw_message_layout ∧ word_below word_mod64 w)"
			(proof
				(l #"pr b v ∈ raw_message_layout ↔ (b = mz ∧ v = mz) ∨ (b = u1 ∧ v = u1)" rm_in_layout)
				(t1 #"b = V → V = mz → b = mz" Teqtr)
				(t2 #"b = V → V = u1 → b = u1" Teqtr)
				(t3 #"v = V → V = mz → v = mz" Teqtr)
				(t4 #"v = V → V = u1 → v = u1" Teqtr)
				(a #"v = V ∧ b = V → pr b v ∈ raw_message_layout ∧ word_below word_mod64 v" (by taut l t1 t2 t3 t4 h n))
				(a2 #"v = V ∧ b = V → ∃ w (pr b w ∈ raw_message_layout ∧ word_below word_mod64 w)" (by exi a v))
				(a3 #"v = V → b = V → ∃ w (pr b w ∈ raw_message_layout ∧ word_below word_mod64 w)" (by taut a2))
				(ax_mp hv (!! eex v a3))))
		(theorem F pub raw_message_layout_of () #"yb_layout raw_message_prog raw_message_layout"
			(proof
				(p1 #"pr b d ∈ raw_message_prog ↔ (b = mz ∧ d = pr mz raw_send_block) ∨ (b = u1 ∧ d = pr mz raw_receive_block)" rm_in_prog)
				(p2 #"pr c e ∈ raw_message_prog ↔ (c = mz ∧ e = pr mz raw_send_block) ∨ (c = u1 ∧ e = pr mz raw_receive_block)" rm_in_prog)
				(l1 #"pr b w ∈ raw_message_layout ↔ (b = mz ∧ w = mz) ∨ (b = u1 ∧ w = u1)" rm_in_layout)
				(l2 #"pr c w ∈ raw_message_layout ↔ (c = mz ∧ w = mz) ∨ (c = u1 ∧ w = u1)" rm_in_layout)
				(l3 #"pr b c ∈ raw_message_layout ↔ (b = mz ∧ c = mz) ∨ (b = u1 ∧ c = u1)" rm_in_layout)
				(l4 #"pr b d ∈ raw_message_layout ↔ (b = mz ∧ d = mz) ∨ (b = u1 ∧ d = u1)" rm_in_layout)
				(b0 #"v = mz → word_below word_mod64 v" (rg_below pZeroNat (by lia)))
				(b1 #"v = u1 → word_below word_mod64 v" (rg_below tu1 (by lia)))
				(w0 #"b = mz → ∃ w (pr b w ∈ raw_message_layout ∧ word_below word_mod64 w)" (!! rm_word_of v w raw_set0 b0 (orl mEqId)))
				(w1 #"b = u1 → ∃ w (pr b w ∈ raw_message_layout ∧ word_below word_mod64 w)" (!! rm_word_of v w raw_set1 b1 (orr mEqId)))
				(a4 #"pr b d ∈ raw_message_prog → ∃ w (pr b w ∈ raw_message_layout ∧ word_below word_mod64 w)" (by taut p1 w0 w1))
				(a5 #"∀ b ∀ d (pr b d ∈ raw_message_prog → ∃ w (pr b w ∈ raw_message_layout ∧ word_below word_mod64 w))" (!! ax_gen b (!! ax_gen d a4)))
				(n #"¬ mz = u1" raw_ne01)
				(x1 #"b = mz → b = u1 → mz = u1" Teqtr3)
				(x2 #"w = mz → w = u1 → mz = u1" Teqtr3)
				(s1 #"c = mz → d = mz → c = d" rm_same)
				(s2 #"c = u1 → d = u1 → c = d" rm_same)
				(f #"pr b c ∈ raw_message_layout → pr b d ∈ raw_message_layout → c = d" (by taut l3 l4 s1 s2 n x1))
				(f2 #"∀ b ∀ c ∀ d (pr b c ∈ raw_message_layout → pr b d ∈ raw_message_layout → c = d)" (!! ax_gen b (!! ax_gen c (!! ax_gen d f))))
				(s3 #"d = pr mz raw_send_block → e = pr mz raw_send_block → d = e" rm_same)
				(s4 #"d = pr mz raw_receive_block → e = pr mz raw_receive_block → d = e" rm_same)
				(x3 #"c = mz → c = u1 → mz = u1" Teqtr3)
				(g #"pr b w ∈ raw_message_layout → pr c w ∈ raw_message_layout → pr b d ∈ raw_message_prog → pr c e ∈ raw_message_prog → d = e" (by taut p1 p2 l1 l2 s3 s4 n x1 x2 x3))
				(g2 #"∀ b ∀ c ∀ w ∀ d ∀ e (pr b w ∈ raw_message_layout → pr c w ∈ raw_message_layout → pr b d ∈ raw_message_prog → pr c e ∈ raw_message_prog → d = e)" (!! ax_gen b (!! ax_gen c (!! ax_gen w (!! ax_gen d (!! ax_gen e g))))))
				(r #"∀ b ∀ d (pr b d ∈ raw_message_prog → ∃ w (pr b w ∈ raw_message_layout ∧ word_below word_mod64 w)) ∧ ∀ b ∀ c ∀ d (pr b c ∈ raw_message_layout → pr b d ∈ raw_message_layout → c = d) ∧ ∀ b ∀ c ∀ w ∀ d ∀ e (pr b w ∈ raw_message_layout → pr c w ∈ raw_message_layout → pr b d ∈ raw_message_prog → pr c e ∈ raw_message_prog → d = e) → yb_layout raw_message_prog raw_message_layout" Lid)
				(by taut a5 f2 g2 r)))
		(theorem F rm_has_send () #"pr mz (pr mz raw_send_block) ∈ raw_message_prog"
			(proof (a #"pr mz (pr mz raw_send_block) ∈ adjoin_class (adjoin_class empty_class (pr mz (pr mz raw_send_block))) (pr u1 (pr mz raw_receive_block))" (raw_still (raw_last raw_pr_set))) a))
		(theorem F rm_has_receive () #"pr u1 (pr mz raw_receive_block) ∈ raw_message_prog"
			(proof (a #"pr u1 (pr mz raw_receive_block) ∈ adjoin_class (adjoin_class empty_class (pr mz (pr mz raw_send_block))) (pr u1 (pr mz raw_receive_block))" (raw_last raw_pr_set)) a))
		(theorem F rm_mem_at ((a v set)) #"pair a v ∈ raw_message_mem ↔ v = mz ∧ (word_below u20 a ∧ ¬ paLT a u8)"
			(proof
				(c #"a1 = a ∧ v1 = v → (v1 = mz ∧ (word_below u20 a1 ∧ ¬ paLT a1 u8) ↔ v = mz ∧ (word_below u20 a ∧ ¬ paLT a u8))" (by subst))
				(l #"pair a v ∈ relationClass a1 v1 (v1 = mz ∧ (word_below u20 a1 ∧ ¬ paLT a1 u8)) ↔ v = mz ∧ (word_below u20 a ∧ ¬ paLT a u8)" (!! ym_rel_class a1 v1 c))
				l))
		(theorem F rm_mem_defined ((a set)) #"word_below u20 a ∧ ¬ paLT a u8 → value_defined raw_message_mem a"
			(proof
				(m #"pair a v ∈ raw_message_mem ↔ v = mz ∧ (word_below u20 a ∧ ¬ paLT a u8)" rm_mem_at)
				(e #"v = b ↔ v =s b" mSetEq)
				(s1 #"v = mz → b = mz → v = b" rm_same)
				(s2 #"v = b → b = mz → v = mz" Teqtr)
				(k #"b = mz ∧ (word_below u20 a ∧ ¬ paLT a u8) → (pair a v ∈ raw_message_mem ↔ v =s b)" (by taut m e s1 s2))
				(k1 #"b = mz ∧ (word_below u20 a ∧ ¬ paLT a u8) → ∀ v (pair a v ∈ raw_message_mem ↔ v =s b)" (!! iald v k))
				(k2 #"b = mz ∧ (word_below u20 a ∧ ¬ paLT a u8) → ∃ y ∀ v (pair a v ∈ raw_message_mem ↔ v =s y)" (by exi k1 b))
				(d #"∃ y ∀ v (pair a v ∈ raw_message_mem ↔ v =s y) → value_defined raw_message_mem a" Lid)
				(k3 #"b = mz → word_below u20 a ∧ ¬ paLT a u8 → value_defined raw_message_mem a" (by taut k2 d))
				(ax_mp raw_set0 (!! eex b k3))))
		(theorem F rm_defined8_at ((a set)) #"a = u8 → value_defined raw_message_mem a"
			(proof
				(b #"a = u8 → word_below u20 a" (rg_below tu8 (by lia)))
				(l #"¬ paLT u8 u8" (by lia))
				(c #"a = u8 → (paLT a u8 ↔ paLT u8 u8)" (by congr))
				(d #"word_below u20 a ∧ ¬ paLT a u8 → value_defined raw_message_mem a" rm_mem_defined)
				(by taut b l c d)))
		(theorem F rm_defined8_of ((a set)) #"a = u8 → value_defined raw_message_mem u8"
			(proof
				(h #"a = u8 → value_defined raw_message_mem a" rm_defined8_at)
				(c #"a = u8 → (value_defined raw_message_mem a ↔ value_defined raw_message_mem u8)" (by congr))
				(by taut h c)))
		(theorem F rm_defined8 () #"value_defined raw_message_mem u8" '(ax_mp raw_set8 (!! eex a rm_defined8_of)))
		# The octets of the word at 16
		(theorem F rm_in_word ((i a set)) #"word_below u8 i ∧ pAdd u10 i = a → value_defined raw_message_mem a"
			(proof
				(w #"word_below u8 i → finiteNat i ∧ paLT i u8" Lid)
				(l #"finiteNat i ∧ paLT i u8 ∧ pAdd u10 i = a → pNat a ∧ paLT a u20 ∧ ¬ paLT a u8" (by lia :cert ((#false ((0 -1) (1 1))) ((0 1)))))
				(f #"pNat a → finiteNat a" lit_fin)
				(b #"finiteNat a ∧ paLT a u20 → word_below u20 a" Lid)
				(d #"word_below u20 a ∧ ¬ paLT a u8 → value_defined raw_message_mem a" rm_mem_defined)
				(by taut w l f b d)))
		(theorem F rm_address ((i set) (bound a set)) #"word_below u8 i → ∃ a pAdd u10 i = a"
			(proof
				(w #"word_below u8 i → finiteNat i ∧ paLT i u8" Lid)
				(n #"finiteNat i → pNat (pAdd u10 i)" (by lia))
				(n1 #"pNat (pAdd u10 i) → ∃ a (finiteNat a ∧ a = pAdd u10 i)" Lid)
				(k #"finiteNat a ∧ a = pAdd u10 i → pAdd u10 i = a" (opsSym anr))
				(k1 #"∃ a (finiteNat a ∧ a = pAdd u10 i) → ∃ a pAdd u10 i = a" (!! eximi a k))
				(by taut w n n1 k1)))
		(theorem F rm_mapped () #"ym_mapped raw_message_mem u10 u8"
			(proof
				(z #"word_below u8 i ∧ pAdd u10 i = a → value_defined raw_message_mem a" rm_in_word)
				(c #"pAdd u10 i = a → (value_defined raw_message_mem (pAdd u10 i) ↔ value_defined raw_message_mem a)" (by congr))
				(k #"pAdd u10 i = a → word_below u8 i → value_defined raw_message_mem (pAdd u10 i)" (by taut z c))
				(k1 #"∃ a pAdd u10 i = a → word_below u8 i → value_defined raw_message_mem (pAdd u10 i)" (!! eex a k))
				(x #"word_below u8 i → ∃ a pAdd u10 i = a" (!! rm_address a))
				(h #"word_below u8 i → value_defined raw_message_mem (pAdd u10 i)" (by taut k1 x))
				(!! ax_gen i h)))
		(theorem F rm_mem_pair ((p set) (bound a1 v1 set)) #"p ∈ raw_message_mem → ∃ a1 ∃ v1 (p = pair a1 v1 ∧ word_below word_mod64 a1 ∧ word_below word_mod8 v1 ∧ value_defined raw_message_mem a1)"
			(proof
				(r0 #"p ∈ relationClass i b (b = mz ∧ (word_below u20 i ∧ ¬ paLT i u8)) → ∃ a ∃ v p = pair a v" (!! raw_rel_pairs i b a v))
				(r #"p ∈ raw_message_mem → ∃ a ∃ v p = pair a v" r0)
				(c #"p = pair a v → (p ∈ raw_message_mem ↔ pair a v ∈ raw_message_mem)" (by congr))
				(m #"pair a v ∈ raw_message_mem ↔ v = mz ∧ (word_below u20 a ∧ ¬ paLT a u8)" rm_mem_at)
				(d #"word_below u20 a ∧ ¬ paLT a u8 → value_defined raw_message_mem a" rm_mem_defined)
				(w #"word_below u20 a → finiteNat a ∧ paLT a u20" Lid)
				(l #"finiteNat a ∧ paLT a u20 → paLT a word_mod64" (by lia :cert ((0 1))))
				(w2 #"finiteNat a ∧ paLT a word_mod64 → word_below word_mod64 a" Lid)
				(z #"v = mz → word_below word_mod8 v" (rg_below pZeroNat (by lia)))
				(g #"p = pair a v ∧ p ∈ raw_message_mem → p = pair a v ∧ word_below word_mod64 a ∧ word_below word_mod8 v ∧ value_defined raw_message_mem a" (by taut c m d w l w2 z))
				(g1 #"p = pair a v ∧ p ∈ raw_message_mem → ∃ a1 ∃ v1 (p = pair a1 v1 ∧ word_below word_mod64 a1 ∧ word_below word_mod8 v1 ∧ value_defined raw_message_mem a1)" (by exi g a v))
				(g2 #"p = pair a v → p ∈ raw_message_mem → ∃ a1 ∃ v1 (p = pair a1 v1 ∧ word_below word_mod64 a1 ∧ word_below word_mod8 v1 ∧ value_defined raw_message_mem a1)" (by taut g1))
				(g3 #"∃ a ∃ v p = pair a v → p ∈ raw_message_mem → ∃ a1 ∃ v1 (p = pair a1 v1 ∧ word_below word_mod64 a1 ∧ word_below word_mod8 v1 ∧ value_defined raw_message_mem a1)" (!! eex a (!! eex v g2)))
				(by taut r g3)))
		(theorem F rm_layout_set () #"is_set raw_message_layout" '(ax_mp (ax_mp empty_is_set ym_adjoin_set) ym_adjoin_set))
		(theorem F pub raw_message_wf () #"ym_wf raw_message_prog raw_message_threads raw_message_mem"
			'(!! rr_wf p t b k a v rm_layout_set raw_message_layout_of
				(lg_each_put (lg_each_put lg_each_none (!! rr_wf_thread t b k raw_set1 raw_set0 raw_pr_set rg_ne10 (rr_two_first raw_set0 raw_set1) rm_has_send))
					(!! rr_wf_thread t b k raw_set2 raw_set1 raw_pr_set rr_ne20 (rr_two_last raw_set0 raw_set1) rm_has_receive))
				(!! rm_mem_pair a v)))
		# --The init writes: each octet of the word 0 is 0
		(theorem F rm_zero_octet0 ((x k set) (bound i set)) #"x = mz → finiteNat k ∧ word_power word_mod8 i k → finiteNat i → word_octet x i x"
			(proof
				(b #"x = mz → word_below word_mod8 x" ma_octet_zero0)
				(w #"word_below word_mod8 x → finiteNat x ∧ paLT x word_mod8" Lid)
				(z #"zEmpty i → word_below word_mod8 x → word_octet x i x" (!! word_octetZero i))
				(ps #"word_power word_mod8 i k → paLT mz k" xPosPow)
				(c1 #"x = mz → (paLT x k ↔ paLT mz k)" (by congr))
				(c2 #"x = mz → pAdd (pMul x k) x = pAdd (pMul mz k) mz" (by congr))
				(l2 #"finiteNat k → pAdd (pMul mz k) mz = mz" (by lia))
				(t2 #"pAdd (pMul x k) x = pAdd (pMul mz k) mz → pAdd (pMul mz k) mz = mz → pAdd (pMul x k) x = mz" Teqtr)
				(t3 #"pAdd (pMul x k) x = mz → x = mz → pAdd (pMul x k) x = x" (exp (mEqTrd anl (opsSym anr))))
				(d #"x = mz ∧ (finiteNat k ∧ word_power word_mod8 i k) → finiteNat x ∧ paLT x k ∧ pAdd (pMul x k) x = x" (by taut b w ps c1 c2 l2 t2 t3))
				(d1 #"x = mz ∧ (finiteNat k ∧ word_power word_mod8 i k) → word_div x k x" (by exi d x))
				(c4 #"x = mz → pAdd (pMul x word_mod8) x = pAdd (pMul mz word_mod8) mz" (by congr))
				(l4 #"pAdd (pMul mz word_mod8) mz = mz" (by lia))
				(t4 #"pAdd (pMul x word_mod8) x = pAdd (pMul mz word_mod8) mz → pAdd (pMul mz word_mod8) mz = mz → pAdd (pMul x word_mod8) x = mz" Teqtr)
				(t5 #"pAdd (pMul x word_mod8) x = mz → x = mz → pAdd (pMul x word_mod8) x = x" (exp (mEqTrd anl (opsSym anr))))
				(q #"x = mz → finiteNat x ∧ pAdd (pMul x word_mod8) x = x" (by taut b w c4 l4 t4 t5))
				(q1 #"x = mz → paQuo x word_mod8 x" (by exi q x))
				(r #"x = mz → paRem x word_mod8 x" (by taut b w q1 (paRem x word_mod8 x)))
				(g #"x = mz ∧ (finiteNat k ∧ word_power word_mod8 i k) → finiteNat k ∧ finiteNat x ∧ word_power word_mod8 i k ∧ word_div x k x ∧ paRem x word_mod8 x" (by taut b w d1 r))
				(g1 #"x = mz ∧ (finiteNat k ∧ word_power word_mod8 i k) → ∃ k1 ∃ q2 (finiteNat k1 ∧ finiteNat q2 ∧ word_power word_mod8 i k1 ∧ word_div x k1 q2 ∧ paRem q2 word_mod8 x)" (by exi g k x))
				(o #"finiteNat x ∧ finiteNat i ∧ finiteNat x ∧ ((zEmpty i ∧ paRem x word_mod8 x) ∨ (¬ zEmpty i ∧ ∃ k1 ∃ q2 (finiteNat k1 ∧ finiteNat q2 ∧ word_power word_mod8 i k1 ∧ word_div x k1 q2 ∧ paRem q2 word_mod8 x))) → word_octet x i x" Lid)
				(by taut b w z g1 o)))
		(theorem F rm_zero_octet ((v b set) (bound i set)) #"v = mz ∧ b = mz → finiteNat i → word_octet v i b"
			(proof
				(h #"v = mz → finiteNat k ∧ word_power word_mod8 i k → finiteNat i → word_octet v i v" (!! rm_zero_octet0 i))
				(h1 #"finiteNat k ∧ word_power word_mod8 i k → v = mz → finiteNat i → word_octet v i v" (by taut h))
				(k1 #"∃ k (finiteNat k ∧ word_power word_mod8 i k) → v = mz → finiteNat i → word_octet v i v" (!! eex k h1))
				(p #"finiteNat i → ∃ k (finiteNat k ∧ word_power word_mod8 i k)" (ax_mp word_mod8Nat (!! word_powerFiniteTotal i k)))
				(e #"v = mz → b = mz → v = b" rm_same)
				(s #"v = b ↔ v =s b" mSetEq)
				(c #"v =s b → (word_octet v i v ↔ word_octet v i b)" (word_octetCong (La1i eqid) (La1i eqid) Lid))
				(by taut k1 p e s c)))
		(theorem F rm_word_zero ((v set) (bound i b set)) #"v = mz → word_below u8 i ∧ pair (pAdd u10 i) b ∈ raw_message_mem → word_octet v i b"
			(proof
				(m #"pair a b ∈ raw_message_mem ↔ b = mz ∧ (word_below u20 a ∧ ¬ paLT a u8)" rm_mem_at)
				(c #"pAdd u10 i = a → (pair (pAdd u10 i) b ∈ raw_message_mem ↔ pair a b ∈ raw_message_mem)" (by congr))
				(o #"v = mz ∧ b = mz → finiteNat i → word_octet v i b" (!! rm_zero_octet i))
				(w #"word_below u8 i → finiteNat i ∧ paLT i u8" Lid)
				(k #"pAdd u10 i = a → v = mz → word_below u8 i ∧ pair (pAdd u10 i) b ∈ raw_message_mem → word_octet v i b" (by taut m c o w))
				(k1 #"∃ a pAdd u10 i = a → v = mz → word_below u8 i ∧ pair (pAdd u10 i) b ∈ raw_message_mem → word_octet v i b" (!! eex a k))
				(x #"word_below u8 i → ∃ a pAdd u10 i = a" (!! rm_address a))
				(by taut k1 x)))
		# The init write of a word that `M` has
		(theorem F rm_first_word0 ((M A K W class) (a k v set) (bound i b set) (kw #"pMul u8 K = W") (y #"yb_bits W mz") (h #"v = mz → word_below K i ∧ pair (pAdd A i) b ∈ M → word_octet v i b"))
			#"a = A → k = K → v = mz → rr_first M (ym_word A K) v"
			(proof
				(e #"a = A ∧ k = K → ym_word a k = ym_word A K" (by congr))
				(e1 #"ym_word a k = ym_word A K → ym_word A K = ym_word a k" Teqcom)
				(y1 #"k = K → pMul u8 k = pMul u8 K" (by congr))
				(y2 #"pMul u8 k = pMul u8 K → pMul u8 K = W → pMul u8 k = W" Teqtr)
				(y3 #"pMul u8 k = W ∧ v = mz → (yb_bits (pMul u8 k) v ↔ yb_bits W mz)" (by congr))
				(c #"a = A ∧ k = K → (word_below k i ∧ pair (pAdd a i) b ∈ M ↔ word_below K i ∧ pair (pAdd A i) b ∈ M)" (by congr))
				(g0 #"(a = A ∧ k = K) ∧ v = mz → (word_below k i ∧ pair (pAdd a i) b ∈ M → word_octet v i b)" (by taut c h))
				(g1 #"(a = A ∧ k = K) ∧ v = mz → ∀ i ∀ b (word_below k i ∧ pair (pAdd a i) b ∈ M → word_octet v i b)" (!! iald i (!! iald b g0)))
				(g #"(a = A ∧ k = K) ∧ v = mz → ym_word A K = ym_word a k ∧ yb_bits (pMul u8 k) v ∧ ∀ i ∀ b (word_below k i ∧ pair (pAdd a i) b ∈ M → word_octet v i b)" (by taut e e1 y1 y2 y3 kw y g1))
				(g2 #"(a = A ∧ k = K) ∧ v = mz → ∃ a1 ∃ k1 (ym_word A K = ym_word a1 k1 ∧ yb_bits (pMul u8 k1) v ∧ ∀ i ∀ b (word_below k1 i ∧ pair (pAdd a1 i) b ∈ M → word_octet v i b))" (by exi g a k))
				(f #"∃ a1 ∃ k1 (ym_word A K = ym_word a1 k1 ∧ yb_bits (pMul u8 k1) v ∧ ∀ i ∀ b (word_below k1 i ∧ pair (pAdd a1 i) b ∈ M → word_octet v i b)) → ∃ a1 (ym_word A K = ym_octet a1 ∧ (bytes_at M a1 v ∨ (¬ value_defined M a1 ∧ word_below word_mod8 v))) ∨ ∃ a1 ∃ k1 (ym_word A K = ym_word a1 k1 ∧ yb_bits (pMul u8 k1) v ∧ ∀ i ∀ b (word_below k1 i ∧ pair (pAdd a1 i) b ∈ M → word_octet v i b)) ∨ (ym_word A K = ym_space ∧ v = ym_domain M) ∨ (ym_word A K = ym_io ∧ v = mz)" (by taut))
				(f1 #"∃ a1 ∃ k1 (ym_word A K = ym_word a1 k1 ∧ yb_bits (pMul u8 k1) v ∧ ∀ i ∀ b (word_below k1 i ∧ pair (pAdd a1 i) b ∈ M → word_octet v i b)) → rr_first M (ym_word A K) v" f)
				(by taut g2 f1)))
		(theorem F rm_first_word ((v set)) #"v = mz → rr_first raw_message_mem (ym_word u10 u8) v"
			(put-sets '((a . rm_set16) (k . raw_set8)) '(!! rm_first_word0 i b rg_word_width io_bits_zero (!! rm_word_zero i b))))
		(theorem F rm_mem8 () #"pair u8 mz ∈ raw_message_mem"
			(proof
				(m #"pair a v ∈ raw_message_mem ↔ v = mz ∧ (word_below u20 a ∧ ¬ paLT a u8)" rm_mem_at)
				(b #"a = u8 → word_below u20 a" (rg_below tu8 (by lia)))
				(l #"¬ paLT u8 u8" (by lia))
				(c #"a = u8 → (paLT a u8 ↔ paLT u8 u8)" (by congr))
				(e #"a = u8 ∧ v = mz → (pair a v ∈ raw_message_mem ↔ pair u8 mz ∈ raw_message_mem)" (by congr))
				(k #"a = u8 → v = mz → pair u8 mz ∈ raw_message_mem" (by taut m b l c e))
				(ax_mp raw_set0 (!! eex v (ax_mp raw_set8 (!! eex a k))))))
		(theorem F rm_init () #"ym_init raw_message_graph raw_message_mem"
			`(!! rr_init x v
				,(each-event message
					(λ (id)
						(cond
							((= id 0) `(!! rr_init_yes v ,(ev message 0) raw_set0 (rr_first_octet raw_set8 rm_mem8)))
							((= id 1) `(!! rr_init_yes v ,(ev message 1) raw_set0 rm_first_word))
							(else `(rr_init_no ,(lit message "init" id))))))))
		(theorem F rm_word_no_space ((A K class)) #"¬ ym_word A K = ym_space"
			(proof (n #"¬ ms mz = ms (ms mz)" (by lia)) (k #"¬ pair (ms mz) (pair A K) = ym_space" (rg_no_space n)) k))
		(define (in-word? id) (or (= id 1) (= id 4) (= id 8)))
		(define (no-space id) (if (in-word? id) 'rm_word_no_space 'rg_octet_no_space))
		(theorem F rm_no_space ((x set)) #"x ∈ ex_E raw_message_graph → ¬ ex_loc raw_message_graph x = ym_space"
			(each-event message (λ (id) `(rr_loc_not ,(ev message id) ,(no-space id)))))
		(theorem F rm_ever () #"ym_ever raw_message_graph raw_message_mem = raw_message_mem" '(!! rr_ever x rm_no_space))
		# --The 2 threads
		(theorem F rm_word_access ((O class)) #"ym_access u10 u8 u8 O"
			(proof
				(f #"pNat n → finiteNat n" lit_fin)
				(n1 #"n = u2 → (pNat n ↔ pNat u2)" (by congr))
				(n2 #"pNat u2" (by lia))
				(m1 #"n = u2 → pMul u8 n = pMul u8 u2" (by congr))
				(m2 #"pMul u8 u2 = u10" (by lia))
				(m3 #"pMul u8 n = pMul u8 u2 → pMul u8 u2 = u10 → pMul u8 n = u10" Teqtr)
				(m4 #"pMul u8 n = u10 → u10 = pMul u8 n" Teqcom)
				(g #"n = u2 → finiteNat n ∧ u10 = pMul u8 n" (by taut f n1 n2 m1 m2 m3 m4))
				(g2 #"n = u2 → ∃ m (finiteNat m ∧ u10 = pMul u8 m)" (by exi g n))
				(g3 #"∃ m (finiteNat m ∧ u10 = pMul u8 m)" (ax_mp raw_set2 (!! eex n g2)))
				(l #"¬ paLT word_mod64 (pAdd u10 u8)" (by lia))
				(e #"u8 = u8" mEqId)
				(s #"u8 = u8 → ym_size u8" orr)
				(r #"(ym_size u8 ∧ ym_size u8) ∧ (¬ O = ord_na → u8 = u8) ∧ ∃ m (finiteNat m ∧ u10 = pMul u8 m) ∧ ¬ paLT word_mod64 (pAdd u10 u8) → ym_access u10 u8 u8 O" Lid)
				(by taut g3 l e s r)))
		(theorem F rm_octet_width () #"pMul u8 u1 = u8" (proof (by lia)))
		(theorem F rm_na_store () #"ym_store_order ord_na" '(orl (orl mEqId)))
		(theorem F rm_na_load () #"ym_load_order ord_na" '(orl (orl mEqId)))
		(theorem F rm_rel_store () #"ym_store_order ord_rel" '(orr mEqId))
		(theorem F rm_acq_load () #"ym_load_order ord_acq" '(orr mEqId))
		(def F local rm_send2 () class #"adjoin_class raw_names0 (pair u2 (pr (yb_bv u40) u10))")
		(def F local rm_send () class #"adjoin_class rm_send2 (pair (Tb1 u1) (pr (yb_bv u40) u1))")
		(theorem F rm_send2_pairs () #"raw_pairs rm_send2" '(raw_pairs_adjoin raw_set2 raw_pr_set raw_ps0))
		(theorem F rm_send2_set () #"is_set rm_send2" '(ax_mp raw_is0 ym_adjoin_set))
		(theorem F rm_send2_new () #"raw_absent rm_send2 (Tb1 u1)" '(raw_absent_adjoin (raw_absent_adjoin (raw_absent_adjoin raw_absent_none raw_ne03) raw_ne13) raw_ne23))
		(theorem F rm_send_set () #"is_set rm_send" '(ax_mp rm_send2_set ym_adjoin_set))
		(def F local rm_flag () class #"ym_action (ym_label kind_write (ym_word u10 u8) ord_rel u1) empty_class empty_class empty_class")
		(def F local rm_sent () class #"adjoin_class raw_actions1 (pair u1 rm_flag)")
		(theorem F rm_send_at0 () #"yb_at rm_send mz (yb_bv u40) u8" (proof (a #"pr mz (pr (yb_bv u40) u8) ∈ rm_send" (raw_still (raw_still (raw_still (raw_last ym_pair_set))))) a))
		(theorem F rm_send_at1 () #"yb_at rm_send u1 (yb_bv u8) u1" (proof (a #"pr u1 (pr (yb_bv u8) u1) ∈ rm_send" (raw_still (raw_still (raw_last ym_pair_set)))) a))
		(theorem F rm_send_at2 () #"yb_at rm_send u2 (yb_bv u40) u10" (proof (a #"pr u2 (pr (yb_bv u40) u10) ∈ rm_send" (raw_still (raw_last ym_pair_set))) a))
		(theorem F rm_send_at3 () #"yb_at rm_send (Tb1 u1) (yb_bv u40) u1" (proof (a #"pr (Tb1 u1) (pr (yb_bv u40) u1) ∈ rm_send" (raw_last ym_pair_set)) a))
		(theorem F rm_sends ((P L B class)) #"pr B (pr mz raw_send_block) ∈ P → raw_here P L raw_message_mem B rm_send empty_class empty_class mz rm_sent u2 mz"
			(proof
				(a #"pr B (pr mz raw_send_block) ∈ P → raw_here P L raw_message_mem B empty_class empty_class empty_class mz empty_class mz raw_send_block" (raw_here_start raw_pr_set))
				(a2 #"raw_here P L raw_message_mem B empty_class empty_class empty_class mz empty_class mz raw_send_block → raw_here P L raw_message_mem B empty_class empty_class empty_class mz empty_class mz (yb_let mz (yb_const u40 u8) (yb_let u1 (yb_const u8 u1) (yb_let u2 (yb_const u40 u10) (yb_let (Tb1 u1) (yb_const u40 u1) (yb_do (ym_store mz u1 u1 u1 ord_na) (yb_do (ym_store u2 u8 u8 (Tb1 u1) ord_rel) mz))))))" Lid)
				(b #"raw_here P L raw_message_mem B empty_class empty_class empty_class mz empty_class mz (yb_let mz (yb_const u40 u8) (yb_let u1 (yb_const u8 u1) (yb_let u2 (yb_const u40 u10) (yb_let (Tb1 u1) (yb_const u40 u1) (yb_do (ym_store mz u1 u1 u1 ord_na) (yb_do (ym_store u2 u8 u8 (Tb1 u1) ord_rel) mz)))))) → raw_here P L raw_message_mem B raw_names1 empty_class empty_class mz empty_class mz (yb_let u1 (yb_const u8 u1) (yb_let u2 (yb_const u40 u10) (yb_let (Tb1 u1) (yb_const u40 u1) (yb_do (ym_store mz u1 u1 u1 ord_na) (yb_do (ym_store u2 u8 u8 (Tb1 u1) ord_rel) mz)))))"
					(rr_const empty_is_set empty_is_set empty_is_set raw_set0 raw_set0 raw_set40 raw_set8 raw_pr_set raw_pairs_none raw_absent_none raw_pairs_none raw_absent_none raw_bits_address))
				(c #"raw_here P L raw_message_mem B raw_names1 empty_class empty_class mz empty_class mz (yb_let u1 (yb_const u8 u1) (yb_let u2 (yb_const u40 u10) (yb_let (Tb1 u1) (yb_const u40 u1) (yb_do (ym_store mz u1 u1 u1 ord_na) (yb_do (ym_store u2 u8 u8 (Tb1 u1) ord_rel) mz))))) → raw_here P L raw_message_mem B raw_names0 empty_class empty_class mz empty_class mz (yb_let u2 (yb_const u40 u10) (yb_let (Tb1 u1) (yb_const u40 u1) (yb_do (ym_store mz u1 u1 u1 ord_na) (yb_do (ym_store u2 u8 u8 (Tb1 u1) ord_rel) mz))))"
					(rr_const raw_is1 empty_is_set empty_is_set raw_set0 raw_set1 raw_set8 raw_set1 raw_pr_set raw_ps1 raw_new1 raw_pairs_none raw_absent_none raw_bits_octet))
				(d #"raw_here P L raw_message_mem B raw_names0 empty_class empty_class mz empty_class mz (yb_let u2 (yb_const u40 u10) (yb_let (Tb1 u1) (yb_const u40 u1) (yb_do (ym_store mz u1 u1 u1 ord_na) (yb_do (ym_store u2 u8 u8 (Tb1 u1) ord_rel) mz)))) → raw_here P L raw_message_mem B rm_send2 empty_class empty_class mz empty_class mz (yb_let (Tb1 u1) (yb_const u40 u1) (yb_do (ym_store mz u1 u1 u1 ord_na) (yb_do (ym_store u2 u8 u8 (Tb1 u1) ord_rel) mz)))"
					(rr_const raw_is0 empty_is_set empty_is_set raw_set0 raw_set2 raw_set40 rm_set16 raw_pr_set raw_ps0 raw_new2 raw_pairs_none raw_absent_none rm_bits16))
				(e #"raw_here P L raw_message_mem B rm_send2 empty_class empty_class mz empty_class mz (yb_let (Tb1 u1) (yb_const u40 u1) (yb_do (ym_store mz u1 u1 u1 ord_na) (yb_do (ym_store u2 u8 u8 (Tb1 u1) ord_rel) mz))) → raw_here P L raw_message_mem B rm_send empty_class empty_class mz empty_class mz (yb_do (ym_store mz u1 u1 u1 ord_na) (yb_do (ym_store u2 u8 u8 (Tb1 u1) ord_rel) mz))"
					(rr_const rm_send2_set empty_is_set empty_is_set raw_set0 raw_set3 raw_set40 raw_set1 raw_pr_set rm_send2_pairs rm_send2_new raw_pairs_none raw_absent_none raw_bits_word))
				(f0 #"raw_stores raw_message_mem rm_send empty_class empty_class mz u1 u1 u1 ord_na u8 u1 (bytes_one raw_wrote) u1"
					(rr_stores rm_octet_width rm_send_at0 rm_send_at1 raw_access (ax_mp rm_defined8 raw_mapped) rm_na_store raw_bits_octet raw_no_deps raw_no_deps (raw_octet_actions tu8)))
				(f #"raw_here P L raw_message_mem B rm_send empty_class empty_class mz empty_class mz (yb_do (ym_store mz u1 u1 u1 ord_na) (yb_do (ym_store u2 u8 u8 (Tb1 u1) ord_rel) mz)) → raw_here P L raw_message_mem B rm_send empty_class empty_class mz raw_actions1 u1 (yb_do (ym_store u2 u8 u8 (Tb1 u1) ord_rel) mz)"
					(rr_store rm_send_set empty_is_set empty_is_set raw_pr_set raw_set0 raw_set1 raw_set1 raw_set1 raw_set0 raw_set8 raw_set1 ym_action_set pZeroNat rr_add0 raw_pairs_none f0))
				(g0 #"raw_stores raw_message_mem rm_send empty_class empty_class u2 u8 u8 (Tb1 u1) ord_rel u10 u1 (bytes_one rm_flag) u1"
					(rr_stores rg_word_width rm_send_at2 rm_send_at3 rm_word_access rm_mapped rm_rel_store raw_bits_word raw_no_deps raw_no_deps (rg_word_action rg_rel_atomic)))
				(g #"raw_here P L raw_message_mem B rm_send empty_class empty_class mz raw_actions1 u1 (yb_do (ym_store u2 u8 u8 (Tb1 u1) ord_rel) mz) → raw_here P L raw_message_mem B rm_send empty_class empty_class mz rm_sent u2 mz"
					(rr_store rm_send_set empty_is_set raw_isa1 raw_set0 raw_set2 raw_set8 raw_set8 raw_set3 rg_rel_set rm_set16 raw_set1 ym_action_set tu1 rr_add1 (raw_pairs_adjoin raw_set0 ym_action_set raw_pairs_none) g0))
				(by taut a a2 b c d e f g)))
		(def F local rm_receive1 () class #"adjoin_class empty_class (pair mz (pr (yb_bv u40) u10))")
		(def F local rm_receive2 () class #"adjoin_class rm_receive1 (pair u1 (pr (yb_bv u40) u8))")
		(def F local rm_receive3 () class #"adjoin_class rm_receive2 (pair u2 (pr (yb_bv u40) u1))")
		(def F local rm_receive () class #"adjoin_class rm_receive3 (pair (Tb1 u1) (pr (yb_bv u8) u1))")
		(def F local rm_deps1 () class #"adjoin_class empty_class (pair u2 mz)")
		(def F local rm_deps () class #"adjoin_class rm_deps1 (pair (Tb1 u1) u1)")
		(def F local rm_seen () class #"ym_action (ym_label kind_read (ym_word u10 u8) ord_acq u1) empty_class empty_class empty_class")
		(def F local rm_received1 () class #"adjoin_class empty_class (pair mz rm_seen)")
		(def F local rm_received () class #"adjoin_class rm_received1 (pair u1 raw_read)")
		(theorem F rm_is1 () #"is_set rm_receive1" '(ax_mp empty_is_set ym_adjoin_set))
		(theorem F rm_is2 () #"is_set rm_receive2" '(ax_mp rm_is1 ym_adjoin_set))
		(theorem F rm_is3 () #"is_set rm_receive3" '(ax_mp rm_is2 ym_adjoin_set))
		(theorem F rm_is4 () #"is_set rm_receive" '(ax_mp rm_is3 ym_adjoin_set))
		(theorem F rm_isd1 () #"is_set rm_deps1" '(ax_mp empty_is_set ym_adjoin_set))
		(theorem F rm_isd () #"is_set rm_deps" '(ax_mp rm_isd1 ym_adjoin_set))
		(theorem F rm_isr1 () #"is_set rm_received1" '(ax_mp empty_is_set ym_adjoin_set))
		(theorem F rm_isr () #"is_set rm_received" '(ax_mp rm_isr1 ym_adjoin_set))
		(theorem F rm_ps1 () #"raw_pairs rm_receive1" '(raw_pairs_adjoin raw_set0 raw_pr_set raw_pairs_none))
		(theorem F rm_ps2 () #"raw_pairs rm_receive2" '(raw_pairs_adjoin raw_set1 raw_pr_set rm_ps1))
		(theorem F rm_ps3 () #"raw_pairs rm_receive3" '(raw_pairs_adjoin raw_set2 raw_pr_set rm_ps2))
		(theorem F rm_psd1 () #"raw_pairs rm_deps1" '(raw_pairs_adjoin raw_set2 raw_set0 raw_pairs_none))
		(theorem F rm_psr1 () #"raw_pairs rm_received1" '(raw_pairs_adjoin raw_set0 ym_action_set raw_pairs_none))
		(theorem F rm_new1 () #"raw_absent rm_receive1 u1" '(raw_absent_adjoin raw_absent_none raw_ne01))
		(theorem F rm_new2 () #"raw_absent rm_receive2 u2" '(raw_absent_adjoin (raw_absent_adjoin raw_absent_none raw_ne02) raw_ne12))
		(theorem F rm_new3 () #"raw_absent rm_receive3 (Tb1 u1)" '(raw_absent_adjoin (raw_absent_adjoin (raw_absent_adjoin raw_absent_none raw_ne03) raw_ne13) raw_ne23))
		(theorem F rm_newd () #"raw_absent rm_deps1 (Tb1 u1)" '(raw_absent_adjoin raw_absent_none raw_ne23))
		(theorem F rm_receive_at0 () #"yb_at rm_receive2 mz (yb_bv u40) u10" (proof (a #"pr mz (pr (yb_bv u40) u10) ∈ rm_receive2" (raw_still (raw_last ym_pair_set))) a))
		(theorem F rm_receive_at1 () #"yb_at rm_receive3 u1 (yb_bv u40) u8" (proof (a #"pr u1 (pr (yb_bv u40) u8) ∈ rm_receive3" (raw_still (raw_last ym_pair_set))) a))
		(theorem F rm_receives ((P L B class)) #"pr B (pr mz raw_receive_block) ∈ P → raw_here P L raw_message_mem B rm_receive rm_deps empty_class mz rm_received u2 mz"
			(proof
				(a #"pr B (pr mz raw_receive_block) ∈ P → raw_here P L raw_message_mem B empty_class empty_class empty_class mz empty_class mz raw_receive_block" (raw_here_start raw_pr_set))
				(a2 #"raw_here P L raw_message_mem B empty_class empty_class empty_class mz empty_class mz raw_receive_block → raw_here P L raw_message_mem B empty_class empty_class empty_class mz empty_class mz (yb_let mz (yb_const u40 u10) (yb_let u1 (yb_const u40 u8) (yb_let u2 (ym_load mz u8 u8 ord_acq) (yb_let (Tb1 u1) (ym_load u1 u1 u1 ord_na) mz))))" Lid)
				(b #"raw_here P L raw_message_mem B empty_class empty_class empty_class mz empty_class mz (yb_let mz (yb_const u40 u10) (yb_let u1 (yb_const u40 u8) (yb_let u2 (ym_load mz u8 u8 ord_acq) (yb_let (Tb1 u1) (ym_load u1 u1 u1 ord_na) mz)))) → raw_here P L raw_message_mem B rm_receive1 empty_class empty_class mz empty_class mz (yb_let u1 (yb_const u40 u8) (yb_let u2 (ym_load mz u8 u8 ord_acq) (yb_let (Tb1 u1) (ym_load u1 u1 u1 ord_na) mz)))"
					(rr_const empty_is_set empty_is_set empty_is_set raw_set0 raw_set0 raw_set40 rm_set16 raw_pr_set raw_pairs_none raw_absent_none raw_pairs_none raw_absent_none rm_bits16))
				(c #"raw_here P L raw_message_mem B rm_receive1 empty_class empty_class mz empty_class mz (yb_let u1 (yb_const u40 u8) (yb_let u2 (ym_load mz u8 u8 ord_acq) (yb_let (Tb1 u1) (ym_load u1 u1 u1 ord_na) mz))) → raw_here P L raw_message_mem B rm_receive2 empty_class empty_class mz empty_class mz (yb_let u2 (ym_load mz u8 u8 ord_acq) (yb_let (Tb1 u1) (ym_load u1 u1 u1 ord_na) mz))"
					(rr_const rm_is1 empty_is_set empty_is_set raw_set0 raw_set1 raw_set40 raw_set8 raw_pr_set rm_ps1 rm_new1 raw_pairs_none raw_absent_none raw_bits_address))
				(d0 #"raw_loads raw_message_mem rm_receive2 empty_class empty_class mz u8 u8 ord_acq u10 u1 (bytes_one rm_seen) u1"
					(rr_loads rg_word_width rm_receive_at0 rm_word_access rm_mapped rm_acq_load raw_bits_word raw_no_deps (rg_word_action rg_acq_atomic)))
				(d #"raw_here P L raw_message_mem B rm_receive2 empty_class empty_class mz empty_class mz (yb_let u2 (ym_load mz u8 u8 ord_acq) (yb_let (Tb1 u1) (ym_load u1 u1 u1 ord_na) mz)) → raw_here P L raw_message_mem B rm_receive3 rm_deps1 empty_class mz rm_received1 u1 (yb_let (Tb1 u1) (ym_load u1 u1 u1 ord_na) mz)"
					(rr_load rm_is2 empty_is_set empty_is_set raw_pr_set raw_set2 raw_set0 raw_set8 raw_set8 rg_acq_set rm_set16 raw_set1 ym_action_set pZeroNat rr_add0 rg_word_width rm_ps2 rm_new2 raw_pairs_none raw_absent_none raw_pairs_none d0))
				(n #"¬ u1 = u2" (by lia))
				(e0 #"raw_loads raw_message_mem rm_receive3 rm_deps1 empty_class u1 u1 u1 ord_na u8 u1 (bytes_one raw_read) u1"
					(rr_loads rm_octet_width rm_receive_at1 raw_access (ax_mp rm_defined8 raw_mapped) rm_na_load raw_bits_octet (at_deps_other raw_set2 raw_set0 raw_set1 n) (raw_octet_actions tu8)))
				(e #"raw_here P L raw_message_mem B rm_receive3 rm_deps1 empty_class mz rm_received1 u1 (yb_let (Tb1 u1) (ym_load u1 u1 u1 ord_na) mz) → raw_here P L raw_message_mem B rm_receive rm_deps empty_class mz rm_received u2 mz"
					(rr_load rm_is3 rm_isd1 rm_isr1 raw_set0 raw_set3 raw_set1 raw_set1 raw_set1 raw_set0 raw_set8 raw_set1 ym_action_set tu1 rr_add1 rm_octet_width rm_ps3 rm_new3 rm_psd1 rm_newd rm_psr1 e0))
				(by taut a a2 b c d e)))
		(define F (add-fits F message 'rm_fits1 1 "rm_sent" '(2 4) '()))
		(define F (add-fits F message 'rm_fits2 2 "rm_received" '(8 16) '()))
		(define two-set '(ax_mp (ax_mp empty_is_set ym_adjoin_set) ym_adjoin_set))
		(theorem F rm_thread1 ((bound s set)) #"∃ s ym_thread_at raw_message_prog raw_message_layout raw_message_mem raw_message_graph u1 mz s"
			`(!! rr_end s (ax_mp rm_has_send rm_sends) rm_fits1 rm_send_set empty_is_set empty_is_set raw_set0 (ax_mp raw_isa1 ym_adjoin_set) raw_set2 raw_set0 ,two-set))
		(theorem F rm_thread2 ((bound s set)) #"∃ s ym_thread_at raw_message_prog raw_message_layout raw_message_mem raw_message_graph u2 u1 s"
			`(!! rr_end s (ax_mp rm_has_receive rm_receives) rm_fits2 rm_is4 rm_isd empty_is_set raw_set0 rm_isr raw_set2 raw_set0 ,two-set))
		(theorem F pub raw_message_run () #"ym_runs raw_message_prog raw_message_layout raw_message_threads raw_message_mem raw_message_graph"
			`(!! rr_runs t x b s rmg_consistent rm_init rmg_f15
				,(each-event message
					(λ (id)
						(cond
							((< id 2) `(rr_thread_init ,(ev message id)))
							((< id 8) `(!! rr_thread_has b ,(ev message id) raw_set0 (lg_still (lg_last ym_pair_set))))
							(else `(!! rr_thread_has b ,(ev message id) raw_set1 (lg_last ym_pair_set))))))
				,(chain-cases '((1 . 0) (2 . 1))
					(λ (p) (if (= (car p) 1) '(!! rr_thread s rg_ne10 (!! rr_same_ever s rm_ever (!! rm_thread1 s))) '(!! rr_thread s rr_ne20 (!! rr_same_ever s rm_ever (!! rm_thread2 s))))))))
		# --No undefined behaviour of the graph
		(theorem F pub raw_message_no_ub () #"¬ raw_ub raw_message_graph" 'rmg_no_ub)
		(theorem F rm_loc_is ((G A T K L O V X class) (x set) (he #"le_event G A T K L O V X")) #"x = A → ex_loc G x = L"
			(proof
				(c #"x = A → ex_loc G x = ex_loc G A" (by congr))
				(t #"ex_loc G x = ex_loc G A → ex_loc G A = L → ex_loc G x = L" Teqtr)
				(by taut he c t (le_event G A T K L O V X))))
		(theorem F rm_places ((x set)) #"x ∈ ex_E raw_message_graph → ex_loc raw_message_graph x = ym_octet u8 ∨ ex_loc raw_message_graph x = ym_word u10 u8"
			(each-event message (λ (id) `(,(if (in-word? id) 'orrd 'orld) (rm_loc_is ,(ev message id))))))
		(theorem F rm_own_place ((x set)) #"raw_own raw_message_graph x → ex_loc raw_message_graph x = ym_octet u8 ∨ ex_loc raw_message_graph x = ym_word u10 u8"
			(proof
				(s #"ex_access raw_message_graph ⊆ ex_E raw_message_graph → x ∈ ex_access raw_message_graph → x ∈ ex_E raw_message_graph" sub_mem)
				(e #"ex_access raw_message_graph ⊆ ex_E raw_message_graph" ex_access_sub)
				(p #"x ∈ ex_E raw_message_graph → ex_loc raw_message_graph x = ym_octet u8 ∨ ex_loc raw_message_graph x = ym_word u10 u8" rm_places)
				(by taut s e p (raw_own raw_message_graph x))))
		(theorem F rm_octet_is ((L class) (b set)) #"L = ym_octet u8 → L = ym_octet b → b = u8"
			(proof
				(t #"L = ym_octet b → L = ym_octet u8 → ym_octet b = ym_octet u8" Teqtr3)
				(i #"pair mz b = pair mz u8 → b = u8" (rg_pair_right raw_set8 raw_set0 raw_set0))
				(i1 #"ym_octet b = ym_octet u8 → b = u8" i)
				(by taut t i1)))
		(theorem F rm_word_is ((L class) (a k set)) #"L = ym_word u10 u8 → L = ym_word a k → a = u10 ∧ k = u8"
			(proof
				(t #"L = ym_word a k → L = ym_word u10 u8 → ym_word a k = ym_word u10 u8" Teqtr3)
				(i #"pair (ms mz) (pair a k) = pair (ms mz) (pair u10 u8) → ms mz = ms mz ∧ pair a k = pair u10 u8"
					(pair_inj (raw_nat_set (ax_mp pZeroNat pSuccNat)) ym_pair_set (raw_nat_set (ax_mp pZeroNat pSuccNat)) ym_pair_set))
				(i1 #"ym_word a k = ym_word u10 u8 → ms mz = ms mz ∧ pair a k = pair u10 u8" i)
				(j #"pair a k = pair u10 u8 → a = u10 ∧ k = u8" (pair_inj set_is_set set_is_set rm_set16 raw_set8))
				(by taut t i1 j)))
		(theorem F rm_octet_no_word ((L class) (a k set)) #"L = ym_octet u8 → ¬ L = ym_word a k"
			(proof
				(t #"L = ym_octet u8 → L = ym_word a k → ym_octet u8 = ym_word a k" Teqtr3)
				(n #"¬ ym_octet u8 = ym_word a k" (rm_apart raw_set8 set_is_set))
				(by taut t n)))
		(theorem F rm_word_no_octet ((L class) (b set)) #"L = ym_word u10 u8 → ¬ L = ym_octet b"
			(proof
				(t #"L = ym_word u10 u8 → L = ym_octet b → ym_word u10 u8 = ym_octet b" Teqtr3)
				(n #"¬ ym_word u10 u8 = ym_octet b" (rm_apart_com set_is_set rm_set16))
				(by taut t n)))
		(theorem F rm_before ((a b set)) #"b = u8 ∧ a = u10 → paLT b a"
			(proof
				(c #"b = u8 ∧ a = u10 → (paLT b a ↔ paLT u8 u10)" (by congr))
				(l #"paLT u8 u10" (by lia))
				(by taut c l)))
		(theorem F rm_no_overlap_of ((h wff) (A B class) (bound a k b n set) (h1 #"h → A = ym_octet b ∧ B = ym_word a k → paLT b a") (h2 #"h → A = ym_word a k ∧ B = ym_octet b → paLT b a")
				(h3 #"h → A = ym_word a k ∧ B = ym_word b n → ¬ T."))
			#"h → ¬ ym_overlap A B"
			(proof
				(f #"h → (((A = ym_octet b ∧ B = ym_word a k) ∨ (A = ym_word a k ∧ B = ym_octet b)) ∧ (¬ paLT b a ∧ paLT b (pAdd a k)) → ¬ T.)" (by taut h1 h2))
				(f1 #"h → (∃ a ∃ k ∃ b (((A = ym_octet b ∧ B = ym_word a k) ∨ (A = ym_word a k ∧ B = ym_octet b)) ∧ (¬ paLT b a ∧ paLT b (pAdd a k))) → ¬ T.)" (!! opsElim a (!! opsElim k (!! opsElim b f))))
				(g #"h → ((A = ym_word a k ∧ B = ym_word b n) ∧ (¬ A = B ∧ (paLT a (pAdd b n) ∧ paLT b (pAdd a k))) → ¬ T.)" (by taut h3))
				(g1 #"h → (∃ a ∃ k ∃ b ∃ n ((A = ym_word a k ∧ B = ym_word b n) ∧ (¬ A = B ∧ (paLT a (pAdd b n) ∧ paLT b (pAdd a k)))) → ¬ T.)" (!! opsElim a (!! opsElim k (!! opsElim b (!! opsElim n g)))))
				(d #"ym_overlap A B → ∃ a ∃ k ∃ b (((A = ym_octet b ∧ B = ym_word a k) ∨ (A = ym_word a k ∧ B = ym_octet b)) ∧ (¬ paLT b a ∧ paLT b (pAdd a k))) ∨ ∃ a ∃ k ∃ b ∃ n ((A = ym_word a k ∧ B = ym_word b n) ∧ (¬ A = B ∧ (paLT a (pAdd b n) ∧ paLT b (pAdd a k))))" Lid)
				(by taut f1 g1 d)))
		(theorem F rm_overlap_cases ((L M class) (a k b n set))
			#"L = ym_octet u8 ∧ M = ym_word u10 u8 → (L = ym_octet b ∧ M = ym_word a k → paLT b a) ∧ ¬ L = ym_word a k ∧ ¬ L = ym_word b n ∧ ¬ M = ym_octet b"
			(proof
				(o1 #"L = ym_octet u8 → L = ym_octet b → b = u8" rm_octet_is)
				(o2 #"M = ym_word u10 u8 → M = ym_word a k → a = u10 ∧ k = u8" rm_word_is)
				(n1 #"L = ym_octet u8 → ¬ L = ym_word a k" rm_octet_no_word)
				(n2 #"M = ym_word u10 u8 → ¬ M = ym_octet b" rm_word_no_octet)
				(n3 #"L = ym_octet u8 → ¬ L = ym_word b n" rm_octet_no_word)
				(b1 #"b = u8 ∧ a = u10 → paLT b a" rm_before)
				(by taut o1 o2 n1 n2 n3 b1)))
		(theorem F rm_no_overlap ((L M class)) #"L = ym_octet u8 ∧ M = ym_word u10 u8 → ¬ ym_overlap L M"
			(proof
				(c #"L = ym_octet u8 ∧ M = ym_word u10 u8 → (L = ym_octet b ∧ M = ym_word a k → paLT b a) ∧ ¬ L = ym_word a k ∧ ¬ L = ym_word b n ∧ ¬ M = ym_octet b" rm_overlap_cases)
				(h1 #"L = ym_octet u8 ∧ M = ym_word u10 u8 → L = ym_octet b ∧ M = ym_word a k → paLT b a" (by taut c))
				(h2 #"L = ym_octet u8 ∧ M = ym_word u10 u8 → L = ym_word a k ∧ M = ym_octet b → paLT b a" (by taut c))
				(h3 #"L = ym_octet u8 ∧ M = ym_word u10 u8 → L = ym_word a k ∧ M = ym_word b n → ¬ T." (by taut c))
				(!! rm_no_overlap_of a k b n h1 h2 h3)))
		(theorem F rm_no_overlap_com ((L M class)) #"L = ym_octet u8 ∧ M = ym_word u10 u8 → ¬ ym_overlap M L"
			(proof
				(c #"L = ym_octet u8 ∧ M = ym_word u10 u8 → (L = ym_octet b ∧ M = ym_word a k → paLT b a) ∧ ¬ L = ym_word a k ∧ ¬ L = ym_word b n ∧ ¬ M = ym_octet b" rm_overlap_cases)
				(h1 #"L = ym_octet u8 ∧ M = ym_word u10 u8 → M = ym_octet b ∧ L = ym_word a k → paLT b a" (by taut c))
				(h2 #"L = ym_octet u8 ∧ M = ym_word u10 u8 → M = ym_word a k ∧ L = ym_octet b → paLT b a" (by taut c))
				(h3 #"L = ym_octet u8 ∧ M = ym_word u10 u8 → M = ym_word a k ∧ L = ym_word b n → ¬ T." (by taut c))
				(!! rm_no_overlap_of a k b n h1 h2 h3)))
		(theorem F rm_no_shared0 ((l m set)) #"l = ym_octet u8 → m = ym_word u10 u8 → ¬ related ym_shared (ym_octet u8) (ym_word u10 u8) ∧ ¬ related ym_shared (ym_word u10 u8) (ym_octet u8)"
			(proof
				(c1 #"x = l ∧ y = m → (ym_overlap x y ↔ ym_overlap l m)" (by congr))
				(c2 #"x = m ∧ y = l → (ym_overlap x y ↔ ym_overlap m l)" (by congr))
				(e1 #"related ym_shared l m ↔ ym_overlap l m" (!! related_relation x y c1))
				(e2 #"related ym_shared m l ↔ ym_overlap m l" (!! related_relation x y c2))
				(o1 #"l = ym_octet u8 ∧ m = ym_word u10 u8 → ¬ ym_overlap l m" rm_no_overlap)
				(o2 #"l = ym_octet u8 ∧ m = ym_word u10 u8 → ¬ ym_overlap m l" rm_no_overlap_com)
				(q1 #"l = ym_octet u8 ∧ m = ym_word u10 u8 → (related ym_shared l m ↔ related ym_shared (ym_octet u8) (ym_word u10 u8))" (by congr))
				(q2 #"l = ym_octet u8 ∧ m = ym_word u10 u8 → (related ym_shared m l ↔ related ym_shared (ym_word u10 u8) (ym_octet u8))" (by congr))
				(by taut e1 e2 o1 o2 q1 q2)))
		(theorem F rm_no_shared () #"¬ related ym_shared (ym_octet u8) (ym_word u10 u8) ∧ ¬ related ym_shared (ym_word u10 u8) (ym_octet u8)"
			(put-sets '((l . ym_pair_set) (m . ym_pair_set)) 'rm_no_shared0))
		(theorem F rm_apart_places ((A B class)) #"(A = ym_octet u8 ∨ A = ym_word u10 u8) ∧ (B = ym_octet u8 ∨ B = ym_word u10 u8) → ¬ raw_overlap ym_shared A B"
			(proof
				(n #"¬ related ym_shared (ym_octet u8) (ym_word u10 u8) ∧ ¬ related ym_shared (ym_word u10 u8) (ym_octet u8)" rm_no_shared)
				(s1 #"A = ym_octet u8 → B = ym_octet u8 → A = B" (exp (mEqTrd anl (opsSym anr))))
				(s2 #"A = ym_word u10 u8 → B = ym_word u10 u8 → A = B" (exp (mEqTrd anl (opsSym anr))))
				(c1 #"A = ym_octet u8 ∧ B = ym_word u10 u8 → (related ym_shared A B ↔ related ym_shared (ym_octet u8) (ym_word u10 u8))" (by congr))
				(c2 #"A = ym_octet u8 ∧ B = ym_word u10 u8 → (related ym_shared B A ↔ related ym_shared (ym_word u10 u8) (ym_octet u8))" (by congr))
				(c3 #"A = ym_word u10 u8 ∧ B = ym_octet u8 → (related ym_shared A B ↔ related ym_shared (ym_word u10 u8) (ym_octet u8))" (by congr))
				(c4 #"A = ym_word u10 u8 ∧ B = ym_octet u8 → (related ym_shared B A ↔ related ym_shared (ym_octet u8) (ym_word u10 u8))" (by congr))
				(by taut n s1 s2 c1 c2 c3 c4 (raw_overlap ym_shared A B))))
		(theorem F pub raw_message_no_reuse () #"¬ raw_reuse raw_message_graph ym_shared"
			(proof
				(px #"raw_own raw_message_graph x → ex_loc raw_message_graph x = ym_octet u8 ∨ ex_loc raw_message_graph x = ym_word u10 u8" rm_own_place)
				(py #"raw_own raw_message_graph y → ex_loc raw_message_graph y = ym_octet u8 ∨ ex_loc raw_message_graph y = ym_word u10 u8" rm_own_place)
				(a #"(ex_loc raw_message_graph x = ym_octet u8 ∨ ex_loc raw_message_graph x = ym_word u10 u8) ∧ (ex_loc raw_message_graph y = ym_octet u8 ∨ ex_loc raw_message_graph y = ym_word u10 u8) → ¬ raw_overlap ym_shared (ex_loc raw_message_graph x) (ex_loc raw_message_graph y)" rm_apart_places)
				(k #"raw_own raw_message_graph x ∧ raw_own raw_message_graph y → ¬ raw_overlap ym_shared (ex_loc raw_message_graph x) (ex_loc raw_message_graph y)" (by taut px py a))
				(ax_mp (!! ax_gen x (!! ax_gen y k)) (!! raw_apart_no_reuse x y))))
		(theorem F rm_window ((p k c set)) #"p = u10 ∧ k = u8 → c ∈ ym_window p k → value_defined raw_message_mem c"
			(proof
				(m #"c ∈ ym_window p k ↔ seq_win p k c" ma_window_at)
				(d #"seq_win p k c ↔ ∃ j (word_below k j ∧ pAdd p j = c)" Lbiid)
				(c1 #"p = u10 ∧ k = u8 → (word_below k j ∧ pAdd p j = c ↔ word_below u8 j ∧ pAdd u10 j = c)" (by congr))
				(v #"word_below u8 j ∧ pAdd u10 j = c → value_defined raw_message_mem c" rm_in_word)
				(f #"p = u10 ∧ k = u8 → (word_below k j ∧ pAdd p j = c → value_defined raw_message_mem c)" (by taut c1 v))
				(f1 #"p = u10 ∧ k = u8 → (∃ j (word_below k j ∧ pAdd p j = c) → value_defined raw_message_mem c)" (!! opsElim j f))
				(by taut m d f1)))
		(theorem F rm_touched ((a c set)) #"raw_own raw_message_graph a ∧ ym_touches raw_message_graph c a → value_defined raw_message_mem c"
			(proof
				(o #"raw_own raw_message_graph a → ex_loc raw_message_graph a = ym_octet u8 ∨ ex_loc raw_message_graph a = ym_word u10 u8" rm_own_place)
				(i1 #"ex_loc raw_message_graph a = ym_octet u8 → ex_loc raw_message_graph a = ym_octet c → c = u8" rm_octet_is)
				(i2 #"ex_loc raw_message_graph a = ym_word u10 u8 → ex_loc raw_message_graph a = ym_word p k → p = u10 ∧ k = u8" rm_word_is)
				(n1 #"ex_loc raw_message_graph a = ym_octet u8 → ¬ ex_loc raw_message_graph a = ym_word p k" rm_octet_no_word)
				(n2 #"ex_loc raw_message_graph a = ym_word u10 u8 → ¬ ex_loc raw_message_graph a = ym_octet c" rm_word_no_octet)
				(w #"p = u10 ∧ k = u8 → c ∈ ym_window p k → value_defined raw_message_mem c" rm_window)
				(d #"c = u8 → value_defined raw_message_mem c" rm_defined8_at)
				(f #"raw_own raw_message_graph a → (ex_loc raw_message_graph a = ym_word p k ∧ c ∈ ym_window p k → value_defined raw_message_mem c)" (by taut o i2 n1 w))
				(f1 #"raw_own raw_message_graph a → (∃ p ∃ k (ex_loc raw_message_graph a = ym_word p k ∧ c ∈ ym_window p k) → value_defined raw_message_mem c)" (!! opsElim p (!! opsElim k f)))
				(t #"ym_touches raw_message_graph c a → ex_loc raw_message_graph a = ym_octet c ∨ ∃ p ∃ k (ex_loc raw_message_graph a = ym_word p k ∧ c ∈ ym_window p k)" Lid)
				(by taut o i1 n2 d f1 t)))
		(theorem F pub raw_message_not_loose () #"¬ ym_loose raw_message_graph raw_message_mem"
			(proof
				(v #"raw_own raw_message_graph a ∧ ym_touches raw_message_graph c a → value_defined raw_message_mem c" rm_touched)
				(w #"u ∈ ex_W raw_message_graph ↔ u ∈ ex_E raw_message_graph ∧ ex_kind raw_message_graph u = kind_write" in_ex_W)
				(n #"u ∈ ex_E raw_message_graph → ¬ ex_loc raw_message_graph u = ym_space" rm_no_space)
				(m #"ym_unmaps raw_message_graph c u → (u ∈ ex_W raw_message_graph ∧ ex_loc raw_message_graph u = ym_space) ∧ ¬ c ∈ ex_val raw_message_graph u" Lid)
				(f #"ym_unmaps raw_message_graph c u → related (imm_hb raw_message_graph) a u" (by taut w n m))
				(f1 #"∀ u (ym_unmaps raw_message_graph c u → related (imm_hb raw_message_graph) a u)" (!! ax_gen u f))
				(l #"(value_defined raw_message_mem c ∧ ∀ u (ym_unmaps raw_message_graph c u → related (imm_hb raw_message_graph) a u)) ∨ ∃ s ((ym_maps raw_message_graph c s ∧ related (raw_seen raw_message_graph) s a) ∧ ∀ u (ym_unmaps raw_message_graph c u ∧ related (ex_mo raw_message_graph) s u → related (imm_hb raw_message_graph) a u)) → ym_live raw_message_graph raw_message_mem c a" Lid)
				(k #"raw_own raw_message_graph a ∧ ym_touches raw_message_graph c a → ym_live raw_message_graph raw_message_mem c a" (by taut v f1 l))
				(ax_mp (!! ax_gen a (!! ax_gen c k)) (!! raw_live_not_loose a c))))))
