(define-library (model memory litmus fresh)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model memory raw reuse) F) model/memory/raw/reuse:)
		(prefix (only (model memory exec finite_graph) F) model/memory/exec/finite_graph:)
		(prefix (only (model memory litmus eval) F) model/memory/litmus/eval:)
		(only (model memory litmus graph) each-two lit ev set-of ne not-related tid-of kind-of loc-of in? g-relation)
		(only (model memory litmus eval) litmus-graph litmus-related))
	(export F)
	(begin
		(define F (unit "model/memory/litmus/fresh"))
		(import-unit F model/memory/raw/reuse:F)
		(import-unit F model/memory/exec/finite_graph:F)
		(import-unit F model/memory/litmus/eval:F)
		(def F pub fresh_events () class
			#"put_node (put_node (put_node (put_node (put_node (put_node (put_node (put_node empty_class mz tid_init kind_write mz ord_rlx mz excl_no) u1 tid_init kind_write u1 ord_rlx mz excl_no) u2 tid_init kind_write u2 ord_rlx mz excl_no) u4 u1 kind_write mz ord_rlx mz excl_no) u8 u1 kind_write u1 ord_rlx u1 excl_no) u10 u1 kind_write u2 ord_rel u1 excl_no) u20 u2 kind_read u2 ord_rlx u1 excl_no) u40 u2 kind_read u1 ord_rlx u1 excl_no")
		(def F pub fresh_po () class
			#"put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po fresh_events mz u4) mz u8) mz u10) mz u20) mz u40) u1 u4) u1 u8) u1 u10) u1 u20) u1 u40) u2 u4) u2 u8) u2 u10) u2 u20) u2 u40) u4 u8) u4 u10) u8 u10) u20 u40")
		(def F pub fresh_graph () class #"put_addr (put_mo (put_mo (put_mo (put_rf (put_rf fresh_po u10 u20) u8 u40) mz u4) u1 u8) u2 u10) u20 u40")
		(def F pub fresh_overlap () class #"adjoin_class empty_class (pair mz u1)")
		# The graph for `litmus-graph`: the events with their thread, kind, location, value and order, then `po`, `rf`, `mo`,
		# `rmw`, which is empty, the data dependencies, empty too, those of the address, and those of control, empty
		(define fresh
			'("fresh_graph" "fshg"
				((0 0 w 0 0) (1 0 w 1 0) (2 0 w 2 0) (4 1 w 0 0) (8 1 w 1 1) (16 1 w 2 1 rel) (32 2 r 2 1) (64 2 r 1 1))
				((0 4) (0 8) (0 16) (0 32) (0 64) (1 4) (1 8) (1 16) (1 32) (1 64) (2 4) (2 8) (2 16) (2 32) (2 64) (4 8) (4 16) (8 16) (32 64))
				((16 32) (8 64))
				((0 4) (1 8) (2 16))
				()
				()
				((32 64))
				()))
		(define F (litmus-graph F fresh))
		(theorem F pub fresh_shape ()
			#"(related (ex_po fresh_graph) u4 u8 ∧ related (ex_po fresh_graph) u8 u10) ∧ (related (ex_rf fresh_graph) u10 u20 ∧ (related (imm_addr fresh_graph) u20 u40 ∧ related (ex_rf fresh_graph) u8 u40))"
			`(iani (iani ,(litmus-related fresh 'po 4 8) ,(litmus-related fresh 'po 8 16))
				(iani ,(litmus-related fresh 'rf 16 32) (iani ,(litmus-related fresh 'addr 32 64) ,(litmus-related fresh 'rf 8 64)))))
		(theorem F pub fresh_orders ()
			#"((ex_ord fresh_graph u4 = ord_rlx ∧ ex_ord fresh_graph u8 = ord_rlx) ∧ ex_ord fresh_graph u10 = ord_rel) ∧ (ex_ord fresh_graph u20 = ord_rlx ∧ ex_ord fresh_graph u40 = ord_rlx)"
			'(iani (iani (iani (ax_mp fshg_e4 le_event_ord) (ax_mp fshg_e8 le_event_ord)) (ax_mp fshg_e16 le_event_ord))
				(iani (ax_mp fshg_e32 le_event_ord) (ax_mp fshg_e64 le_event_ord))))
		(theorem F pub fresh_reads_one () #"ex_val fresh_graph u20 = u1 ∧ ex_val fresh_graph u40 = u1"
			'(iani (ax_mp fshg_e32 le_event_val) (ax_mp fshg_e64 le_event_val)))
		# --The locations, and which of them overlap
		(theorem F fsh_loc_at ((G A T K L O V X class) (h #"le_event G A T K L O V X")) #"ex_loc G A = L"
			(proof
				(u1 #"le_event G A T K L O V X ↔ A ∈ ex_E G ∧ ((ex_tid G A = T ∧ ex_kind G A = K) ∧ (ex_loc G A = L ∧ ex_ord G A = O)) ∧ (ex_val G A = V ∧ ex_excl G A = X)" Lbiid)
				(by taut h u1)))
		(theorem F fsh_loc ((G A T K L O V X class) (x set) (h #"le_event G A T K L O V X")) #"x = A → ex_loc G x = L"
			(proof
				(l1 #"ex_loc G A = L" (fsh_loc_at h))
				(c1 #"x = A → ex_loc G x = ex_loc G A" (by congr))
				(t1 #"ex_loc G x = ex_loc G A → ex_loc G A = L → ex_loc G x = L" Teqtr)
				(by taut l1 c1 t1)))
		(theorem F fsh_overlap_0_1 () #"related fresh_overlap mz u1" `(lg_last (pair_is_set ,(set-of 0) ,(set-of 1))))
		(theorem F fsh_no_0_2 () #"¬ related fresh_overlap mz u2"
			`(lg_absent (pair_is_set ,(set-of 0) ,(set-of 2)) lg_none (lg_pair_right ,(set-of 0) ,(set-of 2) ,(set-of 0) ,(set-of 1) ,(ne fresh 2 1))))
		(theorem F fsh_no_2_0 () #"¬ related fresh_overlap u2 mz"
			`(lg_absent (pair_is_set ,(set-of 2) ,(set-of 0)) lg_none (lg_pair_left ,(set-of 2) ,(set-of 0) ,(set-of 0) ,(set-of 1) ,(ne fresh 2 0))))
		(theorem F fsh_no_1_2 () #"¬ related fresh_overlap u1 u2"
			`(lg_absent (pair_is_set ,(set-of 1) ,(set-of 2)) lg_none (lg_pair_left ,(set-of 1) ,(set-of 2) ,(set-of 0) ,(set-of 1) ,(ne fresh 1 0))))
		(theorem F fsh_no_2_1 () #"¬ related fresh_overlap u2 u1"
			`(lg_absent (pair_is_set ,(set-of 2) ,(set-of 1)) lg_none (lg_pair_left ,(set-of 2) ,(set-of 1) ,(set-of 0) ,(set-of 1) ,(ne fresh 2 0))))
		(theorem F pub fresh_overlaps () #"raw_overlap fresh_overlap (ex_loc fresh_graph u4) (ex_loc fresh_graph u40)"
			(proof
				(l1 #"ex_loc fresh_graph u4 = mz" (fsh_loc_at fshg_e4))
				(l2 #"ex_loc fresh_graph u40 = u1" (fsh_loc_at fshg_e64))
				(n1 #"¬ mz = u1" fshg_ne0_1)
				(m1 #"related fresh_overlap mz u1" fsh_overlap_0_1)
				(c1 #"ex_loc fresh_graph u4 = mz ∧ ex_loc fresh_graph u40 = u1 → (raw_overlap fresh_overlap (ex_loc fresh_graph u4) (ex_loc fresh_graph u40) ↔ raw_overlap fresh_overlap mz u1)" (by congr))
				(u1 #"raw_overlap fresh_overlap mz u1 ↔ ¬ mz = u1 ∧ (related fresh_overlap mz u1 ∨ related fresh_overlap u1 mz)" Lbiid)
				(by taut l1 l2 n1 m1 c1 u1)))
		(theorem F pub fresh_threads () #"ex_tid fresh_graph u4 = u1 ∧ ex_tid fresh_graph u40 = u2"
			'(iani (ax_mp fshg_e4 le_event_tid) (ax_mp fshg_e64 le_event_tid)))
		# `¬ related (imm_hb fresh_graph) a b`: the bound of `hb` that `litmus-graph` writes out is `po` here, as no read acquires
		(define (not-before a b)
			`(!! le_not_hb x y fshg_hb ,(set-of a) ,(set-of b)
				,(fold
					(λ (t p)
						(lets ((c (car p)) (d (cadr p)) (sets (λ (lemma n) `(,lemma ,(set-of a) ,(set-of b) ,(set-of c) ,(set-of d) ,n))))
							`(lg_absent (pair_is_set ,(set-of a) ,(set-of b)) ,t
								,(cond ((not (= a c)) (sets 'lg_pair_left (ne fresh a c))) ((not (= b d)) (sets 'lg_pair_right (ne fresh b d))) (else 'lg_fails)))))
					'lg_none (g-relation fresh 6))))
		(theorem F pub fresh_unordered () #"¬ related (imm_hb fresh_graph) u4 u40 ∧ ¬ related (imm_hb fresh_graph) u40 u4"
			`(iani ,(not-before 4 64) ,(not-before 64 4)))
		(theorem F pub fresh_allowed () #"raw_consistent fresh_graph ∧ ¬ raw_ub fresh_graph" 'fshg_allowed)
		# 2 accesses of locations that don't overlap
		(theorem F fsh_apart ((G O LA LB class) (x y set) (c d wff) (h1 #"c → ex_loc G x = LA") (h2 #"d → ex_loc G y = LB")
				(n1 #"¬ related O LA LB") (n2 #"¬ related O LB LA"))
			#"d → c → ¬ raw_overlap O (ex_loc G x) (ex_loc G y)"
			(proof
				(e1 #"ex_loc G x = LA ∧ ex_loc G y = LB → (related O (ex_loc G x) (ex_loc G y) ↔ related O LA LB)" (by congr))
				(e2 #"ex_loc G x = LA ∧ ex_loc G y = LB → (related O (ex_loc G y) (ex_loc G x) ↔ related O LB LA)" (by congr))
				(u1 #"raw_overlap O (ex_loc G x) (ex_loc G y) ↔ ¬ ex_loc G x = ex_loc G y ∧ (related O (ex_loc G x) (ex_loc G y) ∨ related O (ex_loc G y) (ex_loc G x))" Lbiid)
				(by taut h1 h2 n1 n2 e1 e2 u1)))
		# --What the barrier reaches: the read of the address by `rf`, and from it the read of the word by the address dependency
		(theorem F fsh_po_4_8 () #"related (ex_po fresh_graph) u4 u8" (litmus-related fresh 'po 4 8))
		(theorem F fsh_po_8_16 () #"related (ex_po fresh_graph) u8 u10" (litmus-related fresh 'po 8 16))
		(theorem F fsh_po_4_16 () #"related (ex_po fresh_graph) u4 u10" (litmus-related fresh 'po 4 16))
		(theorem F fsh_rf_16_32 () #"related (ex_rf fresh_graph) u10 u20" (litmus-related fresh 'rf 16 32))
		(theorem F fsh_not_po_16_32 () #"¬ related (ex_po fresh_graph) u10 u20" (not-related fresh 6 16 32))
		(theorem F fsh_addr_32_64 () #"related (imm_addr fresh_graph) u20 u40" (litmus-related fresh 'addr 32 64))
		(theorem F fsh_loc_8_64 ((x y set)) #"y = u40 → x = u8 → ex_loc fresh_graph x = ex_loc fresh_graph y" `(le_loc_eq ,(ev fresh 8) ,(ev fresh 64)))
		(theorem F fsh_reach_32 ((b r set)) #"b = u10 → r = u20 → reaches (union_class (imm_ar fresh_graph) (imm_addr fresh_graph)) b r"
			(proof
				(f1 #"related (ex_rf fresh_graph) u10 u20" fsh_rf_16_32)
				(n1 #"¬ related (ex_po fresh_graph) u10 u20" fsh_not_po_16_32)
				(c1 #"b = u10 ∧ r = u20 → (related (ex_rf fresh_graph) b r ↔ related (ex_rf fresh_graph) u10 u20)" (by congr))
				(c2 #"b = u10 ∧ r = u20 → (related (ex_po fresh_graph) b r ↔ related (ex_po fresh_graph) u10 u20)" (by congr))
				(e1 #"related (imm_rfe fresh_graph) b r ↔ related (ex_rf fresh_graph) b r ∧ ¬ related (ex_po fresh_graph) b r" related_imm_external)
				(s1 #"imm_rfe fresh_graph ⊆ imm_ar fresh_graph" imm_rfe_sub_ar)
				(m1 #"imm_rfe fresh_graph ⊆ imm_ar fresh_graph → related (imm_rfe fresh_graph) b r → related (imm_ar fresh_graph) b r" related_sub)
				(q1 #"related (union_class (imm_ar fresh_graph) (imm_addr fresh_graph)) b r ↔ related (imm_ar fresh_graph) b r ∨ related (imm_addr fresh_graph) b r" related_union)
				(r0 #"reaches (union_class (imm_ar fresh_graph) (imm_addr fresh_graph)) b b" reaches_refl)
				(r1 #"reaches (union_class (imm_ar fresh_graph) (imm_addr fresh_graph)) b b ∧ related (union_class (imm_ar fresh_graph) (imm_addr fresh_graph)) b r → reaches (union_class (imm_ar fresh_graph) (imm_addr fresh_graph)) b r" reaches_step)
				(by taut f1 n1 c1 c2 e1 s1 m1 q1 r0 r1)))
		(theorem F fsh_reach_64_0 ((b r y set)) #"r = u20 → b = u10 → y = u40 → reaches (union_class (imm_ar fresh_graph) (imm_addr fresh_graph)) b y"
			(proof
				(p1 #"b = u10 → r = u20 → reaches (union_class (imm_ar fresh_graph) (imm_addr fresh_graph)) b r" fsh_reach_32)
				(a1 #"related (imm_addr fresh_graph) u20 u40" fsh_addr_32_64)
				(c1 #"r = u20 ∧ y = u40 → (related (imm_addr fresh_graph) r y ↔ related (imm_addr fresh_graph) u20 u40)" (by congr))
				(q1 #"related (union_class (imm_ar fresh_graph) (imm_addr fresh_graph)) r y ↔ related (imm_ar fresh_graph) r y ∨ related (imm_addr fresh_graph) r y" related_union)
				(r1 #"reaches (union_class (imm_ar fresh_graph) (imm_addr fresh_graph)) b r ∧ related (union_class (imm_ar fresh_graph) (imm_addr fresh_graph)) r y → reaches (union_class (imm_ar fresh_graph) (imm_addr fresh_graph)) b y" reaches_step)
				(by taut p1 a1 c1 q1 r1)))
		(theorem F fsh_reach_64 ((b y set)) #"b = u10 → y = u40 → reaches (union_class (imm_ar fresh_graph) (imm_addr fresh_graph)) b y"
			`(ax_mp ,(set-of 32) (!! eex r fsh_reach_64_0)))
		# --The write of the octets and the read of the word: ordered, and the write of the word is between them
		(theorem F fsh_seen_4_64_0 ((x y b set)) #"b = u10 → y = u40 → x = u4 → related (raw_seen fresh_graph) x y"
			(proof
				(p1 #"related (ex_po fresh_graph) u4 u10" fsh_po_4_16)
				(c1 #"x = u4 ∧ b = u10 → (related (ex_po fresh_graph) x b ↔ related (ex_po fresh_graph) u4 u10)" (by congr))
				(b1 #"b = u10 → b ∈ raw_barrier fresh_graph" fshg_cbarrier_16)
				(r1 #"b = u10 → y = u40 → reaches (union_class (imm_ar fresh_graph) (imm_addr fresh_graph)) b y" fsh_reach_64)
				(s1 #"related (ex_po fresh_graph) x b ∧ b ∈ raw_barrier fresh_graph → reaches (union_class (imm_ar fresh_graph) (imm_addr fresh_graph)) b y → related (raw_seen fresh_graph) x y" raw_seen_published)
				(by taut p1 c1 b1 r1 s1)))
		(theorem F fsh_seen_4_64 ((x y set)) #"y = u40 → x = u4 → related (raw_seen fresh_graph) x y"
			`(ax_mp ,(set-of 16) (!! eex b fsh_seen_4_64_0)))
		(theorem F fsh_fresh_0 ((x y w b set)) #"b = u10 → w = u8 → y = u40 → x = u4 → ¬ raw_stale_at fresh_graph fresh_overlap x y"
			(proof
				(p1 #"related (ex_po fresh_graph) u4 u8" fsh_po_4_8)
				(p2 #"related (ex_po fresh_graph) u8 u10" fsh_po_8_16)
				(c1 #"x = u4 ∧ w = u8 → (related (ex_po fresh_graph) x w ↔ related (ex_po fresh_graph) u4 u8)" (by congr))
				(c2 #"w = u8 ∧ b = u10 → (related (ex_po fresh_graph) w b ↔ related (ex_po fresh_graph) u8 u10)" (by congr))
				(b1 #"b = u10 → b ∈ raw_barrier fresh_graph" fshg_cbarrier_16)
				(w1 #"w = u8 → w ∈ ex_W fresh_graph" fshg_cW_8)
				(l1 #"y = u40 → w = u8 → ex_loc fresh_graph w = ex_loc fresh_graph y" fsh_loc_8_64)
				(r1 #"b = u10 → y = u40 → reaches (union_class (imm_ar fresh_graph) (imm_addr fresh_graph)) b y" fsh_reach_64)
				(s1 #"(related (ex_po fresh_graph) x w ∧ related (ex_po fresh_graph) w b) ∧ b ∈ raw_barrier fresh_graph ∧ (w ∈ ex_W fresh_graph ∧ ex_loc fresh_graph w = ex_loc fresh_graph y) → reaches (union_class (imm_ar fresh_graph) (imm_addr fresh_graph)) b y → ¬ raw_stale_at fresh_graph fresh_overlap x y" raw_published_fresh)
				(by taut p1 p2 c1 c2 b1 w1 l1 r1 s1)))
		(theorem F fsh_fresh_4_64 ((x y set)) #"y = u40 → x = u4 → ¬ raw_stale_at fresh_graph fresh_overlap x y"
			`(ax_mp ,(set-of 8) (!! eex w (ax_mp ,(set-of 16) (!! eex b fsh_fresh_0)))))
		# --Why 2 events are not mixed, `c` of `x` and `d` of `y`
		(theorem F fsh_mix_init_x ((G O class) (x y set) (c d wff) (h #"c → x ∈ ex_init G")) #"d → c → ¬ raw_mixed_at G O x y"
			(proof
				(u1 #"raw_mixed_at G O x y ↔ (raw_own G x ∧ raw_own G y) ∧ (x ∈ ex_W G ∨ y ∈ ex_W G) ∧ raw_overlap O (ex_loc G x) (ex_loc G y) ∧ (¬ related (raw_seen G) x y ∧ ¬ related (raw_seen G) y x)" Lbiid)
				(o1 #"raw_own G x ↔ x ∈ ex_access G ∧ ¬ x ∈ ex_init G" Lbiid)
				(by taut h u1 o1)))
		(theorem F fsh_mix_init_y ((G O class) (x y set) (c d wff) (h #"d → y ∈ ex_init G")) #"d → c → ¬ raw_mixed_at G O x y"
			(proof
				(u1 #"raw_mixed_at G O x y ↔ (raw_own G x ∧ raw_own G y) ∧ (x ∈ ex_W G ∨ y ∈ ex_W G) ∧ raw_overlap O (ex_loc G x) (ex_loc G y) ∧ (¬ related (raw_seen G) x y ∧ ¬ related (raw_seen G) y x)" Lbiid)
				(o1 #"raw_own G y ↔ y ∈ ex_access G ∧ ¬ y ∈ ex_init G" Lbiid)
				(by taut h u1 o1)))
		(theorem F fsh_mix_same ((G O class) (x y set) (c d wff) (h #"d → c → ex_loc G x = ex_loc G y")) #"d → c → ¬ raw_mixed_at G O x y"
			(proof
				(u1 #"raw_mixed_at G O x y ↔ (raw_own G x ∧ raw_own G y) ∧ (x ∈ ex_W G ∨ y ∈ ex_W G) ∧ raw_overlap O (ex_loc G x) (ex_loc G y) ∧ (¬ related (raw_seen G) x y ∧ ¬ related (raw_seen G) y x)" Lbiid)
				(u2 #"raw_overlap O (ex_loc G x) (ex_loc G y) ↔ ¬ ex_loc G x = ex_loc G y ∧ (related O (ex_loc G x) (ex_loc G y) ∨ related O (ex_loc G y) (ex_loc G x))" Lbiid)
				(by taut h u1 u2)))
		(theorem F fsh_mix_apart ((G O class) (x y set) (c d wff) (h #"d → c → ¬ raw_overlap O (ex_loc G x) (ex_loc G y)")) #"d → c → ¬ raw_mixed_at G O x y"
			(proof
				(u1 #"raw_mixed_at G O x y ↔ (raw_own G x ∧ raw_own G y) ∧ (x ∈ ex_W G ∨ y ∈ ex_W G) ∧ raw_overlap O (ex_loc G x) (ex_loc G y) ∧ (¬ related (raw_seen G) x y ∧ ¬ related (raw_seen G) y x)" Lbiid)
				(by taut h u1)))
		(theorem F fsh_mix_seen ((G O class) (x y set) (c d wff) (h #"d → c → related (raw_seen G) x y")) #"d → c → ¬ raw_mixed_at G O x y"
			(proof
				(u1 #"raw_mixed_at G O x y ↔ (raw_own G x ∧ raw_own G y) ∧ (x ∈ ex_W G ∨ y ∈ ex_W G) ∧ raw_overlap O (ex_loc G x) (ex_loc G y) ∧ (¬ related (raw_seen G) x y ∧ ¬ related (raw_seen G) y x)" Lbiid)
				(by taut h u1)))
		(theorem F fsh_mix_seen_back ((G O class) (x y set) (c d wff) (h #"d → c → related (raw_seen G) y x")) #"d → c → ¬ raw_mixed_at G O x y"
			(proof
				(u1 #"raw_mixed_at G O x y ↔ (raw_own G x ∧ raw_own G y) ∧ (x ∈ ex_W G ∨ y ∈ ex_W G) ∧ raw_overlap O (ex_loc G x) (ex_loc G y) ∧ (¬ related (raw_seen G) x y ∧ ¬ related (raw_seen G) y x)" Lbiid)
				(by taut h u1)))
		(theorem F fsh_hb_seen ((G class) (a b set) (c d wff) (h #"d → c → related (imm_hb G) a b")) #"d → c → related (raw_seen G) a b"
			(proof
				(s1 #"related (imm_hb G) a b → related (raw_seen G) a b" raw_seen_hb)
				(by taut h s1)))
		# --Why the read `y` is not stale after the write `x`
		(theorem F fsh_stale_init ((G O class) (x y set) (c d wff) (h #"c → x ∈ ex_init G")) #"d → c → ¬ raw_stale_at G O x y"
			(proof
				(u1 #"raw_stale_at G O x y ↔ ((raw_own G x ∧ x ∈ ex_W G) ∧ (raw_own G y ∧ y ∈ ex_R G)) ∧ raw_overlap O (ex_loc G x) (ex_loc G y) ∧ related (raw_seen G) x y ∧ ¬ ∃ v ((v ∈ ex_W G ∧ ex_loc G v = ex_loc G y) ∧ (related (raw_seen G) x v ∧ related (raw_seen G) v y))" Lbiid)
				(o1 #"raw_own G x ↔ x ∈ ex_access G ∧ ¬ x ∈ ex_init G" Lbiid)
				(by taut h u1 o1)))
		(theorem F fsh_stale_no_write ((G O class) (x y set) (c d wff) (h #"c → ¬ x ∈ ex_W G")) #"d → c → ¬ raw_stale_at G O x y"
			(proof
				(u1 #"raw_stale_at G O x y ↔ ((raw_own G x ∧ x ∈ ex_W G) ∧ (raw_own G y ∧ y ∈ ex_R G)) ∧ raw_overlap O (ex_loc G x) (ex_loc G y) ∧ related (raw_seen G) x y ∧ ¬ ∃ v ((v ∈ ex_W G ∧ ex_loc G v = ex_loc G y) ∧ (related (raw_seen G) x v ∧ related (raw_seen G) v y))" Lbiid)
				(by taut h u1)))
		(theorem F fsh_stale_no_read ((G O class) (x y set) (c d wff) (h #"d → ¬ y ∈ ex_R G")) #"d → c → ¬ raw_stale_at G O x y"
			(proof
				(u1 #"raw_stale_at G O x y ↔ ((raw_own G x ∧ x ∈ ex_W G) ∧ (raw_own G y ∧ y ∈ ex_R G)) ∧ raw_overlap O (ex_loc G x) (ex_loc G y) ∧ related (raw_seen G) x y ∧ ¬ ∃ v ((v ∈ ex_W G ∧ ex_loc G v = ex_loc G y) ∧ (related (raw_seen G) x v ∧ related (raw_seen G) v y))" Lbiid)
				(by taut h u1)))
		(theorem F fsh_stale_same ((G O class) (x y set) (c d wff) (h #"d → c → ex_loc G x = ex_loc G y")) #"d → c → ¬ raw_stale_at G O x y"
			(proof
				(u1 #"raw_stale_at G O x y ↔ ((raw_own G x ∧ x ∈ ex_W G) ∧ (raw_own G y ∧ y ∈ ex_R G)) ∧ raw_overlap O (ex_loc G x) (ex_loc G y) ∧ related (raw_seen G) x y ∧ ¬ ∃ v ((v ∈ ex_W G ∧ ex_loc G v = ex_loc G y) ∧ (related (raw_seen G) x v ∧ related (raw_seen G) v y))" Lbiid)
				(u2 #"raw_overlap O (ex_loc G x) (ex_loc G y) ↔ ¬ ex_loc G x = ex_loc G y ∧ (related O (ex_loc G x) (ex_loc G y) ∨ related O (ex_loc G y) (ex_loc G x))" Lbiid)
				(by taut h u1 u2)))
		(theorem F fsh_stale_apart ((G O class) (x y set) (c d wff) (h #"d → c → ¬ raw_overlap O (ex_loc G x) (ex_loc G y)")) #"d → c → ¬ raw_stale_at G O x y"
			(proof
				(u1 #"raw_stale_at G O x y ↔ ((raw_own G x ∧ x ∈ ex_W G) ∧ (raw_own G y ∧ y ∈ ex_R G)) ∧ raw_overlap O (ex_loc G x) (ex_loc G y) ∧ related (raw_seen G) x y ∧ ¬ ∃ v ((v ∈ ex_W G ∧ ex_loc G v = ex_loc G y) ∧ (related (raw_seen G) x v ∧ related (raw_seen G) v y))" Lbiid)
				(by taut h u1)))
		# --Each 2 events, `a` as `x` and `b` as `y`. Only the locations 0 and 1 overlap, so a pair with the location 2 is apart
		(define (init? a) (= (tid-of fresh a) 0))
		(define (same-loc? a b) (= (loc-of fresh a) (loc-of fresh b)))
		(define (address? a) (= (loc-of fresh a) 2))
		(define (po? a b) (if (in? fresh 6 a b) #t #f))
		(define (no-overlap a b) (string->symbol (string-append "fsh_no_" (number->string a) "_" (number->string b))))
		(define (apart a b)
			`(fsh_apart (fsh_loc ,(ev fresh a)) (fsh_loc ,(ev fresh b)) ,(no-overlap (loc-of fresh a) (loc-of fresh b))
				,(no-overlap (loc-of fresh b) (loc-of fresh a))))
		(define (not-mixed a b)
			(cond
				((init? a) `(fsh_mix_init_x ,(lit fresh "init" a)))
				((init? b) `(fsh_mix_init_y ,(lit fresh "init" b)))
				((same-loc? a b) `(fsh_mix_same (le_loc_eq ,(ev fresh a) ,(ev fresh b))))
				((or (address? a) (address? b)) `(fsh_mix_apart ,(apart a b)))
				((po? a b) `(fsh_mix_seen (fsh_hb_seen (le_hb_po ,(litmus-related fresh 'po a b)))))
				((po? b a) `(fsh_mix_seen_back (fsh_hb_seen (lg_com (le_hb_po ,(litmus-related fresh 'po b a))))))
				((and (= a 4) (= b 64)) '(fsh_mix_seen fsh_seen_4_64))
				((and (= a 64) (= b 4)) '(fsh_mix_seen_back (lg_com fsh_seen_4_64)))
				(else 'lg_fails)))
		(define (not-stale a b)
			(cond
				((init? a) `(fsh_stale_init ,(lit fresh "init" a)))
				((not (eq? (kind-of fresh a) 'w)) `(fsh_stale_no_write ,(lit fresh "W" a)))
				((not (eq? (kind-of fresh b) 'r)) `(fsh_stale_no_read ,(lit fresh "R" b)))
				((same-loc? a b) `(fsh_stale_same (le_loc_eq ,(ev fresh a) ,(ev fresh b))))
				((or (address? a) (address? b)) `(fsh_stale_apart ,(apart a b)))
				((and (= a 4) (= b 64)) 'fsh_fresh_4_64)
				(else 'lg_fails)))
		(theorem F fsh_mix_at ((x y set)) #"x ∈ ex_E fresh_graph → y ∈ ex_E fresh_graph → ¬ raw_mixed_at fresh_graph fresh_overlap x y"
			(each-two fresh not-mixed))
		(theorem F fsh_stale_at ((x y set)) #"x ∈ ex_E fresh_graph → y ∈ ex_E fresh_graph → ¬ raw_stale_at fresh_graph fresh_overlap x y"
			(each-two fresh not-stale))
		(theorem F fsh_own_event ((G class) (x set)) #"raw_own G x → x ∈ ex_E G"
			(proof
				(o1 #"raw_own G x ↔ x ∈ ex_access G ∧ ¬ x ∈ ex_init G" Lbiid)
				(a0 #"ex_access G ⊆ ex_E G" ex_access_sub)
				(a1 #"ex_access G ⊆ ex_E G → x ∈ ex_access G → x ∈ ex_E G" sub_mem)
				(by taut o1 a0 a1)))
		(theorem F fsh_no_mix () #"¬ raw_mixed fresh_graph fresh_overlap"
			(proof
				(k1 #"x ∈ ex_E fresh_graph → y ∈ ex_E fresh_graph → ¬ raw_mixed_at fresh_graph fresh_overlap x y" fsh_mix_at)
				(u1 #"raw_mixed_at fresh_graph fresh_overlap x y ↔ (raw_own fresh_graph x ∧ raw_own fresh_graph y) ∧ (x ∈ ex_W fresh_graph ∨ y ∈ ex_W fresh_graph) ∧ raw_overlap fresh_overlap (ex_loc fresh_graph x) (ex_loc fresh_graph y) ∧ (¬ related (raw_seen fresh_graph) x y ∧ ¬ related (raw_seen fresh_graph) y x)" Lbiid)
				(e1 #"raw_own fresh_graph x → x ∈ ex_E fresh_graph" fsh_own_event)
				(e2 #"raw_own fresh_graph y → y ∈ ex_E fresh_graph" fsh_own_event)
				(k2 #"raw_mixed_at fresh_graph fresh_overlap x y → ¬ T." (by taut k1 u1 e1 e2))
				(k3 #"∃ x ∃ y raw_mixed_at fresh_graph fresh_overlap x y → ¬ T." (!! eex x (!! eex y k2)))
				(d1 #"raw_mixed fresh_graph fresh_overlap ↔ ∃ x ∃ y raw_mixed_at fresh_graph fresh_overlap x y" Lbiid)
				(by taut k3 d1)))
		(theorem F fsh_no_stale () #"¬ raw_stale fresh_graph fresh_overlap"
			(proof
				(k1 #"x ∈ ex_E fresh_graph → y ∈ ex_E fresh_graph → ¬ raw_stale_at fresh_graph fresh_overlap x y" fsh_stale_at)
				(u1 #"raw_stale_at fresh_graph fresh_overlap x y ↔ ((raw_own fresh_graph x ∧ x ∈ ex_W fresh_graph) ∧ (raw_own fresh_graph y ∧ y ∈ ex_R fresh_graph)) ∧ raw_overlap fresh_overlap (ex_loc fresh_graph x) (ex_loc fresh_graph y) ∧ related (raw_seen fresh_graph) x y ∧ ¬ ∃ v ((v ∈ ex_W fresh_graph ∧ ex_loc fresh_graph v = ex_loc fresh_graph y) ∧ (related (raw_seen fresh_graph) x v ∧ related (raw_seen fresh_graph) v y))" Lbiid)
				(e1 #"raw_own fresh_graph x → x ∈ ex_E fresh_graph" fsh_own_event)
				(e2 #"raw_own fresh_graph y → y ∈ ex_E fresh_graph" fsh_own_event)
				(k2 #"raw_stale_at fresh_graph fresh_overlap x y → ¬ T." (by taut k1 u1 e1 e2))
				(k3 #"∃ x ∃ y raw_stale_at fresh_graph fresh_overlap x y → ¬ T." (!! eex x (!! eex y k2)))
				(d1 #"raw_stale fresh_graph fresh_overlap ↔ ∃ x ∃ y raw_stale_at fresh_graph fresh_overlap x y" Lbiid)
				(by taut k3 d1)))
		(theorem F pub fresh_no_reuse () #"¬ raw_reuse fresh_graph fresh_overlap"
			(proof
				(u1 #"raw_reuse fresh_graph fresh_overlap ↔ raw_consistent fresh_graph ∧ (raw_mixed fresh_graph fresh_overlap ∨ raw_stale fresh_graph fresh_overlap)" Lbiid)
				(m1 #"¬ raw_mixed fresh_graph fresh_overlap" fsh_no_mix)
				(s1 #"¬ raw_stale fresh_graph fresh_overlap" fsh_no_stale)
				(by taut u1 m1 s1)))
		(theorem F pub fresh_graph_is_set () #"is_set fresh_graph" 'fshg_set)))
