(define-library (model yair raw live)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw cuts) F) model/yair/raw/cuts:)
		(prefix (only (model yair raw locations) F) model/yair/raw/locations:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/live"))
		(import-unit F model/yair/raw/cuts:F)
		(import-unit F model/yair/raw/locations:F)
		(def F yq_stores ((G L class) (dummy v set)) class #"{v | v ∈ ex_W G ∧ ex_loc G v = L}")
		(theorem F pub yq_stores_at ((G L class) (v set)) #"v ∈ yq_stores G L ↔ v ∈ ex_W G ∧ ex_loc G v = L"
			(proof (c #"u = v → (u ∈ ex_W G ∧ ex_loc G u = L ↔ v ∈ ex_W G ∧ ex_loc G v = L)" (by congr)) (!! in_abs u c)))
		(theorem F yq_clear_before ((G F I D class) (x v set)) #"yq_clear G F I D x → v ∈ D ∧ related (ex_po G) v x → ¬ yq_future F I v"
			(proof
				(h #"yq_future F I v ∧ v ∈ D ∧ related (ex_po G) v x → yq_future F I v ∧ v ∈ D ∧ related (ex_po G) v x" Lid)
				(e #"yq_future F I v ∧ v ∈ D ∧ related (ex_po G) v x → ∃ y (yq_future F I y ∧ y ∈ D ∧ related (ex_po G) y x)" (by exi h v))
				(c #"yq_clear G F I D x → ¬ ∃ y (yq_future F I y ∧ y ∈ D ∧ related (ex_po G) y x)" Lid)
				(by taut e c)))
		(theorem F pub yq_clear_init ((G M W N F D class) (x v set)) #"yq_graph G M W N F → yq_clear G F mz D x → v ∈ D ∧ related (ex_po G) v x → v ∈ ex_init G"
			(proof
				(w #"yq_graph G M W N F → ex_wf G ∧ ex_complete G" yq_graph_wf)
				(o #"ex_wf G → strict_order (ex_E G) (ex_po G)" ex_po_order)
				(s #"strict_order (ex_E G) (ex_po G) → related (ex_po G) v x → v ∈ ex_E G ∧ x ∈ ex_E G" strict_order_on)
				(z #"yq_graph G M W N F → (yq_future F mz v ↔ v ∈ ex_E G ∧ ¬ v ∈ ex_init G)" yq_future_zero)
				(c #"yq_clear G F mz D x → v ∈ D ∧ related (ex_po G) v x → ¬ yq_future F mz v" yq_clear_before)
				(by taut w o s z c)))
		(def F yq_live ((G F I U class) (dummy x a set)) wff
			#"∀ x ∀ a (yq_future F I x ∧ raw_own G x ∧ ym_touches G a x ∧ yq_clear G F I (yq_stores G ym_space) x → value_defined U a)")
		(theorem F pub yq_live_at ((G F I U class) (x a set))
			#"yq_live G F I U → yq_future F I x ∧ raw_own G x ∧ ym_touches G a x ∧ yq_clear G F I (yq_stores G ym_space) x → value_defined U a"
			(proof
				(h #"yq_live G F I U → ∀ y ∀ b (yq_future F I y ∧ raw_own G y ∧ ym_touches G b y ∧ yq_clear G F I (yq_stores G ym_space) y → value_defined U b)" Lid)
				(by inst h x a)))
		(theorem F yq_graph_live ((G M W N F class) (x a set)) #"yq_graph G M W N F → raw_own G x ∧ ym_touches G a x → ym_live G M a x"
			(proof
				(s #"yq_graph G M W N F → ¬ raw_reuse G ym_shared ∧ ¬ ym_loose G M" yq_graph_safe)
				(h #"(raw_own G x ∧ ym_touches G a x) ∧ ¬ ym_live G M a x → (raw_own G x ∧ ym_touches G a x) ∧ ¬ ym_live G M a x" Lid)
				(e #"(raw_own G x ∧ ym_touches G a x) ∧ ¬ ym_live G M a x → ym_loose G M" (by exi h x a))
				(by taut s e)))
		(theorem F yq_graph_maps ((G M W N F class) (x a m set))
			#"yq_graph G M W N F → ym_maps G a m ∧ related (raw_seen G) m x → (m ∈ yq_stores G ym_space ∧ related (ex_po G) m x) ∧ a ∈ ex_val G m"
			(proof
				(s #"yq_graph G M W N F → single_consistent G ∧ imm_wf G" yq_graph_single)
				(p #"single_consistent G ∧ imm_wf G → related (raw_seen G) m x → related (ex_po G) m x" yq_seen_po)
				(w #"m ∈ yq_stores G ym_space ↔ m ∈ ex_W G ∧ ex_loc G m = ym_space" yq_stores_at)
				(by taut s p w (ym_maps G a m))))
		# Before the first change, any witness of mapping is an init write
		(theorem F yq_maps_zero ((G M W N F class) (x a m set))
			#"yq_graph G M W N F ∧ yq_clear G F mz (yq_stores G ym_space) x → ym_maps G a m ∧ related (raw_seen G) m x → value_defined M a"
			(proof
				(g #"yq_graph G M W N F → ym_maps G a m ∧ related (raw_seen G) m x → (m ∈ yq_stores G ym_space ∧ related (ex_po G) m x) ∧ a ∈ ex_val G m" yq_graph_maps)
				(c #"yq_graph G M W N F → yq_clear G F mz (yq_stores G ym_space) x → m ∈ yq_stores G ym_space ∧ related (ex_po G) m x → m ∈ ex_init G" yq_clear_init)
				(w #"m ∈ yq_stores G ym_space ↔ m ∈ ex_W G ∧ ex_loc G m = ym_space" yq_stores_at)
				(i #"yq_graph G M W N F → ym_init G M" yq_graph_init)
				(l #"ym_init G M → m ∈ ex_init G → ex_loc G m = ym_space → ex_val G m = ym_domain M" yq_init_space)
				(e #"ex_val G m = ym_domain M → (a ∈ ex_val G m ↔ a ∈ ym_domain M)" (by congr))
				(d #"a ∈ ym_domain M ↔ value_defined M a" yq_domain_at)
				(by taut g c w i l e d)))
		(theorem F pub yq_live_zero ((G M W N F class)) #"yq_graph G M W N F → yq_live G F mz M"
			(proof
				(l #"yq_graph G M W N F → raw_own G x ∧ ym_touches G a x → ym_live G M a x" yq_graph_live)
				(h #"ym_live G M a x → (value_defined M a ∧ ∀ u (ym_unmaps G a u → related (imm_hb G) x u)) ∨ ∃ m ((ym_maps G a m ∧ related (raw_seen G) m x) ∧ ∀ u (ym_unmaps G a u ∧ related (ex_mo G) m u → related (imm_hb G) x u))" Lid)
				(k #"yq_graph G M W N F ∧ yq_clear G F mz (yq_stores G ym_space) x → (ym_maps G a m ∧ related (raw_seen G) m x) ∧ ∀ u (ym_unmaps G a u ∧ related (ex_mo G) m u → related (imm_hb G) x u) → value_defined M a" (exp (sylc yq_maps_zero anl anrl)))
				(e #"yq_graph G M W N F ∧ yq_clear G F mz (yq_stores G ym_space) x → ∃ m ((ym_maps G a m ∧ related (raw_seen G) m x) ∧ ∀ u (ym_unmaps G a u ∧ related (ex_mo G) m u → related (imm_hb G) x u)) → value_defined M a" (!! opsElim m k))
				(t #"yq_graph G M W N F → yq_future F mz x ∧ raw_own G x ∧ ym_touches G a x ∧ yq_clear G F mz (yq_stores G ym_space) x → value_defined M a" (by taut l h e))
				(!! iald x (!! iald a t))))
		(theorem F pub yq_live_step ((G M W N F U V class) (i v set))
			#"yq_graph G M W N F → bytes_at F i v → yq_live G F i U → ¬ v ∈ yq_stores G ym_space → ym_domain V = ym_domain U → yq_live G F (ms i) V"
			(proof
				(s #"yq_graph G M W N F → bytes_at F i v → (yq_future F i x ↔ x = v ∨ yq_future F (ms i) x)" yq_future_step)
				(c #"yq_graph G M W N F → bytes_at F i v → ¬ v ∈ yq_stores G ym_space → yq_clear G F (ms i) (yq_stores G ym_space) x → yq_clear G F i (yq_stores G ym_space) x" yq_clear_step)
				(l #"yq_live G F i U → yq_future F i x ∧ raw_own G x ∧ ym_touches G a x ∧ yq_clear G F i (yq_stores G ym_space) x → value_defined U a" yq_live_at)
				(u #"a ∈ ym_domain U ↔ value_defined U a" yq_domain_at)
				(d #"a ∈ ym_domain V ↔ value_defined V a" yq_domain_at)
				(e #"ym_domain V = ym_domain U → (a ∈ ym_domain V ↔ a ∈ ym_domain U)" (by congr))
				(k #"yq_graph G M W N F ∧ bytes_at F i v ∧ yq_live G F i U ∧ ¬ v ∈ yq_stores G ym_space ∧ ym_domain V = ym_domain U → yq_future F (ms i) x ∧ raw_own G x ∧ ym_touches G a x ∧ yq_clear G F (ms i) (yq_stores G ym_space) x → value_defined V a" (by taut s c l u d e))
				(exp (exp (exp (exp (!! iald x (!! iald a k))))))))
		# A map before the access precedes the last change if that change unmaps the octet
		(theorem F yq_maps_mo ((G M W N F class) (i v x a m set))
			#"yq_graph G M W N F ∧ bytes_at F i v ∧ yq_clear G F (ms i) (yq_stores G ym_space) x → ym_unmaps G a v → ym_maps G a m ∧ related (raw_seen G) m x → related (ex_mo G) m v"
			(proof
				(g #"yq_graph G M W N F → ym_maps G a m ∧ related (raw_seen G) m x → (m ∈ yq_stores G ym_space ∧ related (ex_po G) m x) ∧ a ∈ ex_val G m" yq_graph_maps)
				(c #"yq_clear G F (ms i) (yq_stores G ym_space) x → m ∈ yq_stores G ym_space ∧ related (ex_po G) m x → ¬ yq_future F (ms i) m" yq_clear_before)
				(p #"yq_graph G M W N F → bytes_at F i v → (yq_future F (ms i) m ↔ related (ex_po G) v m)" yq_future_po)
				(s #"yq_graph G M W N F → single_consistent G ∧ imm_wf G" yq_graph_single)
				(o #"single_consistent G → related (ex_mo G) v m → related (ex_po G) v m" single_mo_po)
				(b #"yq_graph G M W N F ∧ bytes_at F i v ∧ yq_clear G F (ms i) (yq_stores G ym_space) x → ym_maps G a m ∧ related (raw_seen G) m x → ¬ related (ex_mo G) v m" (by taut g c p s o))
				(w #"yq_graph G M W N F → ex_wf G ∧ ex_complete G" yq_graph_wf)
				(t #"ex_wf G → m ∈ ex_W G ∧ v ∈ ex_W G ∧ ex_loc G m = ex_loc G v ∧ ¬ m = v → related (ex_mo G) m v ∨ related (ex_mo G) v m" ex_mo_total)
				(l #"ex_loc G m = ym_space → ex_loc G v = ym_space → ex_loc G m = ex_loc G v" (exp (mEqTrd anl (opsSym anr))))
				(e #"m = v → (a ∈ ex_val G m ↔ a ∈ ex_val G v)" (by congr))
				(by taut b w t l e (ym_maps G a m) (ym_unmaps G a v))))
		(theorem F yq_live_unmaps ((G M W N F class) (i v x a set))
			#"yq_graph G M W N F ∧ bytes_at F i v ∧ yq_clear G F (ms i) (yq_stores G ym_space) x → ym_live G M a x → ym_unmaps G a v → related (imm_hb G) x v"
			(proof
				(l #"ym_live G M a x → (value_defined M a ∧ ∀ u (ym_unmaps G a u → related (imm_hb G) x u)) ∨ ∃ m ((ym_maps G a m ∧ related (raw_seen G) m x) ∧ ∀ u (ym_unmaps G a u ∧ related (ex_mo G) m u → related (imm_hb G) x u))" Lid)
				(h #"∀ u (ym_unmaps G a u → related (imm_hb G) x u) → ∀ u (ym_unmaps G a u → related (imm_hb G) x u)" Lid)
				(f #"∀ u (ym_unmaps G a u → related (imm_hb G) x u) → ym_unmaps G a v → related (imm_hb G) x v" (by inst h v))
				(j #"∀ u (ym_unmaps G a u ∧ related (ex_mo G) m u → related (imm_hb G) x u) → ∀ u (ym_unmaps G a u ∧ related (ex_mo G) m u → related (imm_hb G) x u)" Lid)
				(r #"∀ u (ym_unmaps G a u ∧ related (ex_mo G) m u → related (imm_hb G) x u) → ym_unmaps G a v ∧ related (ex_mo G) m v → related (imm_hb G) x v" (by inst j v))
				(o #"yq_graph G M W N F ∧ bytes_at F i v ∧ yq_clear G F (ms i) (yq_stores G ym_space) x → ym_unmaps G a v → ym_maps G a m ∧ related (raw_seen G) m x → related (ex_mo G) m v" yq_maps_mo)
				(k #"yq_graph G M W N F ∧ bytes_at F i v ∧ yq_clear G F (ms i) (yq_stores G ym_space) x → (ym_maps G a m ∧ related (raw_seen G) m x) ∧ ∀ u (ym_unmaps G a u ∧ related (ex_mo G) m u → related (imm_hb G) x u) → ym_unmaps G a v → related (imm_hb G) x v" (by taut r o))
				(e #"yq_graph G M W N F ∧ bytes_at F i v ∧ yq_clear G F (ms i) (yq_stores G ym_space) x → ∃ m ((ym_maps G a m ∧ related (raw_seen G) m x) ∧ ∀ u (ym_unmaps G a u ∧ related (ex_mo G) m u → related (imm_hb G) x u)) → ym_unmaps G a v → related (imm_hb G) x v" (!! opsElim m k))
				(by taut l f e)))
		(theorem F yq_future_not_hb ((G M W N F class) (i v x set))
			#"yq_graph G M W N F → bytes_at F i v → yq_future F (ms i) x → ¬ related (imm_hb G) x v"
			(proof
				(p #"yq_graph G M W N F → bytes_at F i v → (yq_future F (ms i) x ↔ related (ex_po G) v x)" yq_future_po)
				(s #"yq_graph G M W N F → single_consistent G ∧ imm_wf G" yq_graph_single)
				(h #"single_consistent G ∧ imm_wf G → related (imm_hb G) x v → related (ex_po G) x v" sr_hb)
				(w #"yq_graph G M W N F → ex_wf G ∧ ex_complete G" yq_graph_wf)
				(o #"ex_wf G → strict_order (ex_E G) (ex_po G)" ex_po_order)
				(a #"strict_order (ex_E G) (ex_po G) → related (ex_po G) v x → ¬ related (ex_po G) x v" strict_order_asym)
				(by taut p s h w o a)))
		(theorem F pub yq_live_space ((G M W N F V class) (i v set))
			#"yq_graph G M W N F → bytes_at F i v → v ∈ yq_stores G ym_space → ym_domain V = ex_val G v → yq_live G F (ms i) V"
			(proof
				(l #"yq_graph G M W N F → raw_own G x ∧ ym_touches G a x → ym_live G M a x" yq_graph_live)
				(u #"yq_graph G M W N F ∧ bytes_at F i v ∧ yq_clear G F (ms i) (yq_stores G ym_space) x → ym_live G M a x → ym_unmaps G a v → related (imm_hb G) x v" yq_live_unmaps)
				(n #"yq_graph G M W N F → bytes_at F i v → yq_future F (ms i) x → ¬ related (imm_hb G) x v" yq_future_not_hb)
				(w #"v ∈ yq_stores G ym_space ↔ v ∈ ex_W G ∧ ex_loc G v = ym_space" yq_stores_at)
				(d #"a ∈ ym_domain V ↔ value_defined V a" yq_domain_at)
				(e #"ym_domain V = ex_val G v → (a ∈ ym_domain V ↔ a ∈ ex_val G v)" (by congr))
				(k #"yq_graph G M W N F ∧ bytes_at F i v ∧ v ∈ yq_stores G ym_space ∧ ym_domain V = ex_val G v → yq_future F (ms i) x ∧ raw_own G x ∧ ym_touches G a x ∧ yq_clear G F (ms i) (yq_stores G ym_space) x → value_defined V a" (by taut l u n w d e (ym_unmaps G a v)))
				(exp (exp (exp (!! iald x (!! iald a k)))))))
		(theorem F pub yq_live_here ((G M W N F U class) (i v a set))
			#"yq_graph G M W N F → bytes_at F i v → yq_live G F i U → raw_own G v → ym_touches G a v → value_defined U a"
			(proof
				(f #"yq_graph G M W N F → bytes_at F i v → yq_future F i v" yq_future_here)
				(c #"yq_graph G M W N F → bytes_at F i v → yq_clear G F i (yq_stores G ym_space) v" yq_clear_here)
				(l #"yq_live G F i U → yq_future F i v ∧ raw_own G v ∧ ym_touches G a v ∧ yq_clear G F i (yq_stores G ym_space) v → value_defined U a" yq_live_at)
				(by taut f c l)))
		(theorem F pub yq_live_octet ((G M W N F U class) (i v a set))
			#"yq_graph G M W N F → bytes_at F i v → yq_live G F i U → raw_own G v → ex_loc G v = ym_octet a → value_defined U a"
			(proof
				(h #"yq_graph G M W N F → bytes_at F i v → yq_live G F i U → raw_own G v → ym_touches G a v → value_defined U a" yq_live_here)
				(t #"ex_loc G v = ym_octet a → (ym_touches G a v ↔ a = a)" yq_touch_octet)
				(e #"a = a" mEqId)
				(by taut h t e)))
		(theorem F yq_window_mapped ((bound a set) (H wff) (M P K class) (s #"is_set P") (h #"H → a ∈ ym_window P K → value_defined M a"))
			#"H → ym_mapped M P K"
			(proof
				(n #"word_below K j → pNat j" (word_belowNat Lid))
				(t #"pNat j → is_set (pAdd P j)" (ax_mp s yq_add_set))
				(w #"a ∈ ym_window P K ↔ seq_win P K a" yq_window_at)
				(e #"a = pAdd P j → pAdd P j = a" Teqcom)
				(i #"word_below K j ∧ a = pAdd P j → word_below K j ∧ pAdd P j = a" (by taut e))
				(b #"word_below K j ∧ a = pAdd P j → seq_win P K a" (by exi i j))
				(c #"a = pAdd P j → (value_defined M a ↔ value_defined M (pAdd P j))" (by congr))
				(k #"a = pAdd P j → H → word_below K j → value_defined M (pAdd P j)" (by taut w b c h))
				(g #"is_set (pAdd P j) → H → word_below K j → value_defined M (pAdd P j)" (!! eex a k))
				(f #"H → word_below K j → value_defined M (pAdd P j)" (by taut n t g))
				(!! iald j f)))
		(theorem F pub yq_live_word ((G M W N F U class) (i v p k set))
			#"yq_graph G M W N F → bytes_at F i v → yq_live G F i U → raw_own G v → ex_loc G v = ym_word p k → ym_mapped U p k"
			(proof
				(h #"yq_graph G M W N F → bytes_at F i v → yq_live G F i U → raw_own G v → ym_touches G a v → value_defined U a" yq_live_here)
				(t #"ex_loc G v = ym_word p k → (ym_touches G a v ↔ a ∈ ym_window p k)" yq_touch_word)
				(l #"yq_graph G M W N F ∧ bytes_at F i v ∧ yq_live G F i U ∧ raw_own G v ∧ ex_loc G v = ym_word p k → a ∈ ym_window p k → value_defined U a" (by taut h t))
				(exp (exp (exp (exp (!! yq_window_mapped a set_is_set l)))))))
	))
