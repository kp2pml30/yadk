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
	))
