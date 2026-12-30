(define-library (model memory tso raw)
	(import (owl toplevel)
		(core file)
		(prefix (only (model memory exec within) F) model/memory/exec/within:)
		(prefix (only (model memory tso tso) F) model/memory/tso/tso:)
		(prefix (only (model memory exec eco) F) model/memory/exec/eco:)
		(prefix (only (model memory raw ppo) F) model/memory/raw/ppo:)
		(prefix (only (model memory raw raw) F) model/memory/raw/raw:))
	(export F)
	(begin
		(define F (unit "model/memory/tso/raw"))
		(import-unit F model/memory/exec/within:F)
		(import-unit F model/memory/tso/tso:F)
		(import-unit F model/memory/exec/eco:F)
		(import-unit F model/memory/raw/ppo:F)
		(import-unit F model/memory/raw/raw:F)
		(def F tso_events ((G class) (dummy x set)) wff #"∀ x (x ∈ ex_E G → x ∈ ex_access G ∨ x ∈ ex_F G)")
		(def F tso_order ((G class) (dummy x y set)) class
			#"relation x y (related (tso_hb G) x y ∨ (related (ex_po G) x y ∧ (x ∈ ex_F G ∨ y ∈ ex_F G)))")
		(theorem F pub related_tso_order ((G class) (a b set))
			#"related (tso_order G) a b ↔ related (tso_hb G) a b ∨ (related (ex_po G) a b ∧ (a ∈ ex_F G ∨ b ∈ ex_F G))"
			(proof
				(c #"x = a ∧ y = b → (related (tso_hb G) x y ∨ (related (ex_po G) x y ∧ (x ∈ ex_F G ∨ y ∈ ex_F G)) ↔ related (tso_hb G) a b ∨ (related (ex_po G) a b ∧ (a ∈ ex_F G ∨ b ∈ ex_F G)))" (by subst))
				(!! related_relation x y c)))
		# --Events
		(theorem F tr_trans ((G class) (a b c set)) #"ex_wf G → related (ex_po G) a b → related (ex_po G) b c → related (ex_po G) a c"
			(proof
				(o #"ex_wf G → strict_order (ex_E G) (ex_po G)" ex_po_order)
				(t #"transitive (ex_po G) → related (ex_po G) a b ∧ related (ex_po G) b c → related (ex_po G) a c" transitive_at)
				(by taut o t (strict_order (ex_E G) (ex_po G)))))
		(theorem F tr_po_on ((G class) (a b set)) #"ex_wf G → related (ex_po G) a b → a ∈ ex_E G ∧ b ∈ ex_E G"
			(proof
				(o #"ex_wf G → strict_order (ex_E G) (ex_po G)" ex_po_order)
				(t #"relation_on (ex_E G) (ex_po G) → related (ex_po G) a b → a ∈ ex_E G ∧ b ∈ ex_E G" relation_on_at)
				(by taut o t (strict_order (ex_E G) (ex_po G)))))
		# The kinds of an event
		(theorem F tr_kind ((G class) (a set)) #"(a ∈ ex_access G ↔ a ∈ ex_R G ∨ a ∈ ex_W G) ∧ (a ∈ ex_R G → ¬ a ∈ ex_W G ∧ ¬ a ∈ ex_F G) ∧ (a ∈ ex_W G → ¬ a ∈ ex_F G)"
			(proof
				(u #"a ∈ ex_access G ↔ a ∈ ex_R G ∨ a ∈ ex_W G" in_ex_access)
				(rw #"a ∈ ex_R G → ¬ a ∈ ex_W G" ex_R_not_W)
				(rf #"a ∈ ex_R G → ¬ a ∈ ex_F G" ex_R_not_F)
				(wf #"a ∈ ex_W G → ¬ a ∈ ex_F G" ex_W_not_F)
				(by taut u rw rf wf)))
		(theorem F tr_mo_at ((G class) (a b set)) #"ex_wf G → related (ex_mo G) a b → a ∈ ex_W G ∧ b ∈ ex_W G"
			(proof
				(o #"ex_wf G → strict_order (ex_W G) (ex_mo G)" ex_mo_order)
				(t #"relation_on (ex_W G) (ex_mo G) → related (ex_mo G) a b → a ∈ ex_W G ∧ b ∈ ex_W G" relation_on_at)
				(by taut o t (strict_order (ex_W G) (ex_mo G)))))
		# `hb` of TSO is between accesses
		(theorem F tr_hb_access ((G class) (a b set)) #"ex_wf G → related (tso_hb G) a b → a ∈ ex_access G ∧ b ∈ ex_access G"
			(proof
				(h #"related (tso_hb G) a b ↔ related (tso_ppo G) a b ∨ related (tso_fence G) a b ∨ related (tso_implied G) a b ∨ related (tso_rfe G) a b ∨ related (ex_mo G) a b ∨ related (ex_fr G) a b" related_tso_hb)
				(p #"related (tso_ppo G) a b ↔ (related (ex_po G) a b ∧ a ∈ ex_access G ∧ b ∈ ex_access G) ∧ ¬ (a ∈ ex_W G ∧ b ∈ ex_R G)" related_tso_ppo)
				(f #"related (tso_fence G) a b ↔ (a ∈ ex_access G ∧ b ∈ ex_access G) ∧ ∃ z (z ∈ ex_F G ∧ related (ex_po G) a z ∧ related (ex_po G) z b)" (!! related_tso_fence z))
				(i #"related (tso_implied G) a b ↔ related (ex_po G) a b ∧ ((a ∈ ex_W G ∧ b ∈ domain_class (ex_rmw G)) ∨ (a ∈ range_class (ex_rmw G) ∧ b ∈ ex_R G))" related_tso_implied)
				(d #"b ∈ domain_class (ex_rmw G) ↔ ∃ y related (ex_rmw G) b y" (!! in_domain_class y))
				(r #"a ∈ range_class (ex_rmw G) ↔ ∃ x related (ex_rmw G) x a" (!! in_range_class x))
				(m1 #"ex_wf G → related (ex_rmw G) b y → (b ∈ ex_Rex G ∧ y ∈ ex_Wex G) ∧ (related (immediate (ex_po G)) b y ∧ ex_loc G b = ex_loc G y)" ex_rmw_at)
				(m2 #"ex_wf G → related (ex_rmw G) x a → (x ∈ ex_Rex G ∧ a ∈ ex_Wex G) ∧ (related (immediate (ex_po G)) x a ∧ ex_loc G x = ex_loc G a)" ex_rmw_at)
				(q1 #"ex_wf G → related (ex_rmw G) b y → b ∈ ex_Rex G" (by taut m1))
				(q2 #"ex_wf G → related (ex_rmw G) x a → a ∈ ex_Wex G" (by taut m2))
				(e1 #"ex_wf G → (∃ y related (ex_rmw G) b y → b ∈ ex_Rex G)" (!! opsElim y q1))
				(e2 #"ex_wf G → (∃ x related (ex_rmw G) x a → a ∈ ex_Wex G)" (!! opsElim x q2))
				(x1 #"b ∈ ex_Rex G ↔ b ∈ ex_R G ∧ ex_excl G b = excl_yes" in_ex_Rex)
				(x2 #"a ∈ ex_Wex G ↔ a ∈ ex_W G ∧ ex_excl G a = excl_yes" in_ex_Wex)
				(rf #"ex_wf G → related (ex_rf G) a b → (a ∈ ex_W G ∧ b ∈ ex_R G) ∧ (ex_loc G a = ex_loc G b ∧ ex_val G a = ex_val G b)" ex_rf_at)
				(re #"related (tso_rfe G) a b ↔ related (ex_rf G) a b ∧ ¬ related (ex_po G) a b" related_tso_external)
				(mo #"ex_wf G → related (ex_mo G) a b → a ∈ ex_W G ∧ b ∈ ex_W G" tr_mo_at)
				(fr #"ex_wf G → related (ex_fr G) a b → (a ∈ ex_R G ∧ b ∈ ex_W G) ∧ ex_loc G a = ex_loc G b" ex_fr_at)
				(ka #"a ∈ ex_access G ↔ a ∈ ex_R G ∨ a ∈ ex_W G" in_ex_access)
				(kb #"b ∈ ex_access G ↔ b ∈ ex_R G ∨ b ∈ ex_W G" in_ex_access)
				(p2 #"ex_wf G → related (tso_ppo G) a b → a ∈ ex_access G ∧ b ∈ ex_access G" (by taut p))
				(f2 #"ex_wf G → related (tso_fence G) a b → a ∈ ex_access G ∧ b ∈ ex_access G" (by taut f))
				(i2 #"ex_wf G → related (tso_implied G) a b → a ∈ ex_access G ∧ b ∈ ex_access G" (by taut i d r e1 e2 x1 x2 ka kb))
				(r2 #"ex_wf G → related (tso_rfe G) a b → a ∈ ex_access G ∧ b ∈ ex_access G" (by taut re rf ka kb))
				(m3 #"ex_wf G → related (ex_mo G) a b → a ∈ ex_access G ∧ b ∈ ex_access G" (by taut mo ka kb))
				(f3 #"ex_wf G → related (ex_fr G) a b → a ∈ ex_access G ∧ b ∈ ex_access G" (by taut fr ka kb))
				(by taut h p2 f2 i2 r2 m3 f3)))
		# --Acyclic
		(theorem F tr_fence ((G class) (a f b set)) #"a ∈ ex_access G → b ∈ ex_access G → f ∈ ex_F G → related (ex_po G) a f → related (ex_po G) f b → related (tso_hb G) a b"
			(proof
				(i #"a ∈ ex_access G ∧ b ∈ ex_access G ∧ f ∈ ex_F G ∧ related (ex_po G) a f ∧ related (ex_po G) f b → f ∈ ex_F G ∧ related (ex_po G) a f ∧ related (ex_po G) f b" (by taut))
				(e #"a ∈ ex_access G ∧ b ∈ ex_access G ∧ f ∈ ex_F G ∧ related (ex_po G) a f ∧ related (ex_po G) f b → ∃ z (z ∈ ex_F G ∧ related (ex_po G) a z ∧ related (ex_po G) z b)" (by exi i f))
				(u #"related (tso_fence G) a b ↔ (a ∈ ex_access G ∧ b ∈ ex_access G) ∧ ∃ z (z ∈ ex_F G ∧ related (ex_po G) a z ∧ related (ex_po G) z b)" (!! related_tso_fence z))
				(h #"related (tso_hb G) a b ↔ related (tso_ppo G) a b ∨ related (tso_fence G) a b ∨ related (tso_implied G) a b ∨ related (tso_rfe G) a b ∨ related (ex_mo G) a b ∨ related (ex_fr G) a b" related_tso_hb)
				(by taut e u h)))
		# 1 more step after a path of `hb` from an access `a`, that may have ended with the program order into what is no access
		(theorem F tr_walk ((G class) (c y z set)) #"ex_wf G → c ∈ ex_access G → related (ex_po G) c y → ¬ y ∈ ex_access G → related (tso_order G) y z → (z ∈ ex_access G ∧ related (tso_hb G) c z) ∨ (¬ z ∈ ex_access G ∧ related (ex_po G) c z)"
			(proof
				(o #"related (tso_order G) y z ↔ related (tso_hb G) y z ∨ (related (ex_po G) y z ∧ (y ∈ ex_F G ∨ z ∈ ex_F G))" related_tso_order)
				(h #"ex_wf G → related (tso_hb G) y z → y ∈ ex_access G ∧ z ∈ ex_access G" tr_hb_access)
				(t #"ex_wf G → related (ex_po G) c y → related (ex_po G) y z → related (ex_po G) c z" tr_trans)
				(f #"c ∈ ex_access G → z ∈ ex_access G → y ∈ ex_F G → related (ex_po G) c y → related (ex_po G) y z → related (tso_hb G) c z" tr_fence)
				(k #"(z ∈ ex_access G ↔ z ∈ ex_R G ∨ z ∈ ex_W G) ∧ (z ∈ ex_R G → ¬ z ∈ ex_W G ∧ ¬ z ∈ ex_F G) ∧ (z ∈ ex_W G → ¬ z ∈ ex_F G)" tr_kind)
				(by taut o h t f k)))
		# What a path of `tso_order` from the access `a` is at: `y`
		(def F tso_at ((G class) (a y set) (dummy c set)) wff
			#"(y ∈ ex_access G ∧ related (closure (tso_hb G)) a y) ∨ (¬ y ∈ ex_access G ∧ ∃ c (c ∈ ex_access G ∧ (a = c ∨ related (closure (tso_hb G)) a c) ∧ related (ex_po G) c y))")
		(theorem F tr_leave ((G class) (a c y set)) #"c ∈ ex_access G → a = c ∨ related (closure (tso_hb G)) a c → related (ex_po G) c y → ¬ y ∈ ex_access G → tso_at G a y"
			(proof
				(i #"c ∈ ex_access G ∧ (a = c ∨ related (closure (tso_hb G)) a c) ∧ related (ex_po G) c y → c ∈ ex_access G ∧ (a = c ∨ related (closure (tso_hb G)) a c) ∧ related (ex_po G) c y" Lid)
				(e #"c ∈ ex_access G ∧ (a = c ∨ related (closure (tso_hb G)) a c) ∧ related (ex_po G) c y → ∃ x (x ∈ ex_access G ∧ (a = x ∨ related (closure (tso_hb G)) a x) ∧ related (ex_po G) x y)" (by exi i c))
				(u #"tso_at G a y ↔ (y ∈ ex_access G ∧ related (closure (tso_hb G)) a y) ∨ (¬ y ∈ ex_access G ∧ ∃ x (x ∈ ex_access G ∧ (a = x ∨ related (closure (tso_hb G)) a x) ∧ related (ex_po G) x y))" Lbiid)
				(by taut e u)))
		(theorem F tr_arrive ((G class) (a c y set)) #"y ∈ ex_access G → a = c ∨ related (closure (tso_hb G)) a c → related (tso_hb G) c y → tso_at G a y"
			(proof
				(b #"related (tso_hb G) c y → related (closure (tso_hb G)) c y" related_closure_base)
				(s #"related (closure (tso_hb G)) a c ∧ related (tso_hb G) c y → related (closure (tso_hb G)) a y" related_closure_step)
				(q #"a = c → (related (closure (tso_hb G)) a y ↔ related (closure (tso_hb G)) c y)" (by congr))
				(u #"tso_at G a y ↔ (y ∈ ex_access G ∧ related (closure (tso_hb G)) a y) ∨ (¬ y ∈ ex_access G ∧ ∃ x (x ∈ ex_access G ∧ (a = x ∨ related (closure (tso_hb G)) a x) ∧ related (ex_po G) x y))" Lbiid)
				(by taut b s q u)))
		# From an access
		(theorem F tr_start ((G class) (a c y set)) #"ex_wf G → c ∈ ex_access G → a = c ∨ related (closure (tso_hb G)) a c → related (tso_order G) c y → tso_at G a y"
			(proof
				(o #"related (tso_order G) c y ↔ related (tso_hb G) c y ∨ (related (ex_po G) c y ∧ (c ∈ ex_F G ∨ y ∈ ex_F G))" related_tso_order)
				(h #"ex_wf G → related (tso_hb G) c y → c ∈ ex_access G ∧ y ∈ ex_access G" tr_hb_access)
				(l #"c ∈ ex_access G → a = c ∨ related (closure (tso_hb G)) a c → related (ex_po G) c y → ¬ y ∈ ex_access G → tso_at G a y" tr_leave)
				(r #"y ∈ ex_access G → a = c ∨ related (closure (tso_hb G)) a c → related (tso_hb G) c y → tso_at G a y" tr_arrive)
				(k #"(c ∈ ex_access G ↔ c ∈ ex_R G ∨ c ∈ ex_W G) ∧ (c ∈ ex_R G → ¬ c ∈ ex_W G ∧ ¬ c ∈ ex_F G) ∧ (c ∈ ex_W G → ¬ c ∈ ex_F G)" tr_kind)
				(j #"(y ∈ ex_access G ↔ y ∈ ex_R G ∨ y ∈ ex_W G) ∧ (y ∈ ex_R G → ¬ y ∈ ex_W G ∧ ¬ y ∈ ex_F G) ∧ (y ∈ ex_W G → ¬ y ∈ ex_F G)" tr_kind)
				(by taut o h l r k j)))
		(theorem F tr_step ((G class) (a y z set)) #"ex_wf G → tso_at G a y → related (tso_order G) y z → tso_at G a z"
			(proof
				(s #"ex_wf G → y ∈ ex_access G → a = y ∨ related (closure (tso_hb G)) a y → related (tso_order G) y z → tso_at G a z" tr_start)
				(w #"ex_wf G → c ∈ ex_access G → related (ex_po G) c y → ¬ y ∈ ex_access G → related (tso_order G) y z → (z ∈ ex_access G ∧ related (tso_hb G) c z) ∨ (¬ z ∈ ex_access G ∧ related (ex_po G) c z)" tr_walk)
				(l #"c ∈ ex_access G → a = c ∨ related (closure (tso_hb G)) a c → related (ex_po G) c z → ¬ z ∈ ex_access G → tso_at G a z" tr_leave)
				(r #"z ∈ ex_access G → a = c ∨ related (closure (tso_hb G)) a c → related (tso_hb G) c z → tso_at G a z" tr_arrive)
				(k #"ex_wf G ∧ ¬ y ∈ ex_access G ∧ related (tso_order G) y z → (c ∈ ex_access G ∧ (a = c ∨ related (closure (tso_hb G)) a c) ∧ related (ex_po G) c y → tso_at G a z)" (by taut w l r))
				(e #"ex_wf G ∧ ¬ y ∈ ex_access G ∧ related (tso_order G) y z → (∃ c (c ∈ ex_access G ∧ (a = c ∨ related (closure (tso_hb G)) a c) ∧ related (ex_po G) c y) → tso_at G a z)" (!! opsElim c k))
				(u #"tso_at G a y ↔ (y ∈ ex_access G ∧ related (closure (tso_hb G)) a y) ∨ (¬ y ∈ ex_access G ∧ ∃ c (c ∈ ex_access G ∧ (a = c ∨ related (closure (tso_hb G)) a c) ∧ related (ex_po G) c y))" Lbiid)
				(by taut s e u)))
		(theorem F tr_path ((G class) (a b set)) #"ex_wf G → a ∈ ex_access G → related (closure (tso_order G)) a b → tso_at G a b"
			(proof
				(m #"y ∈ {x | tso_at G a x} ↔ tso_at G a y" (!! in_abs x (by subst)))
				(n #"z ∈ {x | tso_at G a x} ↔ tso_at G a z" (!! in_abs x (by subst)))
				(mb #"b ∈ {x | tso_at G a x} ↔ tso_at G a b" (!! in_abs x (by subst)))
				(i #"a = a" mEqId)
				(s #"ex_wf G → a ∈ ex_access G → a = a ∨ related (closure (tso_hb G)) a a → related (tso_order G) a z → tso_at G a z" tr_start)
				(t #"ex_wf G → tso_at G a y → related (tso_order G) y z → tso_at G a z" tr_step)
				(k1 #"ex_wf G ∧ a ∈ ex_access G → (related (tso_order G) a z → z ∈ {x | tso_at G a x})" (by taut n i s))
				(k2 #"ex_wf G ∧ a ∈ ex_access G → (y ∈ {x | tso_at G a x} ∧ related (tso_order G) y z → z ∈ {x | tso_at G a x})" (by taut m n t))
				(g1 #"ex_wf G ∧ a ∈ ex_access G → ∀ z (related (tso_order G) a z → z ∈ {x | tso_at G a x})" (!! iald z k1))
				(g2 #"ex_wf G ∧ a ∈ ex_access G → ∀ y ∀ z (y ∈ {x | tso_at G a x} ∧ related (tso_order G) y z → z ∈ {x | tso_at G a x})" (!! iald y (!! iald z k2)))
				(c #"∀ z (related (tso_order G) a z → z ∈ {x | tso_at G a x}) → ∀ y ∀ z (y ∈ {x | tso_at G a x} ∧ related (tso_order G) y z → z ∈ {x | tso_at G a x}) → related (closure (tso_order G)) a b → b ∈ {x | tso_at G a x}"
					(!! closure_induction y z))
				(by taut g1 g2 c mb)))
		(theorem F tr_no_cycle_access ((G class) (a set)) #"tso_consistent G → a ∈ ex_access G → ¬ related (closure (tso_order G)) a a"
			(proof
				(w #"tso_consistent G → ex_wf G ∧ ex_complete G" tso_wf)
				(p #"ex_wf G → a ∈ ex_access G → related (closure (tso_order G)) a a → tso_at G a a" tr_path)
				(u #"tso_at G a a ↔ (a ∈ ex_access G ∧ related (closure (tso_hb G)) a a) ∨ (¬ a ∈ ex_access G ∧ ∃ c (c ∈ ex_access G ∧ (a = c ∨ related (closure (tso_hb G)) a c) ∧ related (ex_po G) c a))" Lbiid)
				(h #"tso_consistent G → ¬ related (closure (tso_hb G)) a a" tso_hb_acyclic)
				(by taut w p u h)))
		# A path from what is no access is in the program order, or goes through an access
		(def F tso_past ((G class) (a y set) (dummy c set)) wff
			#"related (closure (tso_order G)) a y ∧ (related (ex_po G) a y ∨ ∃ c (c ∈ ex_access G ∧ related (closure (tso_order G)) a c ∧ related (closure (tso_order G)) c y))")
		(theorem F tr_past_step ((G class) (a y z set)) #"ex_wf G → tso_past G a y → related (tso_order G) y z → tso_past G a z"
			(proof
				(u #"tso_past G a y ↔ related (closure (tso_order G)) a y ∧ (related (ex_po G) a y ∨ ∃ c (c ∈ ex_access G ∧ related (closure (tso_order G)) a c ∧ related (closure (tso_order G)) c y))" Lbiid)
				(v #"tso_past G a z ↔ related (closure (tso_order G)) a z ∧ (related (ex_po G) a z ∨ ∃ c (c ∈ ex_access G ∧ related (closure (tso_order G)) a c ∧ related (closure (tso_order G)) c z))" Lbiid)
				(s #"related (closure (tso_order G)) a y ∧ related (tso_order G) y z → related (closure (tso_order G)) a z" related_closure_step)
				(b #"related (tso_order G) y z → related (closure (tso_order G)) y z" related_closure_base)
				(sc #"related (closure (tso_order G)) c y ∧ related (tso_order G) y z → related (closure (tso_order G)) c z" related_closure_step)
				(i1 #"y ∈ ex_access G ∧ related (closure (tso_order G)) a y ∧ related (tso_order G) y z → y ∈ ex_access G ∧ related (closure (tso_order G)) a y ∧ related (closure (tso_order G)) y z" (by taut b))
				(e1 #"y ∈ ex_access G ∧ related (closure (tso_order G)) a y ∧ related (tso_order G) y z → ∃ c (c ∈ ex_access G ∧ related (closure (tso_order G)) a c ∧ related (closure (tso_order G)) c z)" (by exi i1 y))
				(i2 #"related (tso_order G) y z → c ∈ ex_access G ∧ related (closure (tso_order G)) a c ∧ related (closure (tso_order G)) c y → c ∈ ex_access G ∧ related (closure (tso_order G)) a c ∧ related (closure (tso_order G)) c z" (by taut sc))
				(e2 #"related (tso_order G) y z → ∃ c (c ∈ ex_access G ∧ related (closure (tso_order G)) a c ∧ related (closure (tso_order G)) c y) → ∃ c (c ∈ ex_access G ∧ related (closure (tso_order G)) a c ∧ related (closure (tso_order G)) c z)" (!! eximd c i2))
				(o #"related (tso_order G) y z ↔ related (tso_hb G) y z ∨ (related (ex_po G) y z ∧ (y ∈ ex_F G ∨ z ∈ ex_F G))" related_tso_order)
				(h #"ex_wf G → related (tso_hb G) y z → y ∈ ex_access G ∧ z ∈ ex_access G" tr_hb_access)
				(t #"ex_wf G → related (ex_po G) a y → related (ex_po G) y z → related (ex_po G) a z" tr_trans)
				(by taut u v s e1 e2 o h t)))
		(theorem F tr_past ((G class) (a b set)) #"ex_wf G → ¬ a ∈ ex_access G → related (closure (tso_order G)) a b → tso_past G a b"
			(proof
				(m #"y ∈ {x | tso_past G a x} ↔ tso_past G a y" (!! in_abs x (by subst)))
				(n #"z ∈ {x | tso_past G a x} ↔ tso_past G a z" (!! in_abs x (by subst)))
				(mb #"b ∈ {x | tso_past G a x} ↔ tso_past G a b" (!! in_abs x (by subst)))
				(v #"tso_past G a z ↔ related (closure (tso_order G)) a z ∧ (related (ex_po G) a z ∨ ∃ c (c ∈ ex_access G ∧ related (closure (tso_order G)) a c ∧ related (closure (tso_order G)) c z))" Lbiid)
				(b0 #"related (tso_order G) a z → related (closure (tso_order G)) a z" related_closure_base)
				(o #"related (tso_order G) a z ↔ related (tso_hb G) a z ∨ (related (ex_po G) a z ∧ (a ∈ ex_F G ∨ z ∈ ex_F G))" related_tso_order)
				(h #"ex_wf G → related (tso_hb G) a z → a ∈ ex_access G ∧ z ∈ ex_access G" tr_hb_access)
				(t #"ex_wf G → tso_past G a y → related (tso_order G) y z → tso_past G a z" tr_past_step)
				(k1 #"ex_wf G ∧ ¬ a ∈ ex_access G → (related (tso_order G) a z → z ∈ {x | tso_past G a x})" (by taut n v b0 o h))
				(k2 #"ex_wf G ∧ ¬ a ∈ ex_access G → (y ∈ {x | tso_past G a x} ∧ related (tso_order G) y z → z ∈ {x | tso_past G a x})" (by taut m n t))
				(g1 #"ex_wf G ∧ ¬ a ∈ ex_access G → ∀ z (related (tso_order G) a z → z ∈ {x | tso_past G a x})" (!! iald z k1))
				(g2 #"ex_wf G ∧ ¬ a ∈ ex_access G → ∀ y ∀ z (y ∈ {x | tso_past G a x} ∧ related (tso_order G) y z → z ∈ {x | tso_past G a x})" (!! iald y (!! iald z k2)))
				(ci #"∀ z (related (tso_order G) a z → z ∈ {x | tso_past G a x}) → ∀ y ∀ z (y ∈ {x | tso_past G a x} ∧ related (tso_order G) y z → z ∈ {x | tso_past G a x}) → related (closure (tso_order G)) a b → b ∈ {x | tso_past G a x}"
					(!! closure_induction y z))
				(by taut g1 g2 ci mb)))
		(theorem F pub tso_order_acyclic ((G class) (a set)) #"tso_consistent G → ¬ related (closure (tso_order G)) a a"
			(proof
				(w #"tso_consistent G → ex_wf G ∧ ex_complete G" tso_wf)
				(ac #"tso_consistent G → a ∈ ex_access G → ¬ related (closure (tso_order G)) a a" tr_no_cycle_access)
				(p #"ex_wf G → ¬ a ∈ ex_access G → related (closure (tso_order G)) a a → tso_past G a a" tr_past)
				(u #"tso_past G a a ↔ related (closure (tso_order G)) a a ∧ (related (ex_po G) a a ∨ ∃ c (c ∈ ex_access G ∧ related (closure (tso_order G)) a c ∧ related (closure (tso_order G)) c a))" Lbiid)
				(o #"ex_wf G → irreflexive (ex_po G)" ex_po_irreflexive)
				(i #"irreflexive (ex_po G) → ¬ related (ex_po G) a a" irreflexive_at)
				(cc #"tso_consistent G → c ∈ ex_access G → ¬ related (closure (tso_order G)) c c" tr_no_cycle_access)
				(t #"related (closure (tso_order G)) c a ∧ related (closure (tso_order G)) a c → related (closure (tso_order G)) c c" related_closure_trans)
				(k #"tso_consistent G → (c ∈ ex_access G ∧ related (closure (tso_order G)) a c ∧ related (closure (tso_order G)) c a → ¬ related (closure (tso_order G)) a a)" (by taut cc t))
				(e #"tso_consistent G → (∃ c (c ∈ ex_access G ∧ related (closure (tso_order G)) a c ∧ related (closure (tso_order G)) c a) → ¬ related (closure (tso_order G)) a a)" (!! opsElim c k))
				(by taut w ac p u o i e)))
		# --Raw
		(theorem F tr_ex ((G class)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → ex_wf G" (proof (w #"imm_wf G → ex_wf G" imm_wf_ex) (by taut w)))
		(theorem F tr_t ((G class)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → transitive (closure (tso_order G))" '(La1i transitive_closure))
		(theorem F tr_tt ((G class) (a b c set)) #"related (closure (tso_order G)) a b → related (closure (tso_order G)) b c → related (closure (tso_order G)) a c" '(exp related_closure_trans))
		(theorem F tr_pp ((G class) (a b c set)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (ex_po G) a b → related (ex_po G) b c → related (ex_po G) a c" '(Lsyl tr_trans tr_ex))
		(theorem F tr_event ((G class) (a set)) #"tso_events G → a ∈ ex_E G → a ∈ ex_access G ∨ a ∈ ex_F G"
			(proof (by inst (tso_events G) a)))
		# The program order, but from a write to a read
		(theorem F tr_po ((G class) (a b set)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (ex_po G) a b → ¬ (a ∈ ex_W G ∧ b ∈ ex_R G) → related (closure (tso_order G)) a b"
			(proof
				(w #"tso_consistent G ∧ imm_wf G ∧ tso_events G → ex_wf G" tr_ex)
				(e #"ex_wf G → related (ex_po G) a b → a ∈ ex_E G ∧ b ∈ ex_E G" tr_po_on)
				(ka #"tso_events G → a ∈ ex_E G → a ∈ ex_access G ∨ a ∈ ex_F G" tr_event)
				(kb #"tso_events G → b ∈ ex_E G → b ∈ ex_access G ∨ b ∈ ex_F G" tr_event)
				(p #"related (tso_ppo G) a b ↔ (related (ex_po G) a b ∧ a ∈ ex_access G ∧ b ∈ ex_access G) ∧ ¬ (a ∈ ex_W G ∧ b ∈ ex_R G)" related_tso_ppo)
				(h #"related (tso_hb G) a b ↔ related (tso_ppo G) a b ∨ related (tso_fence G) a b ∨ related (tso_implied G) a b ∨ related (tso_rfe G) a b ∨ related (ex_mo G) a b ∨ related (ex_fr G) a b" related_tso_hb)
				(o #"related (tso_order G) a b ↔ related (tso_hb G) a b ∨ (related (ex_po G) a b ∧ (a ∈ ex_F G ∨ b ∈ ex_F G))" related_tso_order)
				(c #"related (tso_order G) a b → related (closure (tso_order G)) a b" related_closure_base)
				(by taut w e ka kb p h o c)))
		(theorem F tr_hb ((G class) (a b set)) #"related (tso_implied G) a b ∨ related (tso_rfe G) a b ∨ related (ex_mo G) a b ∨ related (ex_fr G) a b → related (closure (tso_order G)) a b"
			(proof
				(h #"related (tso_hb G) a b ↔ related (tso_ppo G) a b ∨ related (tso_fence G) a b ∨ related (tso_implied G) a b ∨ related (tso_rfe G) a b ∨ related (ex_mo G) a b ∨ related (ex_fr G) a b" related_tso_hb)
				(o #"related (tso_order G) a b ↔ related (tso_hb G) a b ∨ (related (ex_po G) a b ∧ (a ∈ ex_F G ∨ b ∈ ex_F G))" related_tso_order)
				(c #"related (tso_order G) a b → related (closure (tso_order G)) a b" related_closure_base)
				(by taut h o c)))
		(theorem F tr_rfe ((G class) (a b set)) #"related (imm_rfe G) a b → related (closure (tso_order G)) a b"
			(proof
				(e #"related (imm_rfe G) a b ↔ related (ex_rf G) a b ∧ ¬ related (ex_po G) a b" related_imm_external)
				(r #"related (tso_rfe G) a b ↔ related (ex_rf G) a b ∧ ¬ related (ex_po G) a b" related_tso_external)
				(h #"related (tso_implied G) a b ∨ related (tso_rfe G) a b ∨ related (ex_mo G) a b ∨ related (ex_fr G) a b → related (closure (tso_order G)) a b" tr_hb)
				(by taut e r h)))
		# A read is after its write in the program order, or by `rf` between threads
		(theorem F tr_rf ((G class) (a b set)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (ex_rf G) a b → (a ∈ ex_W G ∧ b ∈ ex_R G) ∧ (related (ex_po G) a b ∨ related (closure (tso_order G)) a b)"
			(proof
				(w #"tso_consistent G ∧ imm_wf G ∧ tso_events G → ex_wf G" tr_ex)
				(e #"related (imm_rfe G) a b ↔ related (ex_rf G) a b ∧ ¬ related (ex_po G) a b" related_imm_external)
				(r #"related (imm_rfe G) a b → related (closure (tso_order G)) a b" tr_rfe)
				(k #"ex_wf G → related (ex_rf G) a b → (a ∈ ex_W G ∧ b ∈ ex_R G) ∧ (ex_loc G a = ex_loc G b ∧ ex_val G a = ex_val G b)" ex_rf_at)
				(by taut w e r k)))
		(theorem F tr_rmw ((G class) (a b set)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (ex_rmw G) a b → (a ∈ ex_R G ∧ b ∈ ex_W G) ∧ (a ∈ domain_class (ex_rmw G) ∧ b ∈ range_class (ex_rmw G)) ∧ related (ex_po G) a b"
			(proof
				(w #"tso_consistent G ∧ imm_wf G ∧ tso_events G → ex_wf G" tr_ex)
				(r #"ex_wf G → related (ex_rmw G) a b → (a ∈ ex_Rex G ∧ b ∈ ex_Wex G) ∧ (related (immediate (ex_po G)) a b ∧ ex_loc G a = ex_loc G b)" ex_rmw_at)
				(i #"related (immediate (ex_po G)) a b ↔ related (ex_po G) a b ∧ ¬ ∃ z (related (ex_po G) a z ∧ related (ex_po G) z b)" (!! related_immediate z))
				(ka #"a ∈ ex_Rex G ↔ a ∈ ex_R G ∧ ex_excl G a = excl_yes" in_ex_Rex)
				(kb #"b ∈ ex_Wex G ↔ b ∈ ex_W G ∧ ex_excl G b = excl_yes" in_ex_Wex)
				(l #"related (ex_rmw G) a b → related (ex_rmw G) a b" Lid)
				(ea #"related (ex_rmw G) a b → ∃ y related (ex_rmw G) a y" (by exi l b))
				(eb #"related (ex_rmw G) a b → ∃ x related (ex_rmw G) x b" (by exi l a))
				(da #"a ∈ domain_class (ex_rmw G) ↔ ∃ y related (ex_rmw G) a y" (!! in_domain_class y))
				(db #"b ∈ range_class (ex_rmw G) ↔ ∃ x related (ex_rmw G) x b" (!! in_range_class x))
				(by taut w r i ka kb ea eb da db)))
		# An atomic update is a fence
		(theorem F tr_implied ((G class) (a b set)) #"related (ex_po G) a b → (a ∈ ex_W G ∧ b ∈ domain_class (ex_rmw G)) ∨ (a ∈ range_class (ex_rmw G) ∧ b ∈ ex_R G) → related (closure (tso_order G)) a b"
			(proof
				(i #"related (tso_implied G) a b ↔ related (ex_po G) a b ∧ ((a ∈ ex_W G ∧ b ∈ domain_class (ex_rmw G)) ∨ (a ∈ range_class (ex_rmw G) ∧ b ∈ ex_R G))" related_tso_implied)
				(h #"related (tso_implied G) a b ∨ related (tso_rfe G) a b ∨ related (ex_mo G) a b ∨ related (ex_fr G) a b → related (closure (tso_order G)) a b" tr_hb)
				(by taut i h)))
		# `po|loc? ; T` into a write is `T`
		(theorem F tr_loc ((G class) (a b set)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (optional (ex_po_loc G)) a b → b ∈ ex_W G → a = b ∨ related (closure (tso_order G)) a b"
			(proof
				(o #"related (optional (ex_po_loc G)) a b ↔ a = b ∨ related (ex_po_loc G) a b" related_optional)
				(l #"related (ex_po_loc G) a b ↔ related (ex_po G) a b ∧ related (ex_same_loc G) a b" related_ex_po_loc)
				(p #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (ex_po G) a b → ¬ (a ∈ ex_W G ∧ b ∈ ex_R G) → related (closure (tso_order G)) a b" tr_po)
				(n #"b ∈ ex_R G → ¬ b ∈ ex_W G" ex_R_not_W)
				(by taut o l p n)))
		(theorem F tr_join ((G class) (a b c set)) #"(a = b ∨ related (closure (tso_order G)) a b) → related (closure (tso_order G)) b c → related (closure (tso_order G)) a c"
			(proof
				(t #"related (closure (tso_order G)) a b → related (closure (tso_order G)) b c → related (closure (tso_order G)) a c" tr_tt)
				(q #"a = b → (related (closure (tso_order G)) a c ↔ related (closure (tso_order G)) b c)" (by congr))
				(by taut t q)))
		# 1 atomic update that reads from the one before
		(theorem F tr_update ((G class) (a b set)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) a b → related (closure (tso_order G)) a b ∧ b ∈ range_class (ex_rmw G) ∧ b ∈ ex_W G"
			(proof
				(f #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (ex_rf G) z y → (z ∈ ex_W G ∧ y ∈ ex_R G) ∧ (related (ex_po G) z y ∨ related (closure (tso_order G)) z y)" tr_rf)
				(m #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (ex_rmw G) y b → (y ∈ ex_R G ∧ b ∈ ex_W G) ∧ (y ∈ domain_class (ex_rmw G) ∧ b ∈ range_class (ex_rmw G)) ∧ related (ex_po G) y b" tr_rmw)
				(i #"related (ex_po G) z y → (z ∈ ex_W G ∧ y ∈ domain_class (ex_rmw G)) ∨ (z ∈ range_class (ex_rmw G) ∧ y ∈ ex_R G) → related (closure (tso_order G)) z y" tr_implied)
				(p #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (ex_po G) y b → ¬ (y ∈ ex_W G ∧ b ∈ ex_R G) → related (closure (tso_order G)) y b" tr_po)
				(n #"b ∈ ex_R G → ¬ b ∈ ex_W G" ex_R_not_W)
				(t #"related (closure (tso_order G)) z y → related (closure (tso_order G)) y b → related (closure (tso_order G)) z b" tr_tt)
				(k1 #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (ex_rf G) z y → related (ex_rmw G) y b → z ∈ ex_W G ∧ related (closure (tso_order G)) z b ∧ b ∈ range_class (ex_rmw G) ∧ b ∈ ex_W G" (by taut f m i p n t))
				(k2 #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (compose (ex_rf G) (ex_rmw G)) z b → z ∈ ex_W G ∧ related (closure (tso_order G)) z b ∧ b ∈ range_class (ex_rmw G) ∧ b ∈ ex_W G" (!! within_chain y k1))
				(l #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (optional (ex_po_loc G)) a z → z ∈ ex_W G → a = z ∨ related (closure (tso_order G)) a z" tr_loc)
				(j #"(a = z ∨ related (closure (tso_order G)) a z) → related (closure (tso_order G)) z b → related (closure (tso_order G)) a b" tr_join)
				(k3 #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (optional (ex_po_loc G)) a z → related (compose (ex_rf G) (ex_rmw G)) z b → related (closure (tso_order G)) a b ∧ b ∈ range_class (ex_rmw G) ∧ b ∈ ex_W G" (by taut k2 l j))
				(!! within_chain z k3)))
		(theorem F tr_updates ((G class) (a b set)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (star (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G)))) a b → a = b ∨ (related (closure (tso_order G)) a b ∧ b ∈ range_class (ex_rmw G) ∧ b ∈ ex_W G)"
			(proof
				(s #"related (star (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G)))) a b ↔ reaches (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) a b" related_star)
				(c #"reaches (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) a b → a = b ∨ related (closure (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G)))) a b" reaches_closure)
				(u #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) x y → related (closure (tso_order G)) x y ∧ y ∈ range_class (ex_rmw G) ∧ y ∈ ex_W G" tr_update)
				(v #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) x y → related (closure (tso_order G)) x y" (by taut u))
				(t #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (closure (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G)))) a b → related (closure (tso_order G)) a b" (!! within_closure x y tr_t v))
				(r #"related (closure (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G)))) a b ↔ related (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) a b ∨ ∃ z (related (closure (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G)))) a z ∧ related (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) z b)"
					(!! closure_right z))
				(ua #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) a b → related (closure (tso_order G)) a b ∧ b ∈ range_class (ex_rmw G) ∧ b ∈ ex_W G" tr_update)
				(uz #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) z b → related (closure (tso_order G)) z b ∧ b ∈ range_class (ex_rmw G) ∧ b ∈ ex_W G" tr_update)
				(k #"tso_consistent G ∧ imm_wf G ∧ tso_events G → (related (closure (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G)))) a z ∧ related (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) z b → b ∈ range_class (ex_rmw G) ∧ b ∈ ex_W G)" (by taut uz))
				(e #"tso_consistent G ∧ imm_wf G ∧ tso_events G → (∃ z (related (closure (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G)))) a z ∧ related (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) z b) → b ∈ range_class (ex_rmw G) ∧ b ∈ ex_W G)" (!! opsElim z k))
				(by taut s c t r ua e)))
		(theorem F tr_rs ((G class) (a b set)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (imm_rs G) a b → (a ∈ ex_W G ∧ b ∈ ex_W G) ∧ (a = b ∨ related (ex_po G) a b ∨ (related (closure (tso_order G)) a b ∧ b ∈ range_class (ex_rmw G)))"
			(proof
				(i1 #"related (compose (identity_on (ex_W G)) (compose (ex_po_loc G) (identity_on (ex_W G)))) a b ↔ a ∈ ex_W G ∧ related (compose (ex_po_loc G) (identity_on (ex_W G))) a b" related_identity_compose)
				(i2 #"related (compose (ex_po_loc G) (identity_on (ex_W G))) a b ↔ related (ex_po_loc G) a b ∧ b ∈ ex_W G" related_compose_identity)
				(l #"related (ex_po_loc G) a b ↔ related (ex_po G) a b ∧ related (ex_same_loc G) a b" related_ex_po_loc)
				(k1 #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (compose (identity_on (ex_W G)) (compose (ex_po_loc G) (identity_on (ex_W G)))) a b → (a ∈ ex_W G ∧ b ∈ ex_W G) ∧ (a = b ∨ related (ex_po G) a b ∨ (related (closure (tso_order G)) a b ∧ b ∈ range_class (ex_rmw G)))" (by taut i1 i2 l))
				(i3 #"related (compose (identity_on (ex_W G)) (star (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))))) a b ↔ a ∈ ex_W G ∧ related (star (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G)))) a b" related_identity_compose)
				(u #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (star (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G)))) a b → a = b ∨ (related (closure (tso_order G)) a b ∧ b ∈ range_class (ex_rmw G) ∧ b ∈ ex_W G)" tr_updates)
				(q #"a = b → (a ∈ ex_W G ↔ b ∈ ex_W G)" (by congr))
				(k2 #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (compose (identity_on (ex_W G)) (star (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))))) a b → (a ∈ ex_W G ∧ b ∈ ex_W G) ∧ (a = b ∨ related (ex_po G) a b ∨ (related (closure (tso_order G)) a b ∧ b ∈ range_class (ex_rmw G)))" (by taut i3 u q))
				(within_union k1 k2)))
		(theorem F tr_release ((G class) (a b set)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (imm_release G) a b → (¬ a ∈ ex_R G ∧ b ∈ ex_W G) ∧ (a = b ∨ related (ex_po G) a b ∨ (related (closure (tso_order G)) a b ∧ b ∈ range_class (ex_rmw G)))"
			(proof
				(r #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (imm_rs G) z b → (z ∈ ex_W G ∧ b ∈ ex_W G) ∧ (z = b ∨ related (ex_po G) z b ∨ (related (closure (tso_order G)) z b ∧ b ∈ range_class (ex_rmw G)))" tr_rs)
				(i1 #"related (identity_on (imm_Wrel G)) a z ↔ a ∈ imm_Wrel G ∧ a = z" related_identity_on)
				(w #"a ∈ imm_Wrel G ↔ a ∈ ex_W G ∧ at_least_rel (ex_ord G a)" in_imm_Wrel)
				(n #"a ∈ ex_R G → ¬ a ∈ ex_W G" ex_R_not_W)
				(q1 #"a = z → (a = b ↔ z = b)" (by congr))
				(q2 #"a = z → (related (ex_po G) a b ↔ related (ex_po G) z b)" (by congr))
				(q3 #"a = z → (related (closure (tso_order G)) a b ↔ related (closure (tso_order G)) z b)" (by congr))
				(k1 #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (identity_on (imm_Wrel G)) a z → related (imm_rs G) z b → (¬ a ∈ ex_R G ∧ b ∈ ex_W G) ∧ (a = b ∨ related (ex_po G) a b ∨ (related (closure (tso_order G)) a b ∧ b ∈ range_class (ex_rmw G)))" (by taut r i1 w n q1 q2 q3))
				(i2 #"related (compose (identity_on (imm_Frel G)) (ex_po G)) a z ↔ a ∈ imm_Frel G ∧ related (ex_po G) a z" related_identity_compose)
				(f #"a ∈ imm_Frel G ↔ a ∈ ex_F G ∧ at_least_rel (ex_ord G a)" in_imm_Frel)
				(m #"a ∈ ex_R G → ¬ a ∈ ex_F G" ex_R_not_F)
				(mw #"a ∈ ex_W G → ¬ a ∈ ex_F G" ex_W_not_F)
				(q4 #"z = b → (related (ex_po G) a z ↔ related (ex_po G) a b)" (by congr))
				(pp #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (ex_po G) a z → related (ex_po G) z b → related (ex_po G) a b" tr_pp)
				(p #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (ex_po G) a z → ¬ (a ∈ ex_W G ∧ z ∈ ex_R G) → related (closure (tso_order G)) a z" tr_po)
				(t #"related (closure (tso_order G)) a z → related (closure (tso_order G)) z b → related (closure (tso_order G)) a b" tr_tt)
				(k2 #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (compose (identity_on (imm_Frel G)) (ex_po G)) a z → related (imm_rs G) z b → (¬ a ∈ ex_R G ∧ b ∈ ex_W G) ∧ (a = b ∨ related (ex_po G) a b ∨ (related (closure (tso_order G)) a b ∧ b ∈ range_class (ex_rmw G)))" (by taut r i2 f m mw q4 pp p t))
				(u #"related (union_class (identity_on (imm_Wrel G)) (compose (identity_on (imm_Frel G)) (ex_po G))) a z ↔ related (identity_on (imm_Wrel G)) a z ∨ related (compose (identity_on (imm_Frel G)) (ex_po G)) a z" related_union)
				(k #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (union_class (identity_on (imm_Wrel G)) (compose (identity_on (imm_Frel G)) (ex_po G))) a z → related (imm_rs G) z b → (¬ a ∈ ex_R G ∧ b ∈ ex_W G) ∧ (a = b ∨ related (ex_po G) a b ∨ (related (closure (tso_order G)) a b ∧ b ∈ range_class (ex_rmw G)))" (by taut u k1 k2))
				(!! within_chain z k)))
		# From a write to the read that ends the release sequence
		(theorem F tr_read ((G class) (a b set)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) a b → b ∈ ex_R G ∧ (related (ex_po G) a b ∨ related (closure (tso_order G)) a b)"
			(proof
				(i #"related (imm_rfi G) a b ↔ related (ex_rf G) a b ∧ related (ex_po G) a b" related_imm_internal)
				(f #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (ex_rf G) a b → (a ∈ ex_W G ∧ b ∈ ex_R G) ∧ (related (ex_po G) a b ∨ related (closure (tso_order G)) a b)" tr_rf)
				(k1 #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (imm_rfi G) a b → b ∈ ex_R G ∧ (related (ex_po G) a b ∨ related (closure (tso_order G)) a b)" (by taut i f))
				(e #"related (imm_rfe G) z b ↔ related (ex_rf G) z b ∧ ¬ related (ex_po G) z b" related_imm_external)
				(g #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (ex_rf G) z b → (z ∈ ex_W G ∧ b ∈ ex_R G) ∧ (related (ex_po G) z b ∨ related (closure (tso_order G)) z b)" tr_rf)
				(l #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (optional (ex_po_loc G)) a z → z ∈ ex_W G → a = z ∨ related (closure (tso_order G)) a z" tr_loc)
				(j #"(a = z ∨ related (closure (tso_order G)) a z) → related (closure (tso_order G)) z b → related (closure (tso_order G)) a b" tr_join)
				(k2 #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (optional (ex_po_loc G)) a z → related (imm_rfe G) z b → b ∈ ex_R G ∧ (related (ex_po G) a b ∨ related (closure (tso_order G)) a b)" (by taut e g l j))
				(within_union k1 (!! within_chain z k2))))
		(theorem F tr_sw ((G class) (a b set)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (imm_sw G) a b → ¬ a ∈ ex_R G ∧ (related (ex_po G) a b ∨ (related (closure (tso_order G)) a b ∧ ¬ b ∈ ex_W G))"
			(proof
				(r #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (imm_release G) a z → (¬ a ∈ ex_R G ∧ z ∈ ex_W G) ∧ (a = z ∨ related (ex_po G) a z ∨ (related (closure (tso_order G)) a z ∧ z ∈ range_class (ex_rmw G)))" tr_release)
				(m #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) z y → y ∈ ex_R G ∧ (related (ex_po G) z y ∨ related (closure (tso_order G)) z y)" tr_read)
				(q1 #"a = z → (related (ex_po G) a y ↔ related (ex_po G) z y)" (by congr))
				(q2 #"a = z → (related (closure (tso_order G)) a y ↔ related (closure (tso_order G)) z y)" (by congr))
				(pp #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (ex_po G) a z → related (ex_po G) z y → related (ex_po G) a y" tr_pp)
				(p #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (ex_po G) a z → ¬ (a ∈ ex_W G ∧ z ∈ ex_R G) → related (closure (tso_order G)) a z" tr_po)
				(nz #"z ∈ ex_R G → ¬ z ∈ ex_W G" ex_R_not_W)
				(t #"related (closure (tso_order G)) a z → related (closure (tso_order G)) z y → related (closure (tso_order G)) a y" tr_tt)
				(i #"related (ex_po G) z y → (z ∈ ex_W G ∧ y ∈ domain_class (ex_rmw G)) ∨ (z ∈ range_class (ex_rmw G) ∧ y ∈ ex_R G) → related (closure (tso_order G)) z y" tr_implied)
				(k1 #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (imm_release G) a z → related (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) z y → ¬ a ∈ ex_R G ∧ y ∈ ex_R G ∧ (related (ex_po G) a y ∨ related (closure (tso_order G)) a y)" (by taut r m q1 q2 pp p nz t i))
				(e1 #"related (identity_on (imm_Racq G)) y b ↔ y ∈ imm_Racq G ∧ y = b" related_identity_on)
				(e2 #"related (compose (ex_po G) (identity_on (imm_Facq G))) y b ↔ related (ex_po G) y b ∧ b ∈ imm_Facq G" related_compose_identity)
				(e3 #"b ∈ imm_Facq G ↔ b ∈ ex_F G ∧ at_least_acq (ex_ord G b)" in_imm_Facq)
				(u #"related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) y b ↔ related (identity_on (imm_Racq G)) y b ∨ related (compose (ex_po G) (identity_on (imm_Facq G))) y b" related_union)
				(c0 #"y = b → (y ∈ ex_R G ↔ b ∈ ex_R G)" (by congr))
				(c1 #"y = b → (related (ex_po G) a y ↔ related (ex_po G) a b)" (by congr))
				(c2 #"y = b → (related (closure (tso_order G)) a y ↔ related (closure (tso_order G)) a b)" (by congr))
				(nb #"b ∈ ex_R G → ¬ b ∈ ex_W G" ex_R_not_W)
				(fb #"b ∈ ex_W G → ¬ b ∈ ex_F G" ex_W_not_F)
				(ny #"y ∈ ex_R G → ¬ y ∈ ex_W G" ex_R_not_W)
				(pq #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (ex_po G) a y → related (ex_po G) y b → related (ex_po G) a b" tr_pp)
				(py #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (ex_po G) y b → ¬ (y ∈ ex_W G ∧ b ∈ ex_R G) → related (closure (tso_order G)) y b" tr_po)
				(ty #"related (closure (tso_order G)) a y → related (closure (tso_order G)) y b → related (closure (tso_order G)) a b" tr_tt)
				(k2 #"tso_consistent G ∧ imm_wf G ∧ tso_events G → ¬ a ∈ ex_R G ∧ y ∈ ex_R G ∧ (related (ex_po G) a y ∨ related (closure (tso_order G)) a y) → related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) y b → ¬ a ∈ ex_R G ∧ (related (ex_po G) a b ∨ (related (closure (tso_order G)) a b ∧ ¬ b ∈ ex_W G))"
					(by taut e1 e2 e3 u c0 c1 c2 nb fb ny pq py ty))
				(k3 #"tso_consistent G ∧ imm_wf G ∧ tso_events G ∧ related (imm_release G) a z → related (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) z y → related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) y b → ¬ a ∈ ex_R G ∧ (related (ex_po G) a b ∨ (related (closure (tso_order G)) a b ∧ ¬ b ∈ ex_W G))"
					(by taut k1 k2))
				(k4 #"tso_consistent G ∧ imm_wf G ∧ tso_events G ∧ related (imm_release G) a z → related (compose (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G))))) z b → ¬ a ∈ ex_R G ∧ (related (ex_po G) a b ∨ (related (closure (tso_order G)) a b ∧ ¬ b ∈ ex_W G))"
					(!! within_chain y k3))
				(!! within_chain z (exp k4))))
		# --Hb
		(def F tso_before ((G class) (a b set) (dummy z set)) wff
			#"related (ex_po G) a b ∨ (related (closure (tso_order G)) a b ∧ ∀ z (related (ex_po G) b z → related (closure (tso_order G)) a z))")
		(theorem F tr_far ((G class) (a b set)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (closure (tso_order G)) a b → ¬ b ∈ ex_W G → tso_before G a b"
			(proof
				(p #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (ex_po G) b z → ¬ (b ∈ ex_W G ∧ z ∈ ex_R G) → related (closure (tso_order G)) b z" tr_po)
				(t #"related (closure (tso_order G)) a b → related (closure (tso_order G)) b z → related (closure (tso_order G)) a z" tr_tt)
				(k #"tso_consistent G ∧ imm_wf G ∧ tso_events G ∧ related (closure (tso_order G)) a b ∧ ¬ b ∈ ex_W G → (related (ex_po G) b z → related (closure (tso_order G)) a z)" (by taut p t))
				(g #"tso_consistent G ∧ imm_wf G ∧ tso_events G ∧ related (closure (tso_order G)) a b ∧ ¬ b ∈ ex_W G → ∀ z (related (ex_po G) b z → related (closure (tso_order G)) a z)" (!! iald z k))
				(u #"tso_before G a b ↔ related (ex_po G) a b ∨ (related (closure (tso_order G)) a b ∧ ∀ z (related (ex_po G) b z → related (closure (tso_order G)) a z))" Lbiid)
				(by taut g u)))
		(theorem F tr_far_po ((G class) (a b c set) (bound z set)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → ∀ z (related (ex_po G) b z → related (closure (tso_order G)) a z) → related (ex_po G) b c → tso_before G a c"
			(proof
				(h #"∀ z (related (ex_po G) b z → related (closure (tso_order G)) a z) → ∀ z (related (ex_po G) b z → related (closure (tso_order G)) a z)" Lid)
				(c1 #"∀ z (related (ex_po G) b z → related (closure (tso_order G)) a z) → related (ex_po G) b c → related (closure (tso_order G)) a c" (by inst h c))
				(d1 #"∀ z (related (ex_po G) b z → related (closure (tso_order G)) a z) → related (ex_po G) b w → related (closure (tso_order G)) a w" (by inst h w))
				(pp #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (ex_po G) b c → related (ex_po G) c w → related (ex_po G) b w" tr_pp)
				(k #"tso_consistent G ∧ imm_wf G ∧ tso_events G ∧ ∀ z (related (ex_po G) b z → related (closure (tso_order G)) a z) ∧ related (ex_po G) b c → (related (ex_po G) c w → related (closure (tso_order G)) a w)" (by taut d1 pp))
				(g #"tso_consistent G ∧ imm_wf G ∧ tso_events G ∧ ∀ z (related (ex_po G) b z → related (closure (tso_order G)) a z) ∧ related (ex_po G) b c → ∀ w (related (ex_po G) c w → related (closure (tso_order G)) a w)" (!! iald w k))
				(u #"tso_before G a c ↔ related (ex_po G) a c ∨ (related (closure (tso_order G)) a c ∧ ∀ w (related (ex_po G) c w → related (closure (tso_order G)) a w))" Lbiid)
				(by taut c1 g u)))
		(theorem F tr_before_step ((G class) (a b c set)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → tso_before G a b → related (union_class (ex_po G) (imm_sw G)) b c → tso_before G a c"
			(proof
				(u #"tso_before G a b ↔ related (ex_po G) a b ∨ (related (closure (tso_order G)) a b ∧ ∀ z (related (ex_po G) b z → related (closure (tso_order G)) a z))" Lbiid)
				(v #"tso_before G a c ↔ related (ex_po G) a c ∨ (related (closure (tso_order G)) a c ∧ ∀ z (related (ex_po G) c z → related (closure (tso_order G)) a z))" Lbiid)
				(s #"related (union_class (ex_po G) (imm_sw G)) b c ↔ related (ex_po G) b c ∨ related (imm_sw G) b c" related_union)
				(w #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (imm_sw G) b c → ¬ b ∈ ex_R G ∧ (related (ex_po G) b c ∨ (related (closure (tso_order G)) b c ∧ ¬ c ∈ ex_W G))" tr_sw)
				(pp #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (ex_po G) a b → related (ex_po G) b c → related (ex_po G) a c" tr_pp)
				(p #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (ex_po G) a b → ¬ (a ∈ ex_W G ∧ b ∈ ex_R G) → related (closure (tso_order G)) a b" tr_po)
				(t #"related (closure (tso_order G)) a b → related (closure (tso_order G)) b c → related (closure (tso_order G)) a c" tr_tt)
				(f #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (closure (tso_order G)) a c → ¬ c ∈ ex_W G → tso_before G a c" tr_far)
				(g #"tso_consistent G ∧ imm_wf G ∧ tso_events G → ∀ z (related (ex_po G) b z → related (closure (tso_order G)) a z) → related (ex_po G) b c → tso_before G a c" (!! tr_far_po z))
				(by taut u v s w pp p t f g)))
		(theorem F pub imm_hb_tso ((G class) (a b set)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (imm_hb G) a b → tso_before G a b"
			(proof
				(m #"y ∈ {x | tso_before G a x} ↔ tso_before G a y" (!! in_abs x (by subst)))
				(n #"w ∈ {x | tso_before G a x} ↔ tso_before G a w" (!! in_abs x (by subst)))
				(mb #"b ∈ {x | tso_before G a x} ↔ tso_before G a b" (!! in_abs x (by subst)))
				(s #"related (union_class (ex_po G) (imm_sw G)) a w ↔ related (ex_po G) a w ∨ related (imm_sw G) a w" related_union)
				(sw #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (imm_sw G) a w → ¬ a ∈ ex_R G ∧ (related (ex_po G) a w ∨ (related (closure (tso_order G)) a w ∧ ¬ w ∈ ex_W G))" tr_sw)
				(f #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (closure (tso_order G)) a w → ¬ w ∈ ex_W G → tso_before G a w" tr_far)
				(v #"tso_before G a w ↔ related (ex_po G) a w ∨ (related (closure (tso_order G)) a w ∧ ∀ z (related (ex_po G) w z → related (closure (tso_order G)) a z))" Lbiid)
				(t #"tso_consistent G ∧ imm_wf G ∧ tso_events G → tso_before G a y → related (union_class (ex_po G) (imm_sw G)) y w → tso_before G a w" tr_before_step)
				(k1 #"tso_consistent G ∧ imm_wf G ∧ tso_events G → (related (union_class (ex_po G) (imm_sw G)) a w → w ∈ {x | tso_before G a x})" (by taut n s sw f v))
				(k2 #"tso_consistent G ∧ imm_wf G ∧ tso_events G → (y ∈ {x | tso_before G a x} ∧ related (union_class (ex_po G) (imm_sw G)) y w → w ∈ {x | tso_before G a x})" (by taut m n t))
				(g1 #"tso_consistent G ∧ imm_wf G ∧ tso_events G → ∀ w (related (union_class (ex_po G) (imm_sw G)) a w → w ∈ {x | tso_before G a x})" (!! iald w k1))
				(g2 #"tso_consistent G ∧ imm_wf G ∧ tso_events G → ∀ y ∀ w (y ∈ {x | tso_before G a x} ∧ related (union_class (ex_po G) (imm_sw G)) y w → w ∈ {x | tso_before G a x})" (!! iald y (!! iald w k2)))
				(ci #"∀ w (related (union_class (ex_po G) (imm_sw G)) a w → w ∈ {x | tso_before G a x}) → ∀ y ∀ w (y ∈ {x | tso_before G a x} ∧ related (union_class (ex_po G) (imm_sw G)) y w → w ∈ {x | tso_before G a x}) → related (imm_hb G) a b → b ∈ {x | tso_before G a x}"
					(!! closure_induction y w))
				(by taut g1 g2 ci mb)))
		# --Ar
		(theorem F tr_before ((G class) (a b set) (bound z set)) #"tso_before G a b ↔ related (ex_po G) a b ∨ (related (closure (tso_order G)) a b ∧ ∀ z (related (ex_po G) b z → related (closure (tso_order G)) a z))" (proof Lbiid))
		# `hb` from or to a fence
		(theorem F tr_hb_fence ((G class) (a b set)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → a ∈ ex_F G ∨ b ∈ ex_F G → related (imm_hb G) a b → related (closure (tso_order G)) a b"
			(proof
				(h #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (imm_hb G) a b → tso_before G a b" imm_hb_tso)
				(u #"tso_before G a b ↔ related (ex_po G) a b ∨ (related (closure (tso_order G)) a b ∧ ∀ z (related (ex_po G) b z → related (closure (tso_order G)) a z))" (!! tr_before z))
				(p #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (ex_po G) a b → ¬ (a ∈ ex_W G ∧ b ∈ ex_R G) → related (closure (tso_order G)) a b" tr_po)
				(na #"a ∈ ex_W G → ¬ a ∈ ex_F G" ex_W_not_F)
				(nb #"b ∈ ex_R G → ¬ b ∈ ex_F G" ex_R_not_F)
				(by taut h u p na nb)))
		(theorem F tr_rf_fence ((G class) (w y b set)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (ex_rf G) w y → related (imm_hb G) y b → b ∈ ex_F G → related (closure (tso_order G)) w b"
			(proof
				(r #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (ex_rf G) w y → (w ∈ ex_W G ∧ y ∈ ex_R G) ∧ (related (ex_po G) w y ∨ related (closure (tso_order G)) w y)" tr_rf)
				(i #"related (ex_po G) w y → related (imm_hb G) w y" imm_hb_po)
				(t #"related (imm_hb G) w y ∧ related (imm_hb G) y b → related (imm_hb G) w b" imm_hb_trans)
				(f #"tso_consistent G ∧ imm_wf G ∧ tso_events G → w ∈ ex_F G ∨ b ∈ ex_F G → related (imm_hb G) w b → related (closure (tso_order G)) w b" tr_hb_fence)
				(g #"tso_consistent G ∧ imm_wf G ∧ tso_events G → y ∈ ex_F G ∨ b ∈ ex_F G → related (imm_hb G) y b → related (closure (tso_order G)) y b" tr_hb_fence)
				(c #"related (closure (tso_order G)) w y → related (closure (tso_order G)) y b → related (closure (tso_order G)) w b" tr_tt)
				(by taut r i t f g c)))
		(theorem F tr_orf_fence ((G class) (w y b set)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (optional (ex_rf G)) w y → related (imm_hb G) y b → b ∈ ex_F G → related (closure (tso_order G)) w b"
			(proof
				(o #"related (optional (ex_rf G)) w y ↔ w = y ∨ related (ex_rf G) w y" related_optional)
				(r #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (ex_rf G) w y → related (imm_hb G) y b → b ∈ ex_F G → related (closure (tso_order G)) w b" tr_rf_fence)
				(g #"tso_consistent G ∧ imm_wf G ∧ tso_events G → y ∈ ex_F G ∨ b ∈ ex_F G → related (imm_hb G) y b → related (closure (tso_order G)) y b" tr_hb_fence)
				(q #"w = y → (related (closure (tso_order G)) w b ↔ related (closure (tso_order G)) y b)" (by congr))
				(by taut o r g q)))
		(theorem F tr_eco_fence ((G class) (x y b set)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G ∧ related (imm_hb G) y b ∧ b ∈ ex_F G → related (imm_eco G) x y → related (closure (tso_order G)) x b"
			(proof
				(r #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (ex_rf G) x y → related (imm_hb G) y b → b ∈ ex_F G → related (closure (tso_order G)) x b" tr_rf_fence)
				(o #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (optional (ex_rf G)) w y → related (imm_hb G) y b → b ∈ ex_F G → related (closure (tso_order G)) w b" tr_orf_fence)
				(h #"related (tso_implied G) x w ∨ related (tso_rfe G) x w ∨ related (ex_mo G) x w ∨ related (ex_fr G) x w → related (closure (tso_order G)) x w" tr_hb)
				(t #"related (closure (tso_order G)) x w → related (closure (tso_order G)) w b → related (closure (tso_order G)) x b" tr_tt)
				(k1 #"tso_consistent G ∧ imm_wf G ∧ tso_events G ∧ related (imm_hb G) y b ∧ b ∈ ex_F G → related (ex_rf G) x y → related (closure (tso_order G)) x b" (by taut r))
				(k2 #"tso_consistent G ∧ imm_wf G ∧ tso_events G ∧ related (imm_hb G) y b ∧ b ∈ ex_F G → related (ex_mo G) x w → related (optional (ex_rf G)) w y → related (closure (tso_order G)) x b" (by taut o h t))
				(k3 #"tso_consistent G ∧ imm_wf G ∧ tso_events G ∧ related (imm_hb G) y b ∧ b ∈ ex_F G → related (ex_fr G) x w → related (optional (ex_rf G)) w y → related (closure (tso_order G)) x b" (by taut o h t))
				(within_union (within_union k1 (!! within_chain w k2)) (!! within_chain w k3))))
		(theorem F tr_psc ((G class) (a b set)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (imm_psc G) a b → related (closure (tso_order G)) a b"
			(proof
				(i #"related (imm_psc G) a b ↔ a ∈ imm_Fsc G ∧ related (compose (imm_hb G) (compose (imm_eco G) (compose (imm_hb G) (identity_on (imm_Fsc G))))) a b" related_identity_compose)
				(fa #"a ∈ imm_Fsc G ↔ a ∈ ex_F G ∧ ex_ord G a = ord_sc" in_imm_Fsc)
				(fb #"b ∈ imm_Fsc G ↔ b ∈ ex_F G ∧ ex_ord G b = ord_sc" in_imm_Fsc)
				(j #"related (compose (imm_hb G) (identity_on (imm_Fsc G))) y b ↔ related (imm_hb G) y b ∧ b ∈ imm_Fsc G" related_compose_identity)
				(e #"tso_consistent G ∧ imm_wf G ∧ tso_events G ∧ related (imm_hb G) y b ∧ b ∈ ex_F G → related (imm_eco G) x y → related (closure (tso_order G)) x b" tr_eco_fence)
				(k1 #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (imm_eco G) x y → related (compose (imm_hb G) (identity_on (imm_Fsc G))) y b → related (closure (tso_order G)) x b" (by taut fb j e))
				(k2 #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (compose (imm_eco G) (compose (imm_hb G) (identity_on (imm_Fsc G)))) x b → related (closure (tso_order G)) x b" (!! within_chain y k1))
				(h #"tso_consistent G ∧ imm_wf G ∧ tso_events G → a ∈ ex_F G ∨ x ∈ ex_F G → related (imm_hb G) a x → related (closure (tso_order G)) a x" tr_hb_fence)
				(t #"related (closure (tso_order G)) a x → related (closure (tso_order G)) x b → related (closure (tso_order G)) a b" tr_tt)
				(k3 #"tso_consistent G ∧ imm_wf G ∧ tso_events G ∧ a ∈ ex_F G → related (imm_hb G) a x → related (compose (imm_eco G) (compose (imm_hb G) (identity_on (imm_Fsc G)))) x b → related (closure (tso_order G)) a b" (by taut k2 h t))
				(k4 #"tso_consistent G ∧ imm_wf G ∧ tso_events G ∧ a ∈ ex_F G → related (compose (imm_hb G) (compose (imm_eco G) (compose (imm_hb G) (identity_on (imm_Fsc G))))) a b → related (closure (tso_order G)) a b" (!! within_chain x k3))
				(by taut i fa k4)))
		(theorem F tr_bob ((G class) (a b set)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (imm_bob G) a b → related (closure (tso_order G)) a b"
			(proof
				(h #"related (imm_bob G) a b ↔ (related (ex_po G) a b ∧ b ∈ imm_Wrel G) ∨ (a ∈ imm_Racq G ∧ related (ex_po G) a b) ∨ (related (ex_po G) a b ∧ b ∈ ex_F G) ∨ (a ∈ ex_F G ∧ related (ex_po G) a b) ∨ (a ∈ imm_Wrel G ∧ (related (ex_po_loc G) a b ∧ b ∈ ex_W G))"
					related_imm_bob)
				(l #"related (ex_po_loc G) a b ↔ related (ex_po G) a b ∧ related (ex_same_loc G) a b" related_ex_po_loc)
				(w #"b ∈ imm_Wrel G ↔ b ∈ ex_W G ∧ at_least_rel (ex_ord G b)" in_imm_Wrel)
				(r #"a ∈ imm_Racq G ↔ a ∈ ex_R G ∧ at_least_acq (ex_ord G a)" in_imm_Racq)
				(n1 #"b ∈ ex_R G → ¬ b ∈ ex_W G" ex_R_not_W)
				(n2 #"b ∈ ex_R G → ¬ b ∈ ex_F G" ex_R_not_F)
				(n3 #"a ∈ ex_R G → ¬ a ∈ ex_W G" ex_R_not_W)
				(n4 #"a ∈ ex_W G → ¬ a ∈ ex_F G" ex_W_not_F)
				(p #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (ex_po G) a b → ¬ (a ∈ ex_W G ∧ b ∈ ex_R G) → related (closure (tso_order G)) a b" tr_po)
				(by taut h l w r n1 n2 n3 n4 p)))
		(theorem F tr_ppo ((G class) (a b set)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (imm_ppo G) a b → related (closure (tso_order G)) a b"
			(proof
				(o #"imm_wf G → related (imm_ppo G) a b → related (ex_po G) a b" imm_ppo_po)
				(u #"related (imm_ppo G) a b ↔ a ∈ ex_R G ∧ (related (closure (union_class (imm_deps G) (imm_rfi G))) a b ∧ b ∈ ex_W G)" related_imm_ppo)
				(n #"a ∈ ex_R G → ¬ a ∈ ex_W G" ex_R_not_W)
				(p #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (ex_po G) a b → ¬ (a ∈ ex_W G ∧ b ∈ ex_R G) → related (closure (tso_order G)) a b" tr_po)
				(by taut o u n p)))
		(theorem F tr_detour ((G class) (a b set)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (imm_detour G) a b → related (closure (tso_order G)) a b"
			(proof
				(e #"related (imm_moe G) a z ↔ related (ex_mo G) a z ∧ ¬ related (ex_po G) a z" related_imm_external)
				(h #"related (tso_implied G) a z ∨ related (tso_rfe G) a z ∨ related (ex_mo G) a z ∨ related (ex_fr G) a z → related (closure (tso_order G)) a z" tr_hb)
				(r #"related (imm_rfe G) z b → related (closure (tso_order G)) z b" tr_rfe)
				(t #"related (closure (tso_order G)) a z → related (closure (tso_order G)) z b → related (closure (tso_order G)) a b" tr_tt)
				(k #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (imm_moe G) a z → related (imm_rfe G) z b → related (closure (tso_order G)) a b" (by taut e h r t))
				(within_inter (!! within_chain z k))))
		(theorem F tr_strong ((G class) (a b set)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (compose (identity_on (imm_Wstrong G)) (compose (ex_po G) (identity_on (ex_W G)))) a b → related (closure (tso_order G)) a b"
			(proof
				(i #"related (compose (identity_on (imm_Wstrong G)) (compose (ex_po G) (identity_on (ex_W G)))) a b ↔ a ∈ imm_Wstrong G ∧ related (compose (ex_po G) (identity_on (ex_W G))) a b" related_identity_compose)
				(j #"related (compose (ex_po G) (identity_on (ex_W G))) a b ↔ related (ex_po G) a b ∧ b ∈ ex_W G" related_compose_identity)
				(n #"b ∈ ex_R G → ¬ b ∈ ex_W G" ex_R_not_W)
				(p #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (ex_po G) a b → ¬ (a ∈ ex_W G ∧ b ∈ ex_R G) → related (closure (tso_order G)) a b" tr_po)
				(by taut i j n p)))
		(theorem F pub imm_ar_tso ((G class) (a b set)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (imm_ar G) a b → related (closure (tso_order G)) a b"
			(proof (within_union (within_union (within_union (within_union (within_union (La1i tr_rfe) tr_bob) tr_ppo) tr_detour) tr_psc) tr_strong)))
		(theorem F tr_addr ((G class) (a b set)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (imm_addr G) a b → related (closure (tso_order G)) a b"
			(proof
				(h #"imm_wf G → related (imm_addr G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_access G)" imm_addr_at)
				(n #"a ∈ ex_R G → ¬ a ∈ ex_W G" ex_R_not_W)
				(p #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (ex_po G) a b → ¬ (a ∈ ex_W G ∧ b ∈ ex_R G) → related (closure (tso_order G)) a b" tr_po)
				(by taut h n p)))
		# --Coherence
		(theorem F tr_hb_irreflexive ((G class) (a set)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → ¬ related (imm_hb G) a a"
			(proof
				(h #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (imm_hb G) a a → tso_before G a a" imm_hb_tso)
				(u #"tso_before G a a ↔ related (ex_po G) a a ∨ (related (closure (tso_order G)) a a ∧ ∀ z (related (ex_po G) a z → related (closure (tso_order G)) a z))" (!! tr_before z))
				(w #"tso_consistent G ∧ imm_wf G ∧ tso_events G → ex_wf G" tr_ex)
				(o #"ex_wf G → irreflexive (ex_po G)" ex_po_irreflexive)
				(i #"irreflexive (ex_po G) → ¬ related (ex_po G) a a" irreflexive_at)
				(c #"tso_consistent G → ¬ related (closure (tso_order G)) a a" tso_order_acyclic)
				(by taut h u w o i c)))
		(theorem F tr_no_back ((G class) (a b set)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (imm_hb G) a b → ¬ (related (ex_mo G) b a ∨ related (ex_fr G) b a)"
			(proof
				(h #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (imm_hb G) a b → tso_before G a b" imm_hb_tso)
				(u #"tso_before G a b ↔ related (ex_po G) a b ∨ (related (closure (tso_order G)) a b ∧ ∀ z (related (ex_po G) b z → related (closure (tso_order G)) a z))" (!! tr_before z))
				(m #"related (ex_mo G) b a → related (ex_eco G) b a" ex_eco_mo)
				(f #"related (ex_fr G) b a → related (ex_eco G) b a" ex_eco_fr)
				(e #"tso_consistent G → ¬ (related (ex_po G) a b ∧ related (ex_eco G) b a)" tso_po_eco)
				(g #"related (tso_implied G) b a ∨ related (tso_rfe G) b a ∨ related (ex_mo G) b a ∨ related (ex_fr G) b a → related (closure (tso_order G)) b a" tr_hb)
				(t #"related (closure (tso_order G)) a b → related (closure (tso_order G)) b a → related (closure (tso_order G)) a a" tr_tt)
				(c #"tso_consistent G → ¬ related (closure (tso_order G)) a a" tso_order_acyclic)
				(by taut h u m f e g t c)))
		(theorem F tr_no_back_rf ((G class) (a b set)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (imm_hb G) a b → ¬ related (ex_rf G) b a"
			(proof
				(h #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (imm_hb G) a b → tso_before G a b" imm_hb_tso)
				(u #"tso_before G a b ↔ related (ex_po G) a b ∨ (related (closure (tso_order G)) a b ∧ ∀ z (related (ex_po G) b z → related (closure (tso_order G)) a z))" (!! tr_before z))
				(m #"related (ex_rf G) b a → related (ex_eco G) b a" ex_eco_rf)
				(e #"tso_consistent G → ¬ (related (ex_po G) a b ∧ related (ex_eco G) b a)" tso_po_eco)
				(r #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (ex_rf G) b a → (b ∈ ex_W G ∧ a ∈ ex_R G) ∧ (related (ex_po G) b a ∨ related (closure (tso_order G)) b a)" tr_rf)
				(p #"related (ex_po G) b a → related (imm_hb G) b a" imm_hb_po)
				(s #"related (imm_hb G) a b ∧ related (imm_hb G) b a → related (imm_hb G) a a" imm_hb_trans)
				(i #"tso_consistent G ∧ imm_wf G ∧ tso_events G → ¬ related (imm_hb G) a a" tr_hb_irreflexive)
				(t #"related (closure (tso_order G)) a b → related (closure (tso_order G)) b a → related (closure (tso_order G)) a a" tr_tt)
				(c #"tso_consistent G → ¬ related (closure (tso_order G)) a a" tso_order_acyclic)
				(by taut h u m e r p s i t c)))
		(theorem F tr_no_back_orf ((G class) (a b w set)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (imm_hb G) a b → related (ex_mo G) b w ∨ related (ex_fr G) b w → ¬ related (optional (ex_rf G)) w a"
			(proof
				(o #"related (optional (ex_rf G)) w a ↔ w = a ∨ related (ex_rf G) w a" related_optional)
				(n #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (imm_hb G) a b → ¬ (related (ex_mo G) b a ∨ related (ex_fr G) b a)" tr_no_back)
				(q1 #"w = a → (related (ex_mo G) b w ↔ related (ex_mo G) b a)" (by congr))
				(q2 #"w = a → (related (ex_fr G) b w ↔ related (ex_fr G) b a)" (by congr))
				(r #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (ex_rf G) w a → (w ∈ ex_W G ∧ a ∈ ex_R G) ∧ (related (ex_po G) w a ∨ related (closure (tso_order G)) w a)" tr_rf)
				(p #"related (ex_po G) w a → related (imm_hb G) w a" imm_hb_po)
				(s #"related (imm_hb G) w a ∧ related (imm_hb G) a b → related (imm_hb G) w b" imm_hb_trans)
				(nw #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (imm_hb G) w b → ¬ (related (ex_mo G) b w ∨ related (ex_fr G) b w)" tr_no_back)
				(h #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (imm_hb G) a b → tso_before G a b" imm_hb_tso)
				(u #"tso_before G a b ↔ related (ex_po G) a b ∨ (related (closure (tso_order G)) a b ∧ ∀ z (related (ex_po G) b z → related (closure (tso_order G)) a z))" (!! tr_before z))
				(m1 #"related (ex_mo G) b w → related (ex_eco G) b w" ex_eco_mo)
				(m2 #"related (ex_fr G) b w → related (ex_eco G) b w" ex_eco_fr)
				(m3 #"related (ex_rf G) w a → related (ex_eco G) w a" ex_eco_rf)
				(m4 #"related (ex_eco G) b w ∧ related (ex_eco G) w a → related (ex_eco G) b a" ex_eco_trans)
				(e #"tso_consistent G → ¬ (related (ex_po G) a b ∧ related (ex_eco G) b a)" tso_po_eco)
				(g #"related (tso_implied G) b w ∨ related (tso_rfe G) b w ∨ related (ex_mo G) b w ∨ related (ex_fr G) b w → related (closure (tso_order G)) b w" tr_hb)
				(t1 #"related (closure (tso_order G)) b w → related (closure (tso_order G)) w a → related (closure (tso_order G)) b a" tr_tt)
				(t2 #"related (closure (tso_order G)) a b → related (closure (tso_order G)) b a → related (closure (tso_order G)) a a" tr_tt)
				(c #"tso_consistent G → ¬ related (closure (tso_order G)) a a" tso_order_acyclic)
				(k1 #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (imm_hb G) a b → related (ex_mo G) b w ∨ related (ex_fr G) b w → related (ex_rf G) w a → ¬ related (ex_po G) w a" (by taut p s nw))
				(k2 #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (imm_hb G) a b → related (ex_mo G) b w ∨ related (ex_fr G) b w → related (ex_rf G) w a → ¬ related (closure (tso_order G)) w a" (by taut h u m1 m2 m3 m4 e g t1 t2 c))
				(by taut o n q1 q2 r k1 k2)))
		(theorem F tr_no_eco ((G class) (a b set)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G ∧ related (imm_hb G) a b → related (imm_eco G) b a → related empty_class a a"
			(proof
				(r #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (imm_hb G) a b → ¬ related (ex_rf G) b a" tr_no_back_rf)
				(o #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (imm_hb G) a b → related (ex_mo G) b w ∨ related (ex_fr G) b w → ¬ related (optional (ex_rf G)) w a" tr_no_back_orf)
				(k1 #"tso_consistent G ∧ imm_wf G ∧ tso_events G ∧ related (imm_hb G) a b → related (ex_rf G) b a → related empty_class a a" (by taut r))
				(k2 #"tso_consistent G ∧ imm_wf G ∧ tso_events G ∧ related (imm_hb G) a b → related (ex_mo G) b w → related (optional (ex_rf G)) w a → related empty_class a a" (by taut o))
				(k3 #"tso_consistent G ∧ imm_wf G ∧ tso_events G ∧ related (imm_hb G) a b → related (ex_fr G) b w → related (optional (ex_rf G)) w a → related empty_class a a" (by taut o))
				(within_union (within_union k1 (!! within_chain w k2)) (!! within_chain w k3))))
		(theorem F tr_none ((a b set)) #"¬ related empty_class a b" 'not_in_empty)
		(theorem F tr_coherent ((G class)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → imm_coherent G"
			(proof
				(o #"related (optional (imm_eco G)) y x ↔ y = x ∨ related (imm_eco G) y x" related_optional)
				(q #"y = x → (related (imm_hb G) x y ↔ related (imm_hb G) x x)" (by congr))
				(i #"tso_consistent G ∧ imm_wf G ∧ tso_events G → ¬ related (imm_hb G) x x" tr_hb_irreflexive)
				(e #"tso_consistent G ∧ imm_wf G ∧ tso_events G ∧ related (imm_hb G) x y → related (imm_eco G) y x → related empty_class x x" tr_no_eco)
				(k #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (imm_hb G) x y → related (optional (imm_eco G)) y x → related empty_class x x" (by taut o q i e))
				(c #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (compose (imm_hb G) (optional (imm_eco G))) x x → related empty_class x x" (!! within_chain y k))
				(n #"¬ related empty_class x x" tr_none)
				(m #"tso_consistent G ∧ imm_wf G ∧ tso_events G → ¬ related (compose (imm_hb G) (optional (imm_eco G))) x x" (by taut c n))
				(!! iald x m)))
		(theorem F tr_acyclic ((G class)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → acyclic (imm_ar G)"
			(proof
				(h #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (closure (imm_ar G)) z z → related (closure (tso_order G)) z z" (!! within_closure x y tr_t imm_ar_tso))
				(c #"tso_consistent G → ¬ related (closure (tso_order G)) z z" tso_order_acyclic)
				(n #"tso_consistent G ∧ imm_wf G ∧ tso_events G → ¬ related (closure (imm_ar G)) z z" (by taut h c))
				(!! iald z n)))
		# The conditions of atomicity are the same
		(theorem F tr_atomic ((G class)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → imm_atomic G"
			(proof
				(a #"tso_atomic G → inter_class (ex_rmw G) (compose (imm_fre G) (imm_moe G)) ⊆ empty_class" Lid)
				(q #"inter_class (ex_rmw G) (compose (imm_fre G) (imm_moe G)) ⊆ empty_class → inter_class (ex_rmw G) (compose (imm_fre G) (imm_moe G)) = empty_class" sub_empty)
				(by taut (tso_consistent G) a q (imm_atomic G))))
		(theorem F tr_publication ((G class)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → raw_publication G"
			(proof
				(i1 #"related (compose (identity_on (ex_W G)) (compose (ex_po G) (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G))))) x x ↔ x ∈ ex_W G ∧ related (compose (ex_po G) (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G)))) x x" related_identity_compose)
				(i2 #"related (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G))) y x ↔ y ∈ raw_barrier G ∧ related (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G)) y x" related_identity_compose)
				(b #"y ∈ raw_barrier G ↔ y ∈ imm_Wrel G ∨ y ∈ imm_Frel G" in_raw_barrier)
				(b1 #"y ∈ imm_Wrel G ↔ y ∈ ex_W G ∧ at_least_rel (ex_ord G y)" in_imm_Wrel)
				(b2 #"y ∈ imm_Frel G ↔ y ∈ ex_F G ∧ at_least_rel (ex_ord G y)" in_imm_Frel)
				(n1 #"y ∈ ex_R G → ¬ y ∈ ex_W G" ex_R_not_W)
				(n2 #"y ∈ ex_R G → ¬ y ∈ ex_F G" ex_R_not_F)
				(p #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (ex_po G) x y → ¬ (x ∈ ex_W G ∧ y ∈ ex_R G) → related (closure (tso_order G)) x y" tr_po)
				(s #"tso_consistent G ∧ imm_wf G ∧ tso_events G → related (star (union_class (imm_ar G) (imm_addr G))) y c → y = c ∨ related (closure (tso_order G)) y c" (!! within_star u v tr_t (within_weak (within_union imm_ar_tso tr_addr))))
				(q #"y = c → (related (closure (tso_order G)) x y ↔ related (closure (tso_order G)) x c)" (by congr))
				(t1 #"related (closure (tso_order G)) x y → related (closure (tso_order G)) y c → related (closure (tso_order G)) x c" tr_tt)
				(w #"tso_consistent G ∧ imm_wf G ∧ tso_events G → ex_wf G" tr_ex)
				(e #"ex_wf G → x ∈ ex_W G → related (ex_eco G) c x → related (ex_mo G) c x ∨ related (ex_fr G) c x" ex_eco_into_write)
				(g #"related (tso_implied G) c x ∨ related (tso_rfe G) c x ∨ related (ex_mo G) c x ∨ related (ex_fr G) c x → related (closure (tso_order G)) c x" tr_hb)
				(t2 #"related (closure (tso_order G)) x c → related (closure (tso_order G)) c x → related (closure (tso_order G)) x x" tr_tt)
				(k1 #"tso_consistent G ∧ imm_wf G ∧ tso_events G ∧ x ∈ ex_W G ∧ related (closure (tso_order G)) x y → related (star (union_class (imm_ar G) (imm_addr G))) y c → related (ex_eco G) c x → related (closure (tso_order G)) x x" (by taut s q t1 w e g t2))
				(k2 #"tso_consistent G ∧ imm_wf G ∧ tso_events G ∧ x ∈ ex_W G ∧ related (closure (tso_order G)) x y → related (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G)) y x → related (closure (tso_order G)) x x" (!! within_chain c k1))
				(k3 #"tso_consistent G ∧ imm_wf G ∧ tso_events G ∧ x ∈ ex_W G → related (ex_po G) x y → related (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G))) y x → related (closure (tso_order G)) x x" (by taut k2 i2 b b1 b2 n1 n2 p))
				(k4 #"tso_consistent G ∧ imm_wf G ∧ tso_events G ∧ x ∈ ex_W G → related (compose (ex_po G) (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G)))) x x → related (closure (tso_order G)) x x" (!! within_chain y k3))
				(c0 #"tso_consistent G → ¬ related (closure (tso_order G)) x x" tso_order_acyclic)
				(n #"tso_consistent G ∧ imm_wf G ∧ tso_events G → ¬ related (compose (identity_on (ex_W G)) (compose (ex_po G) (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G))))) x x" (by taut i1 k4 c0))
				(!! iald x n)))
		(theorem F pub tso_raw ((G class)) #"tso_consistent G ∧ imm_wf G ∧ tso_events G → raw_consistent G"
			(proof
				(w #"tso_consistent G → ex_wf G ∧ ex_complete G" tso_wf)
				(c #"tso_consistent G ∧ imm_wf G ∧ tso_events G → imm_coherent G" tr_coherent)
				(a #"tso_consistent G ∧ imm_wf G ∧ tso_events G → imm_atomic G" tr_atomic)
				(r #"tso_consistent G ∧ imm_wf G ∧ tso_events G → acyclic (imm_ar G)" tr_acyclic)
				(p #"tso_consistent G ∧ imm_wf G ∧ tso_events G → raw_publication G" tr_publication)
				(by taut w c a r p (raw_consistent G) (imm_consistent G))))))
