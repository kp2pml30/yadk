(define-library (model memory tso tso)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model memory exec derived) F) model/memory/exec/derived:))
	(export F)
	(begin
		(define F (unit "model/memory/tso/tso"))
		(import-unit F model/memory/exec/derived:F)
		(def F domain_class ((R class) (dummy x y set)) class #"{x | ∃ y related R x y}")
		(def F range_class ((R class) (dummy x y set)) class #"{y | ∃ x related R x y}")
		(def F tso_external ((G R class)) class #"minus_class R (ex_po G)")
		(def F tso_rfe ((G class)) class #"tso_external G (ex_rf G)")
		(def F tso_moe ((G class)) class #"tso_external G (ex_mo G)")
		(def F tso_fre ((G class)) class #"tso_external G (ex_fr G)")
		(def F tso_ppo ((G class)) class #"minus_class (restrict (ex_po G) (ex_access G)) (cross_class (ex_W G) (ex_R G))")
		(def F tso_fence ((G class) (dummy x y z set)) class
			#"relation x y ((x ∈ ex_access G ∧ y ∈ ex_access G) ∧ ∃ z (z ∈ ex_F G ∧ related (ex_po G) x z ∧ related (ex_po G) z y))")
		(def F tso_implied ((G class) (dummy x y set)) class
			#"relation x y (related (ex_po G) x y ∧ ((x ∈ ex_W G ∧ y ∈ domain_class (ex_rmw G)) ∨ (x ∈ range_class (ex_rmw G) ∧ y ∈ ex_R G)))")
		(def F tso_hb ((G class)) class
			#"union_class (union_class (union_class (union_class (union_class (tso_ppo G) (tso_fence G)) (tso_implied G)) (tso_rfe G)) (ex_mo G)) (ex_fr G)")
		(def F tso_sc_per_loc ((G class)) wff #"irreflexive (compose (ex_po G) (ex_eco G))")
		(def F tso_atomic ((G class)) wff #"inter_class (ex_rmw G) (compose (tso_fre G) (tso_moe G)) ⊆ empty_class")
		(def F tso_consistent ((G class)) wff #"(ex_wf G ∧ ex_complete G) ∧ tso_sc_per_loc G ∧ tso_atomic G ∧ acyclic (tso_hb G)")
		(theorem F pub in_domain_class ((R class) (a set) (bound y set)) #"a ∈ domain_class R ↔ ∃ y related R a y"
			(proof (c #"x = a → (∃ y related R x y ↔ ∃ y related R a y)" (by congr)) (!! in_abs x c)))
		(theorem F pub in_range_class ((R class) (a set) (bound x set)) #"a ∈ range_class R ↔ ∃ x related R x a"
			(proof (c #"y = a → (∃ x related R x y ↔ ∃ x related R x a)" (by congr)) (!! in_abs y c)))
		(theorem F pub related_tso_external ((G R class) (a b set)) #"related (tso_external G R) a b ↔ related R a b ∧ ¬ related (ex_po G) a b"
			'related_minus)
		(theorem F pub tso_external_sub ((G R class)) #"tso_external G R ⊆ R" 'minus_sub)
		(theorem F pub related_tso_ppo ((G class) (a b set))
			#"related (tso_ppo G) a b ↔ (related (ex_po G) a b ∧ a ∈ ex_access G ∧ b ∈ ex_access G) ∧ ¬ (a ∈ ex_W G ∧ b ∈ ex_R G)"
			(proof
				(m #"related (tso_ppo G) a b ↔ related (restrict (ex_po G) (ex_access G)) a b ∧ ¬ related (cross_class (ex_W G) (ex_R G)) a b" related_minus)
				(r #"related (restrict (ex_po G) (ex_access G)) a b ↔ related (ex_po G) a b ∧ a ∈ ex_access G ∧ b ∈ ex_access G" related_restrict)
				(c #"related (cross_class (ex_W G) (ex_R G)) a b ↔ a ∈ ex_W G ∧ b ∈ ex_R G" related_cross)
				(by taut m r c)))
		(theorem F pub related_tso_fence ((G class) (a b set) (bound z set))
			#"related (tso_fence G) a b ↔ (a ∈ ex_access G ∧ b ∈ ex_access G) ∧ ∃ z (z ∈ ex_F G ∧ related (ex_po G) a z ∧ related (ex_po G) z b)"
			(proof
				(c #"x = a ∧ y = b → ((x ∈ ex_access G ∧ y ∈ ex_access G) ∧ ∃ z (z ∈ ex_F G ∧ related (ex_po G) x z ∧ related (ex_po G) z y) ↔ (a ∈ ex_access G ∧ b ∈ ex_access G) ∧ ∃ z (z ∈ ex_F G ∧ related (ex_po G) a z ∧ related (ex_po G) z b))"
					(by congr))
				(!! related_relation x y c)))
		(theorem F pub related_tso_implied ((G class) (a b set))
			#"related (tso_implied G) a b ↔ related (ex_po G) a b ∧ ((a ∈ ex_W G ∧ b ∈ domain_class (ex_rmw G)) ∨ (a ∈ range_class (ex_rmw G) ∧ b ∈ ex_R G))"
			(proof
				(c #"x = a ∧ y = b → (related (ex_po G) x y ∧ ((x ∈ ex_W G ∧ y ∈ domain_class (ex_rmw G)) ∨ (x ∈ range_class (ex_rmw G) ∧ y ∈ ex_R G)) ↔ related (ex_po G) a b ∧ ((a ∈ ex_W G ∧ b ∈ domain_class (ex_rmw G)) ∨ (a ∈ range_class (ex_rmw G) ∧ b ∈ ex_R G)))"
					(by congr))
				(!! related_relation x y c)))
		(theorem F pub related_tso_hb ((G class) (a b set))
			#"related (tso_hb G) a b ↔ related (tso_ppo G) a b ∨ related (tso_fence G) a b ∨ related (tso_implied G) a b ∨ related (tso_rfe G) a b ∨ related (ex_mo G) a b ∨ related (ex_fr G) a b"
			(proof
				(u5 #"related (tso_hb G) a b ↔ related (union_class (union_class (union_class (union_class (tso_ppo G) (tso_fence G)) (tso_implied G)) (tso_rfe G)) (ex_mo G)) a b ∨ related (ex_fr G) a b"
					related_union)
				(u4 #"related (union_class (union_class (union_class (union_class (tso_ppo G) (tso_fence G)) (tso_implied G)) (tso_rfe G)) (ex_mo G)) a b ↔ related (union_class (union_class (union_class (tso_ppo G) (tso_fence G)) (tso_implied G)) (tso_rfe G)) a b ∨ related (ex_mo G) a b"
					related_union)
				(u3 #"related (union_class (union_class (union_class (tso_ppo G) (tso_fence G)) (tso_implied G)) (tso_rfe G)) a b ↔ related (union_class (union_class (tso_ppo G) (tso_fence G)) (tso_implied G)) a b ∨ related (tso_rfe G) a b"
					related_union)
				(u2 #"related (union_class (union_class (tso_ppo G) (tso_fence G)) (tso_implied G)) a b ↔ related (union_class (tso_ppo G) (tso_fence G)) a b ∨ related (tso_implied G) a b"
					related_union)
				(u1 #"related (union_class (tso_ppo G) (tso_fence G)) a b ↔ related (tso_ppo G) a b ∨ related (tso_fence G) a b" related_union)
				(by taut u5 u4 u3 u2 u1)))
		(theorem F pub tso_ppo_po ((G class) (a b set)) #"related (tso_ppo G) a b → related (ex_po G) a b"
			(proof
				(p #"related (tso_ppo G) a b ↔ (related (ex_po G) a b ∧ a ∈ ex_access G ∧ b ∈ ex_access G) ∧ ¬ (a ∈ ex_W G ∧ b ∈ ex_R G)" related_tso_ppo)
				(by taut p)))
		(theorem F pub tso_fence_po ((G class) (a b set)) #"ex_wf G → related (tso_fence G) a b → related (ex_po G) a b"
			(proof
				(f #"related (tso_fence G) a b ↔ (a ∈ ex_access G ∧ b ∈ ex_access G) ∧ ∃ z (z ∈ ex_F G ∧ related (ex_po G) a z ∧ related (ex_po G) z b)"
					(!! related_tso_fence z))
				(o #"ex_wf G → strict_order (ex_E G) (ex_po G)" ex_po_order)
				(t #"strict_order (ex_E G) (ex_po G) → related (ex_po G) a z ∧ related (ex_po G) z b → related (ex_po G) a b" strict_order_trans)
				(k #"ex_wf G → (z ∈ ex_F G ∧ related (ex_po G) a z ∧ related (ex_po G) z b → related (ex_po G) a b)" (by taut o t))
				(g #"ex_wf G → (∃ z (z ∈ ex_F G ∧ related (ex_po G) a z ∧ related (ex_po G) z b) → related (ex_po G) a b)" (!! opsElim z k))
				(by taut f g)))
		(theorem F pub tso_implied_po ((G class) (a b set)) #"related (tso_implied G) a b → related (ex_po G) a b"
			(proof
				(i #"related (tso_implied G) a b ↔ related (ex_po G) a b ∧ ((a ∈ ex_W G ∧ b ∈ domain_class (ex_rmw G)) ∨ (a ∈ range_class (ex_rmw G) ∧ b ∈ ex_R G))"
					related_tso_implied)
				(by taut i)))
		(theorem F pub tso_hb_in ((G class) (a b set))
			#"ex_wf G → related (tso_hb G) a b → related (ex_po G) a b ∨ related (ex_rf G) a b ∨ related (ex_mo G) a b ∨ related (ex_fr G) a b"
			(proof
				(h #"related (tso_hb G) a b ↔ related (tso_ppo G) a b ∨ related (tso_fence G) a b ∨ related (tso_implied G) a b ∨ related (tso_rfe G) a b ∨ related (ex_mo G) a b ∨ related (ex_fr G) a b"
					related_tso_hb)
				(p #"related (tso_ppo G) a b → related (ex_po G) a b" tso_ppo_po)
				(f #"ex_wf G → related (tso_fence G) a b → related (ex_po G) a b" tso_fence_po)
				(i #"related (tso_implied G) a b → related (ex_po G) a b" tso_implied_po)
				(e #"related (tso_rfe G) a b ↔ related (ex_rf G) a b ∧ ¬ related (ex_po G) a b" related_tso_external)
				(by taut h p f i e)))
		(theorem F pub tso_wf ((G class)) #"tso_consistent G → ex_wf G ∧ ex_complete G"
			(proof
				(u #"tso_consistent G ↔ (ex_wf G ∧ ex_complete G) ∧ tso_sc_per_loc G ∧ tso_atomic G ∧ acyclic (tso_hb G)" Lbiid)
				(by taut u)))
		(theorem F pub tso_po_eco ((G class) (a b set)) #"tso_consistent G → ¬ (related (ex_po G) a b ∧ related (ex_eco G) b a)"
			(proof
				(u #"tso_consistent G ↔ (ex_wf G ∧ ex_complete G) ∧ tso_sc_per_loc G ∧ tso_atomic G ∧ acyclic (tso_hb G)" Lbiid)
				(i #"tso_sc_per_loc G → ¬ related (compose (ex_po G) (ex_eco G)) a a" irreflexive_at)
				(c #"related (compose (ex_po G) (ex_eco G)) a a ↔ ∃ z (related (ex_po G) a z ∧ related (ex_eco G) z a)" (!! related_compose z))
				(h #"related (ex_po G) a b ∧ related (ex_eco G) b a → related (ex_po G) a b ∧ related (ex_eco G) b a" Lid)
				(e #"related (ex_po G) a b ∧ related (ex_eco G) b a → ∃ z (related (ex_po G) a z ∧ related (ex_eco G) z a)" (by exi h b))
				(by taut u i c e)))
		(theorem F pub tso_atomic_at ((G class) (a b c set))
			#"tso_consistent G → related (ex_rmw G) a b → ¬ (related (tso_fre G) a c ∧ related (tso_moe G) c b)"
			(proof
				(u #"tso_consistent G ↔ (ex_wf G ∧ ex_complete G) ∧ tso_sc_per_loc G ∧ tso_atomic G ∧ acyclic (tso_hb G)" Lbiid)
				(s #"tso_atomic G → related (inter_class (ex_rmw G) (compose (tso_fre G) (tso_moe G))) a b → related empty_class a b" related_sub)
				(r #"related empty_class a b ↔ pair a b ∈ empty_class" Lbiid)
				(n #"¬ pair a b ∈ empty_class" not_in_empty)
				(i #"related (inter_class (ex_rmw G) (compose (tso_fre G) (tso_moe G))) a b ↔ related (ex_rmw G) a b ∧ related (compose (tso_fre G) (tso_moe G)) a b"
					related_inter)
				(m #"related (compose (tso_fre G) (tso_moe G)) a b ↔ ∃ z (related (tso_fre G) a z ∧ related (tso_moe G) z b)" (!! related_compose z))
				(h #"related (tso_fre G) a c ∧ related (tso_moe G) c b → related (tso_fre G) a c ∧ related (tso_moe G) c b" Lid)
				(e #"related (tso_fre G) a c ∧ related (tso_moe G) c b → ∃ z (related (tso_fre G) a z ∧ related (tso_moe G) z b)" (by exi h c))
				(by taut u s r n i m e)))
		(theorem F pub tso_hb_acyclic ((G class) (a set)) #"tso_consistent G → ¬ related (closure (tso_hb G)) a a"
			(proof
				(u #"tso_consistent G ↔ (ex_wf G ∧ ex_complete G) ∧ tso_sc_per_loc G ∧ tso_atomic G ∧ acyclic (tso_hb G)" Lbiid)
				(c #"acyclic (tso_hb G) → ¬ related (closure (tso_hb G)) a a" acyclic_at)
				(by taut u c)))
		(theorem F tso_hb_none ((a b set)) #"¬ related (tso_hb empty_class) a b"
			(proof
				(w #"ex_wf empty_class" ex_wf_empty)
				(hi #"ex_wf empty_class → related (tso_hb empty_class) a b → related (ex_po empty_class) a b ∨ related (ex_rf empty_class) a b ∨ related (ex_mo empty_class) a b ∨ related (ex_fr empty_class) a b"
					tso_hb_in)
				(m1 #"¬ related (ex_po empty_class) a b" related_none)
				(m2 #"¬ related (ex_rf empty_class) a b" related_none)
				(m3 #"¬ related (ex_mo empty_class) a b" related_none)
				(fa #"ex_wf empty_class → related (ex_fr empty_class) a b → (a ∈ ex_R empty_class ∧ b ∈ ex_W empty_class) ∧ ex_loc empty_class a = ex_loc empty_class b"
					ex_fr_at)
				(rn #"¬ a ∈ ex_R empty_class" read_none)
				(by taut w hi m1 m2 m3 fa rn)))
		(theorem F pub tso_consistent_empty () #"tso_consistent empty_class"
			(proof
				(w #"ex_wf empty_class" ex_wf_empty)
				(c #"ex_complete empty_class" ex_complete_empty)
				(n1 #"¬ related (ex_po empty_class) x z" related_none)
				(n2 #"¬ related (ex_po empty_class) x x" related_none)
				(k #"T. → (related (ex_po empty_class) x z ∧ related (ex_eco empty_class) z x → related (ex_po empty_class) x x)" (by taut n1))
				(g #"T. → (∃ z (related (ex_po empty_class) x z ∧ related (ex_eco empty_class) z x) → related (ex_po empty_class) x x)" (!! opsElim z k))
				(cc #"related (compose (ex_po empty_class) (ex_eco empty_class)) x x ↔ ∃ z (related (ex_po empty_class) x z ∧ related (ex_eco empty_class) z x)"
					(!! related_compose z))
				(tr #"T." tru)
				(ns #"¬ related (compose (ex_po empty_class) (ex_eco empty_class)) x x" (by taut g n2 cc tr))
				(sc #"tso_sc_per_loc empty_class" (!! ax_gen x ns))
				(il #"inter_class (ex_rmw empty_class) (compose (tso_fre empty_class) (tso_moe empty_class)) ⊆ ex_rmw empty_class" inter_sub_left)
				(fe #"ex_rmw empty_class = empty_class" field_empty)
				(se #"ex_rmw empty_class = empty_class → ex_rmw empty_class ⊆ empty_class" sub_of_eq)
				(st #"inter_class (ex_rmw empty_class) (compose (tso_fre empty_class) (tso_moe empty_class)) ⊆ ex_rmw empty_class ∧ ex_rmw empty_class ⊆ empty_class → tso_atomic empty_class"
					sub_trans)
				(nh #"¬ related (tso_hb empty_class) x y" tso_hb_none)
				(ni #"¬ related (tso_hb empty_class) x x" tso_hb_none)
				(nt #"related (tso_hb empty_class) x y ∧ related (tso_hb empty_class) y z → related (tso_hb empty_class) x z" (by taut nh))
				(ao #"irreflexive (tso_hb empty_class) ∧ transitive (tso_hb empty_class) → acyclic (tso_hb empty_class)" acyclic_of_order)
				(ir #"irreflexive (tso_hb empty_class)" (!! ax_gen x ni))
				(tv #"transitive (tso_hb empty_class)" (!! ax_gen x (!! ax_gen y (!! ax_gen z nt))))
				(ac #"acyclic (tso_hb empty_class)" (by taut ao ir tv))
				(u #"tso_consistent empty_class ↔ (ex_wf empty_class ∧ ex_complete empty_class) ∧ tso_sc_per_loc empty_class ∧ tso_atomic empty_class ∧ acyclic (tso_hb empty_class)" Lbiid)
				(by taut w c sc il fe se st ac u)))))
