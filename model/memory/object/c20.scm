(define-library (model memory object c20)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model memory object object) F) model/memory/object/object:))
	(export F)
	(begin
		(define F (unit "model/memory/object/c20"))
		(import-unit F model/memory/object/object:F)
		(def F at_least_rlx ((O class)) wff #"O = ord_rlx ∨ O = ord_acq ∨ O = ord_rel ∨ O = ord_acqrel ∨ O = ord_sc")
		(def F rlx_up ((G C class) (dummy x set)) class #"{x | x ∈ C ∧ at_least_rlx (ex_ord G x)}")
		(def F acq_up ((G C class) (dummy x set)) class #"{x | x ∈ C ∧ at_least_acq (ex_ord G x)}")
		(def F rel_up ((G C class) (dummy x set)) class #"{x | x ∈ C ∧ at_least_rel (ex_ord G x)}")
		(def F sw_path ((G class)) class
			#"compose (optional (compose (identity_on (ex_F G)) (ex_po G))) (compose (identity_on (rlx_up G (ex_W G))) (compose (star (compose (ex_rf G) (ex_rmw G))) (compose (ex_rf G) (compose (identity_on (rlx_up G (ex_R G))) (optional (compose (ex_po G) (identity_on (ex_F G))))))))")
		(def F object_sw ((G class)) class #"compose (identity_on (rel_up G (ex_E G))) (compose (sw_path G) (identity_on (acq_up G (ex_E G))))")
		(def F object_hb ((G class)) class #"closure (union_class (ex_po G) (object_sw G))")
		(def F rpo_step ((G class)) class
			#"union_class (union_class (union_class (compose (identity_on (rlx_up G (ex_R G))) (compose (ex_po G) (identity_on (acq_up G (ex_F G))))) (compose (identity_on (acq_up G (ex_E G))) (ex_po G))) (compose (ex_po G) (identity_on (rel_up G (ex_E G))))) (compose (identity_on (rel_up G (ex_F G))) (compose (ex_po G) (identity_on (rlx_up G (ex_W G)))))")
		(def F object_rpo ((G class)) class #"closure (rpo_step G)")
		(def F object_rhb ((G class)) class #"closure (union_class (union_class (ex_po_loc G) (object_rpo G)) (object_sw G))")
		(def F object_coherent ((G class)) wff #"irreflexive (compose (object_rhb G) (optional (ex_eco G)))")
		(def F object_atomic ((G class)) wff #"inter_class (ex_rmw G) (compose (ex_fr G) (ex_mo G)) = empty_class")
		(def F object_consistent ((G class)) wff #"(ex_wf G ∧ wf_new G ∧ typed G ∧ fresh G) ∧ (object_coherent G ∧ object_atomic G)")
		(theorem F pub in_rlx_up ((G C class) (a set)) #"a ∈ rlx_up G C ↔ a ∈ C ∧ at_least_rlx (ex_ord G a)"
			(proof (c #"x = a → (x ∈ C ∧ at_least_rlx (ex_ord G x) ↔ a ∈ C ∧ at_least_rlx (ex_ord G a))" (by subst)) (!! in_abs x c)))
		(theorem F pub in_acq_up ((G C class) (a set)) #"a ∈ acq_up G C ↔ a ∈ C ∧ at_least_acq (ex_ord G a)"
			(proof (c #"x = a → (x ∈ C ∧ at_least_acq (ex_ord G x) ↔ a ∈ C ∧ at_least_acq (ex_ord G a))" (by subst)) (!! in_abs x c)))
		(theorem F pub in_rel_up ((G C class) (a set)) #"a ∈ rel_up G C ↔ a ∈ C ∧ at_least_rel (ex_ord G a)"
			(proof (c #"x = a → (x ∈ C ∧ at_least_rel (ex_ord G x) ↔ a ∈ C ∧ at_least_rel (ex_ord G a))" (by subst)) (!! in_abs x c)))
		(theorem F pub related_guard_left ((C R class) (a b set)) #"related (compose (identity_on C) R) a b ↔ a ∈ C ∧ related R a b"
			(proof
				(c #"related (compose (identity_on C) R) a b ↔ ∃ z (related (identity_on C) a z ∧ related R z b)" (!! related_compose z))
				(i #"related (identity_on C) a z ↔ a ∈ C ∧ a = z" related_identity_on)
				(e #"a = z → (related R a b ↔ related R z b)" (by subst))
				(f #"related (identity_on C) a z ∧ related R z b → a ∈ C ∧ related R a b" (by taut i e))
				(g #"∃ z (related (identity_on C) a z ∧ related R z b) → a ∈ C ∧ related R a b" (!! eex z f))
				(i2 #"related (identity_on C) a a ↔ a ∈ C ∧ a = a" related_identity_on)
				(r #"a = a" mEqId)
				(h #"a ∈ C ∧ related R a b → related (identity_on C) a a ∧ related R a b" (by taut i2 r))
				(k #"a ∈ C ∧ related R a b → ∃ z (related (identity_on C) a z ∧ related R z b)" (by exi h a))
				(by taut c g k)))
		(theorem F pub related_guard_right ((C R class) (a b set)) #"related (compose R (identity_on C)) a b ↔ related R a b ∧ b ∈ C"
			(proof
				(c #"related (compose R (identity_on C)) a b ↔ ∃ z (related R a z ∧ related (identity_on C) z b)" (!! related_compose z))
				(i #"related (identity_on C) z b ↔ z ∈ C ∧ z = b" related_identity_on)
				(e #"z = b → (related R a z ∧ z ∈ C ↔ related R a b ∧ b ∈ C)" (by subst))
				(f #"related R a z ∧ related (identity_on C) z b → related R a b ∧ b ∈ C" (by taut i e))
				(g #"∃ z (related R a z ∧ related (identity_on C) z b) → related R a b ∧ b ∈ C" (!! eex z f))
				(i2 #"related (identity_on C) b b ↔ b ∈ C ∧ b = b" related_identity_on)
				(r #"b = b" mEqId)
				(h #"related R a b ∧ b ∈ C → related R a b ∧ related (identity_on C) b b" (by taut i2 r))
				(k #"related R a b ∧ b ∈ C → ∃ z (related R a z ∧ related (identity_on C) z b)" (by exi h b))
				(by taut c g k)))
		(theorem F pub compose_on ((C R S class) (bound x y set))
			#"∀ x ∀ y (related (compose R S) x y → x ∈ C ∧ y ∈ C) → relation_on C (compose R S)"
			(proof
				(hh #"∀ x ∀ y (related (compose R S) x y → x ∈ C ∧ y ∈ C) → ∀ x ∀ y (related (compose R S) x y → x ∈ C ∧ y ∈ C)" Lid)
				(i #"∀ x ∀ y (related (compose R S) x y → x ∈ C ∧ y ∈ C) → (related (compose R S) u v → u ∈ C ∧ v ∈ C)" (by inst hh u v))
				(c #"related (compose R S) u v ↔ ∃ z (related R u z ∧ related S z v)" (!! related_compose z))
				(h #"∀ x ∀ y (related (compose R S) x y → x ∈ C ∧ y ∈ C) ∧ ∃ z (related R u z ∧ related S z v) → u ∈ C ∧ v ∈ C" (by taut i c))
				(!! relation_on_relation u v h)))
		(theorem F pub compose_sub ((R S T class) (bound x y set))
			#"∀ x ∀ y (related (compose R S) x y → related T x y) → compose R S ⊆ T"
			(proof
				(hh #"∀ x ∀ y (related (compose R S) x y → related T x y) → ∀ x ∀ y (related (compose R S) x y → related T x y)" Lid)
				(i #"∀ x ∀ y (related (compose R S) x y → related T x y) → (related (compose R S) u v → related T u v)" (by inst hh u v))
				(c #"related (compose R S) u v ↔ ∃ z (related R u z ∧ related S z v)" (!! related_compose z))
				(h #"∀ x ∀ y (related (compose R S) x y → related T x y) ∧ ∃ z (related R u z ∧ related S z v) → related T u v" (by taut i c))
				(!! relation_sub u v h)))
		(theorem F pub related_object_sw ((G class) (a b set))
			#"related (object_sw G) a b ↔ a ∈ rel_up G (ex_E G) ∧ (related (sw_path G) a b ∧ b ∈ acq_up G (ex_E G))"
			(proof
				(l #"related (object_sw G) a b ↔ a ∈ rel_up G (ex_E G) ∧ related (compose (sw_path G) (identity_on (acq_up G (ex_E G)))) a b" related_guard_left)
				(r #"related (compose (sw_path G) (identity_on (acq_up G (ex_E G)))) a b ↔ related (sw_path G) a b ∧ b ∈ acq_up G (ex_E G)" related_guard_right)
				(by taut l r)))
		(theorem F pub object_sw_on ((G class)) #"relation_on (ex_E G) (object_sw G)"
			(proof
				(u #"related (object_sw G) x y ↔ x ∈ rel_up G (ex_E G) ∧ (related (sw_path G) x y ∧ y ∈ acq_up G (ex_E G))" related_object_sw)
				(m1 #"x ∈ rel_up G (ex_E G) ↔ x ∈ ex_E G ∧ at_least_rel (ex_ord G x)" in_rel_up)
				(m2 #"y ∈ acq_up G (ex_E G) ↔ y ∈ ex_E G ∧ at_least_acq (ex_ord G y)" in_acq_up)
				(k #"related (object_sw G) x y → x ∈ ex_E G ∧ y ∈ ex_E G" (by taut u m1 m2))
				(al #"∀ x ∀ y (related (object_sw G) x y → x ∈ ex_E G ∧ y ∈ ex_E G)" (!! ax_gen x (!! ax_gen y k)))
				(o #"∀ x ∀ y (related (object_sw G) x y → x ∈ ex_E G ∧ y ∈ ex_E G) → relation_on (ex_E G) (object_sw G)" compose_on)
				(by taut al o)))
		(theorem F pub object_sw_sub_hb ((G class)) #"object_sw G ⊆ object_hb G"
			(proof
				(u #"related (union_class (ex_po G) (object_sw G)) x y ↔ related (ex_po G) x y ∨ related (object_sw G) x y" related_union)
				(b #"related (union_class (ex_po G) (object_sw G)) x y → related (object_hb G) x y" related_closure_base)
				(k #"related (object_sw G) x y → related (object_hb G) x y" (by taut u b))
				(al #"∀ x ∀ y (related (object_sw G) x y → related (object_hb G) x y)" (!! ax_gen x (!! ax_gen y k)))
				(o #"∀ x ∀ y (related (object_sw G) x y → related (object_hb G) x y) → object_sw G ⊆ object_hb G" compose_sub)
				(by taut al o)))
		# The program order of a well formed graph is a transitive relation on its events
		(theorem F po_parts ((G class)) #"ex_wf G → relation_on (ex_E G) (ex_po G) ∧ transitive (ex_po G)"
			(proof
				(o #"ex_wf G → strict_order (ex_E G) (ex_po G)" ex_po_order)
				(so #"strict_order (ex_E G) (ex_po G) ↔ relation_on (ex_E G) (ex_po G) ∧ irreflexive (ex_po G) ∧ transitive (ex_po G)" Lbiid)
				(by taut o so)))
		(theorem F pub ex_po_sub_hb ((G class)) #"ex_wf G → ex_po G ⊆ object_hb G"
			(proof
				(p #"ex_wf G → relation_on (ex_E G) (ex_po G) ∧ transitive (ex_po G)" po_parts)
				(u #"related (union_class (ex_po G) (object_sw G)) x y ↔ related (ex_po G) x y ∨ related (object_sw G) x y" related_union)
				(b #"related (union_class (ex_po G) (object_sw G)) x y → related (object_hb G) x y" related_closure_base)
				(k #"related (ex_po G) x y → related (object_hb G) x y" (by taut u b))
				(al #"∀ x ∀ y (related (ex_po G) x y → related (object_hb G) x y)" (!! ax_gen x (!! ax_gen y k)))
				(s #"relation_on (ex_E G) (ex_po G) → ∀ x ∀ y (related (ex_po G) x y → related (object_hb G) x y) → ex_po G ⊆ object_hb G" sub_of_related)
				(by taut p al s)))
		(theorem F pub object_hb_trans ((G class) (a b c set)) #"related (object_hb G) a b ∧ related (object_hb G) b c → related (object_hb G) a c"
			'related_closure_trans)
		(theorem F pub object_hb_on ((G class)) #"ex_wf G → relation_on (ex_E G) (object_hb G)"
			(proof
				(p #"ex_wf G → relation_on (ex_E G) (ex_po G) ∧ transitive (ex_po G)" po_parts)
				(s #"relation_on (ex_E G) (object_sw G)" object_sw_on)
				(u #"relation_on (ex_E G) (ex_po G) ∧ relation_on (ex_E G) (object_sw G) → relation_on (ex_E G) (union_class (ex_po G) (object_sw G))" relation_on_union)
				(cl #"relation_on (ex_E G) (union_class (ex_po G) (object_sw G)) → relation_on (ex_E G) (object_hb G)" relation_on_closure)
				(by taut p s u cl)))
		(theorem F pub rpo_step_sub_po ((G class)) #"rpo_step G ⊆ ex_po G"
			(proof
				(l1 #"related (compose (identity_on (rlx_up G (ex_R G))) (compose (ex_po G) (identity_on (acq_up G (ex_F G))))) x y ↔ x ∈ rlx_up G (ex_R G) ∧ related (compose (ex_po G) (identity_on (acq_up G (ex_F G)))) x y" related_guard_left)
				(r1 #"related (compose (ex_po G) (identity_on (acq_up G (ex_F G)))) x y ↔ related (ex_po G) x y ∧ y ∈ acq_up G (ex_F G)" related_guard_right)
				(k1 #"related (compose (identity_on (rlx_up G (ex_R G))) (compose (ex_po G) (identity_on (acq_up G (ex_F G))))) x y → related (ex_po G) x y" (by taut l1 r1))
				(a1 #"∀ x ∀ y (related (compose (identity_on (rlx_up G (ex_R G))) (compose (ex_po G) (identity_on (acq_up G (ex_F G))))) x y → related (ex_po G) x y)" (!! ax_gen x (!! ax_gen y k1)))
				(o1 #"∀ x ∀ y (related (compose (identity_on (rlx_up G (ex_R G))) (compose (ex_po G) (identity_on (acq_up G (ex_F G))))) x y → related (ex_po G) x y) → compose (identity_on (rlx_up G (ex_R G))) (compose (ex_po G) (identity_on (acq_up G (ex_F G)))) ⊆ ex_po G" compose_sub)
				(l2 #"related (compose (identity_on (acq_up G (ex_E G))) (ex_po G)) x y ↔ x ∈ acq_up G (ex_E G) ∧ related (ex_po G) x y" related_guard_left)
				(k2 #"related (compose (identity_on (acq_up G (ex_E G))) (ex_po G)) x y → related (ex_po G) x y" (by taut l2))
				(a2 #"∀ x ∀ y (related (compose (identity_on (acq_up G (ex_E G))) (ex_po G)) x y → related (ex_po G) x y)" (!! ax_gen x (!! ax_gen y k2)))
				(o2 #"∀ x ∀ y (related (compose (identity_on (acq_up G (ex_E G))) (ex_po G)) x y → related (ex_po G) x y) → compose (identity_on (acq_up G (ex_E G))) (ex_po G) ⊆ ex_po G" compose_sub)
				(r3 #"related (compose (ex_po G) (identity_on (rel_up G (ex_E G)))) x y ↔ related (ex_po G) x y ∧ y ∈ rel_up G (ex_E G)" related_guard_right)
				(k3 #"related (compose (ex_po G) (identity_on (rel_up G (ex_E G)))) x y → related (ex_po G) x y" (by taut r3))
				(a3 #"∀ x ∀ y (related (compose (ex_po G) (identity_on (rel_up G (ex_E G)))) x y → related (ex_po G) x y)" (!! ax_gen x (!! ax_gen y k3)))
				(o3 #"∀ x ∀ y (related (compose (ex_po G) (identity_on (rel_up G (ex_E G)))) x y → related (ex_po G) x y) → compose (ex_po G) (identity_on (rel_up G (ex_E G))) ⊆ ex_po G" compose_sub)
				(l4 #"related (compose (identity_on (rel_up G (ex_F G))) (compose (ex_po G) (identity_on (rlx_up G (ex_W G))))) x y ↔ x ∈ rel_up G (ex_F G) ∧ related (compose (ex_po G) (identity_on (rlx_up G (ex_W G)))) x y" related_guard_left)
				(r4 #"related (compose (ex_po G) (identity_on (rlx_up G (ex_W G)))) x y ↔ related (ex_po G) x y ∧ y ∈ rlx_up G (ex_W G)" related_guard_right)
				(k4 #"related (compose (identity_on (rel_up G (ex_F G))) (compose (ex_po G) (identity_on (rlx_up G (ex_W G))))) x y → related (ex_po G) x y" (by taut l4 r4))
				(a4 #"∀ x ∀ y (related (compose (identity_on (rel_up G (ex_F G))) (compose (ex_po G) (identity_on (rlx_up G (ex_W G))))) x y → related (ex_po G) x y)" (!! ax_gen x (!! ax_gen y k4)))
				(o4 #"∀ x ∀ y (related (compose (identity_on (rel_up G (ex_F G))) (compose (ex_po G) (identity_on (rlx_up G (ex_W G))))) x y → related (ex_po G) x y) → compose (identity_on (rel_up G (ex_F G))) (compose (ex_po G) (identity_on (rlx_up G (ex_W G)))) ⊆ ex_po G" compose_sub)
				(u1 #"compose (identity_on (rlx_up G (ex_R G))) (compose (ex_po G) (identity_on (acq_up G (ex_F G)))) ⊆ ex_po G ∧ compose (identity_on (acq_up G (ex_E G))) (ex_po G) ⊆ ex_po G → union_class (compose (identity_on (rlx_up G (ex_R G))) (compose (ex_po G) (identity_on (acq_up G (ex_F G))))) (compose (identity_on (acq_up G (ex_E G))) (ex_po G)) ⊆ ex_po G" union_sub)
				(u2 #"union_class (compose (identity_on (rlx_up G (ex_R G))) (compose (ex_po G) (identity_on (acq_up G (ex_F G))))) (compose (identity_on (acq_up G (ex_E G))) (ex_po G)) ⊆ ex_po G ∧ compose (ex_po G) (identity_on (rel_up G (ex_E G))) ⊆ ex_po G → union_class (union_class (compose (identity_on (rlx_up G (ex_R G))) (compose (ex_po G) (identity_on (acq_up G (ex_F G))))) (compose (identity_on (acq_up G (ex_E G))) (ex_po G))) (compose (ex_po G) (identity_on (rel_up G (ex_E G)))) ⊆ ex_po G" union_sub)
				(u3 #"union_class (union_class (compose (identity_on (rlx_up G (ex_R G))) (compose (ex_po G) (identity_on (acq_up G (ex_F G))))) (compose (identity_on (acq_up G (ex_E G))) (ex_po G))) (compose (ex_po G) (identity_on (rel_up G (ex_E G)))) ⊆ ex_po G ∧ compose (identity_on (rel_up G (ex_F G))) (compose (ex_po G) (identity_on (rlx_up G (ex_W G)))) ⊆ ex_po G → rpo_step G ⊆ ex_po G" union_sub)
				(by taut a1 o1 a2 o2 a3 o3 a4 o4 u1 u2 u3)))
		(theorem F pub object_rpo_sub_po ((G class)) #"ex_wf G → object_rpo G ⊆ ex_po G"
			(proof
				(p #"ex_wf G → relation_on (ex_E G) (ex_po G) ∧ transitive (ex_po G)" po_parts)
				(s #"rpo_step G ⊆ ex_po G" rpo_step_sub_po)
				(cl #"rpo_step G ⊆ ex_po G → transitive (ex_po G) → object_rpo G ⊆ ex_po G" closure_least)
				(by taut p s cl)))
		(theorem F pub object_rhb_sub_hb ((G class)) #"ex_wf G → object_rhb G ⊆ object_hb G"
			(proof
				(r #"ex_wf G → object_rpo G ⊆ ex_po G" object_rpo_sub_po)
				(l #"ex_po_loc G ⊆ ex_po G" inter_sub_left)
				(pl #"ex_po G ⊆ union_class (ex_po G) (object_sw G)" sub_union_left)
				(sr #"object_sw G ⊆ union_class (ex_po G) (object_sw G)" sub_union_right)
				(t1 #"ex_po_loc G ⊆ ex_po G ∧ ex_po G ⊆ union_class (ex_po G) (object_sw G) → ex_po_loc G ⊆ union_class (ex_po G) (object_sw G)" sub_trans)
				(t2 #"object_rpo G ⊆ ex_po G ∧ ex_po G ⊆ union_class (ex_po G) (object_sw G) → object_rpo G ⊆ union_class (ex_po G) (object_sw G)" sub_trans)
				(u1 #"ex_po_loc G ⊆ union_class (ex_po G) (object_sw G) ∧ object_rpo G ⊆ union_class (ex_po G) (object_sw G) → union_class (ex_po_loc G) (object_rpo G) ⊆ union_class (ex_po G) (object_sw G)" union_sub)
				(u2 #"union_class (ex_po_loc G) (object_rpo G) ⊆ union_class (ex_po G) (object_sw G) ∧ object_sw G ⊆ union_class (ex_po G) (object_sw G) → union_class (union_class (ex_po_loc G) (object_rpo G)) (object_sw G) ⊆ union_class (ex_po G) (object_sw G)" union_sub)
				(m #"union_class (union_class (ex_po_loc G) (object_rpo G)) (object_sw G) ⊆ union_class (ex_po G) (object_sw G) → object_rhb G ⊆ object_hb G" closure_mono)
				(by taut r l pl sr t1 t2 u1 u2 m)))
		(theorem F pub object_rhb_on ((G class)) #"ex_wf G → relation_on (ex_E G) (object_rhb G)"
			(proof
				(h #"ex_wf G → relation_on (ex_E G) (object_hb G)" object_hb_on)
				(s #"ex_wf G → object_rhb G ⊆ object_hb G" object_rhb_sub_hb)
				(o #"relation_on (ex_E G) (object_hb G) → object_rhb G ⊆ object_hb G → relation_on (ex_E G) (object_rhb G)" relation_on_sub)
				(by taut h s o)))
		(theorem F pub coherent_at ((G class) (a b set)) #"object_coherent G → related (object_rhb G) a b → ¬ a = b ∧ ¬ related (ex_eco G) b a"
			(proof
				(ir #"object_coherent G → ¬ related (compose (object_rhb G) (optional (ex_eco G))) a a" irreflexive_at)
				(c #"related (compose (object_rhb G) (optional (ex_eco G))) a a ↔ ∃ z (related (object_rhb G) a z ∧ related (optional (ex_eco G)) z a)" (!! related_compose z))
				(o #"related (optional (ex_eco G)) b a ↔ b = a ∨ related (ex_eco G) b a" related_optional)
				(h #"related (object_rhb G) a b ∧ related (optional (ex_eco G)) b a → related (object_rhb G) a b ∧ related (optional (ex_eco G)) b a" Lid)
				(e #"related (object_rhb G) a b ∧ related (optional (ex_eco G)) b a → ∃ z (related (object_rhb G) a z ∧ related (optional (ex_eco G)) z a)" (by exi h b))
				(s #"a = b → b = a" Teqcom)
				(by taut ir c o e s)))
		(theorem F pub atomic_at ((G class) (a b c set))
			#"object_atomic G → related (ex_rmw G) a b → ¬ (related (ex_fr G) a c ∧ related (ex_mo G) c b)"
			(proof
				(d #"object_atomic G ↔ inter_class (ex_rmw G) (compose (ex_fr G) (ex_mo G)) = empty_class" Lbiid)
				(q #"inter_class (ex_rmw G) (compose (ex_fr G) (ex_mo G)) = empty_class → (pair a b ∈ inter_class (ex_rmw G) (compose (ex_fr G) (ex_mo G)) ↔ pair a b ∈ empty_class)" (by congr))
				(n #"¬ pair a b ∈ empty_class" not_in_empty)
				(r #"related (inter_class (ex_rmw G) (compose (ex_fr G) (ex_mo G))) a b ↔ pair a b ∈ inter_class (ex_rmw G) (compose (ex_fr G) (ex_mo G))" Lbiid)
				(i #"related (inter_class (ex_rmw G) (compose (ex_fr G) (ex_mo G))) a b ↔ related (ex_rmw G) a b ∧ related (compose (ex_fr G) (ex_mo G)) a b" related_inter)
				(cp #"related (compose (ex_fr G) (ex_mo G)) a b ↔ ∃ z (related (ex_fr G) a z ∧ related (ex_mo G) z b)" (!! related_compose z))
				(h #"related (ex_fr G) a c ∧ related (ex_mo G) c b → related (ex_fr G) a c ∧ related (ex_mo G) c b" Lid)
				(e #"related (ex_fr G) a c ∧ related (ex_mo G) c b → ∃ z (related (ex_fr G) a z ∧ related (ex_mo G) z b)" (by exi h c))
				(by taut d q n r i cp e)))
		(theorem F pub consistent_wf ((G class)) #"object_consistent G → ex_wf G"
			(proof
				(d #"object_consistent G ↔ (ex_wf G ∧ wf_new G ∧ typed G ∧ fresh G) ∧ (object_coherent G ∧ object_atomic G)" Lbiid)
				(by taut d)))
		(theorem F pub consistent_object ((G class)) #"object_consistent G → wf_new G ∧ typed G ∧ fresh G"
			(proof
				(d #"object_consistent G ↔ (ex_wf G ∧ wf_new G ∧ typed G ∧ fresh G) ∧ (object_coherent G ∧ object_atomic G)" Lbiid)
				(by taut d)))
		(theorem F pub consistent_c20 ((G class)) #"object_consistent G → object_coherent G ∧ object_atomic G"
			(proof
				(d #"object_consistent G ↔ (ex_wf G ∧ wf_new G ∧ typed G ∧ fresh G) ∧ (object_coherent G ∧ object_atomic G)" Lbiid)
				(by taut d)))
		(theorem F pub object_no_init ((G class) (a set)) #"object_consistent G → ¬ a ∈ ex_init G"
			(proof
				(d #"object_consistent G ↔ (ex_wf G ∧ wf_new G ∧ typed G ∧ fresh G) ∧ (object_coherent G ∧ object_atomic G)" Lbiid)
				(i #"ex_wf G → ex_init G ⊆ ex_W G" ex_init_write)
				(s #"ex_init G ⊆ ex_W G → a ∈ ex_init G → a ∈ ex_W G" sub_mem)
				(m #"a ∈ ex_access G ↔ a ∈ ex_R G ∨ a ∈ ex_W G" in_ex_access)
				(l #"typed G → a ∈ ex_access G → ∃ o loc_of o (ex_loc G a)" typed_located)
				(n #"wf_new G → a ∈ ex_init G → ¬ loc_of o (ex_loc G a)" init_not_object)
				(k #"loc_of o (ex_loc G a) → ¬ (wf_new G ∧ a ∈ ex_init G)" (by taut n))
				(e #"∃ o loc_of o (ex_loc G a) → ¬ (wf_new G ∧ a ∈ ex_init G)" (!! eex o k))
				(by taut d i s m l e)))
		(theorem F pub object_consistent_empty () #"object_consistent empty_class"
			(proof
				(w #"ex_wf empty_class" ex_wf_empty)
				(nw #"wf_new empty_class" wf_new_empty)
				(ty #"typed empty_class" typed_empty)
				(fr #"fresh empty_class" fresh_empty)
				(on #"ex_wf empty_class → relation_on (ex_E empty_class) (object_rhb empty_class)" object_rhb_on)
				(at #"relation_on (ex_E empty_class) (object_rhb empty_class) → related (object_rhb empty_class) x z → x ∈ ex_E empty_class ∧ z ∈ ex_E empty_class" relation_on_at)
				(ne #"¬ x ∈ ex_E empty_class" event_none)
				(c #"related (compose (object_rhb empty_class) (optional (ex_eco empty_class))) x x ↔ ∃ z (related (object_rhb empty_class) x z ∧ related (optional (ex_eco empty_class)) z x)" (!! related_compose z))
				(f2 #"related (object_rhb empty_class) x z ∧ related (optional (ex_eco empty_class)) z x → ¬ related (compose (object_rhb empty_class) (optional (ex_eco empty_class))) x x" (by taut w on at ne))
				(f3 #"∃ z (related (object_rhb empty_class) x z ∧ related (optional (ex_eco empty_class)) z x) → ¬ related (compose (object_rhb empty_class) (optional (ex_eco empty_class))) x x" (!! eex z f2))
				(k #"¬ related (compose (object_rhb empty_class) (optional (ex_eco empty_class))) x x" (by taut c f3))
				(co #"object_coherent empty_class" (!! ax_gen x k))
				(fe #"ex_rmw empty_class = empty_class" field_empty)
				(s1 #"inter_class (ex_rmw empty_class) (compose (ex_fr empty_class) (ex_mo empty_class)) ⊆ ex_rmw empty_class" inter_sub_left)
				(s2 #"ex_rmw empty_class = empty_class → ex_rmw empty_class ⊆ empty_class" sub_of_eq)
				(s3 #"inter_class (ex_rmw empty_class) (compose (ex_fr empty_class) (ex_mo empty_class)) ⊆ ex_rmw empty_class ∧ ex_rmw empty_class ⊆ empty_class → inter_class (ex_rmw empty_class) (compose (ex_fr empty_class) (ex_mo empty_class)) ⊆ empty_class" sub_trans)
				(s4 #"inter_class (ex_rmw empty_class) (compose (ex_fr empty_class) (ex_mo empty_class)) ⊆ empty_class → inter_class (ex_rmw empty_class) (compose (ex_fr empty_class) (ex_mo empty_class)) = empty_class" sub_empty)
				(da #"object_atomic empty_class ↔ inter_class (ex_rmw empty_class) (compose (ex_fr empty_class) (ex_mo empty_class)) = empty_class" Lbiid)
				(d #"object_consistent empty_class ↔ (ex_wf empty_class ∧ wf_new empty_class ∧ typed empty_class ∧ fresh empty_class) ∧ (object_coherent empty_class ∧ object_atomic empty_class)" Lbiid)
				(by taut w nw ty fr co fe s1 s2 s3 s4 da d)))))
