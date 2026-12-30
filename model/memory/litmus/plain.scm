(define-library (model memory litmus plain)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model memory raw raw) F) model/memory/raw/raw:))
	(export F)
	(begin
		(define F (unit "model/memory/litmus/plain"))
		(import-unit F model/memory/raw/raw:F)
		(def F plain_graph ((G class) (dummy x set)) wff
			#"ex_wf G ∧ ((imm_data G = empty_class ∧ imm_addr G = empty_class) ∧ (imm_ctrl G = empty_class ∧ imm_casdep G = empty_class)) ∧ (imm_Wstrong G = empty_class ∧ ex_rmw G = empty_class) ∧ ∀ x (x ∈ ex_E G → (ex_ord G x = ord_rlx ∧ ex_excl G x = excl_no) ∧ ¬ x ∈ ex_F G)")
		# Nothing is in a class that is empty, and nothing is related by it
		(theorem F pl_not_in_empty ((A class)) #"¬ A ∈ empty_class"
			(proof
				(ne #"¬ q ∈ empty_class" in_empty)
				(cg #"q = A → (q ∈ empty_class ↔ A ∈ empty_class)" (by congr))
				(kk #"q = A → ¬ A ∈ empty_class" (by taut ne cg))
				(ks #"is_set A → ¬ A ∈ empty_class" (!! eex q kk))
				(ms #"A ∈ empty_class → is_set A" mem_is_set)
				(by taut ks ms)))
		(theorem F pl_not_in ((C A class)) #"C = empty_class → ¬ A ∈ C"
			(proof
				(se #"C = empty_class → C ⊆ empty_class" sub_of_eq)
				(sm #"C ⊆ empty_class → A ∈ C → A ∈ empty_class" sub_mem)
				(ne #"¬ A ∈ empty_class" pl_not_in_empty)
				(by taut se sm ne)))
		(theorem F pl_none ((R class) (a b set)) #"R = empty_class → ¬ related R a b"
			(proof
				(ni #"R = empty_class → ¬ pair a b ∈ R" pl_not_in)
				(rr #"related R a b ↔ pair a b ∈ R" Lbiid)
				(by taut ni rr)))
		(theorem F pl_sub ((R X class)) #"R = empty_class → R ⊆ X"
			(proof
				(se #"R = empty_class → R ⊆ empty_class" sub_of_eq)
				(es #"empty_class ⊆ X" empty_sub)
				(st #"R ⊆ empty_class ∧ empty_class ⊆ X → R ⊆ X" sub_trans)
				(by taut se es st)))
		# Nothing is related where, under `P`, the first of 2 relations relates nothing
		(theorem F pl_left ((P wff) (R S class) (a b set) (bound z set) (h #"P → ¬ related R a z")) #"P → ¬ related (compose R S) a b"
			(proof
				(cc #"related (compose R S) a b ↔ ∃ z (related R a z ∧ related S z b)" (!! related_compose z))
				(kk #"related R a z ∧ related S z b → ¬ P" (by taut h))
				(gg #"∃ z (related R a z ∧ related S z b) → ¬ P" (!! eex z kk))
				(by taut cc gg)))
		(theorem F pl_none_left ((R S class) (a b set)) #"R = empty_class → ¬ related (compose R S) a b"
			(proof
				(nn #"R = empty_class → ¬ related R a z" pl_none)
				(!! pl_left z nn)))
		# The parts of a plain graph
		(theorem F pl_fields ((G class))
			#"plain_graph G → ((imm_data G = empty_class ∧ imm_addr G = empty_class) ∧ (imm_ctrl G = empty_class ∧ imm_casdep G = empty_class)) ∧ (imm_Wstrong G = empty_class ∧ ex_rmw G = empty_class)"
			(proof
				(dd #"plain_graph G ↔ ex_wf G ∧ ((imm_data G = empty_class ∧ imm_addr G = empty_class) ∧ (imm_ctrl G = empty_class ∧ imm_casdep G = empty_class)) ∧ (imm_Wstrong G = empty_class ∧ ex_rmw G = empty_class) ∧ ∀ x (x ∈ ex_E G → (ex_ord G x = ord_rlx ∧ ex_excl G x = excl_no) ∧ ¬ x ∈ ex_F G)" Lbiid)
				(by taut dd)))
		(theorem F pl_event ((G class) (a set))
			#"plain_graph G → a ∈ ex_E G → (ex_ord G a = ord_rlx ∧ ex_excl G a = excl_no) ∧ ¬ a ∈ ex_F G"
			(proof
				(dd #"plain_graph G ↔ ex_wf G ∧ ((imm_data G = empty_class ∧ imm_addr G = empty_class) ∧ (imm_ctrl G = empty_class ∧ imm_casdep G = empty_class)) ∧ (imm_Wstrong G = empty_class ∧ ex_rmw G = empty_class) ∧ ∀ x (x ∈ ex_E G → (ex_ord G x = ord_rlx ∧ ex_excl G x = excl_no) ∧ ¬ x ∈ ex_F G)" Lbiid)
				(hh #"plain_graph G → ∀ x (x ∈ ex_E G → (ex_ord G x = ord_rlx ∧ ex_excl G x = excl_no) ∧ ¬ x ∈ ex_F G)" (by taut dd))
				(by inst hh a)))
		(theorem F pl_not_F ((G class) (a set)) #"plain_graph G → ¬ a ∈ ex_F G"
			(proof
				(ff #"a ∈ ex_F G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_fence" in_ex_F)
				(ev #"plain_graph G → a ∈ ex_E G → (ex_ord G a = ord_rlx ∧ ex_excl G a = excl_no) ∧ ¬ a ∈ ex_F G" pl_event)
				(by taut ff ev)))
		# An event of a plain graph is neither at least `acq` nor at least `rel`, not `na` and not exclusive
		(theorem F pl_rlx ((G class) (a set))
			#"plain_graph G → a ∈ ex_E G → (¬ at_least_acq (ex_ord G a) ∧ ¬ at_least_rel (ex_ord G a)) ∧ (¬ ex_ord G a = ord_na ∧ ¬ ex_excl G a = excl_yes)"
			(proof
				(ev #"plain_graph G → a ∈ ex_E G → (ex_ord G a = ord_rlx ∧ ex_excl G a = excl_no) ∧ ¬ a ∈ ex_F G" pl_event)
				(c1 #"ex_ord G a = ord_rlx → (at_least_acq (ex_ord G a) ↔ at_least_acq ord_rlx)" (by congr))
				(c2 #"ex_ord G a = ord_rlx → (at_least_rel (ex_ord G a) ↔ at_least_rel ord_rlx)" (by congr))
				(c3 #"ex_ord G a = ord_na → (ex_ord G a = ord_rlx ↔ ord_na = ord_rlx)" (by congr))
				(c4 #"ex_excl G a = excl_no → (ex_excl G a = excl_yes ↔ excl_no = excl_yes)" (by congr))
				(rp #"¬ at_least_acq ord_rlx ∧ ¬ at_least_rel ord_rlx" imm_rlx_plain)
				(od #"¬ ord_na = ord_rlx ∧ ¬ ord_na = ord_acq ∧ ¬ ord_na = ord_rel ∧ ¬ ord_na = ord_acqrel ∧ ¬ ord_na = ord_sc ∧ ¬ ord_rlx = ord_acq ∧ ¬ ord_rlx = ord_rel ∧ ¬ ord_rlx = ord_acqrel ∧ ¬ ord_rlx = ord_sc ∧ ¬ ord_acq = ord_rel ∧ ¬ ord_acq = ord_acqrel ∧ ¬ ord_acq = ord_sc ∧ ¬ ord_rel = ord_acqrel ∧ ¬ ord_rel = ord_sc ∧ ¬ ord_acqrel = ord_sc" orders_differ)
				(ed #"¬ excl_no = excl_yes" excl_differ)
				(by taut ev c1 c2 c3 c4 rp od ed)))
		(theorem F pl_modes_access ((G class) (a set)) #"plain_graph G → ¬ a ∈ imm_Wrel G ∧ ¬ a ∈ imm_Racq G"
			(proof
				(m1 #"a ∈ imm_Wrel G ↔ a ∈ ex_W G ∧ at_least_rel (ex_ord G a)" in_imm_Wrel)
				(m2 #"a ∈ imm_Racq G ↔ a ∈ ex_R G ∧ at_least_acq (ex_ord G a)" in_imm_Racq)
				(iw #"a ∈ ex_W G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_write" in_ex_W)
				(ir #"a ∈ ex_R G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_read" in_ex_R)
				(rx #"plain_graph G → a ∈ ex_E G → (¬ at_least_acq (ex_ord G a) ∧ ¬ at_least_rel (ex_ord G a)) ∧ (¬ ex_ord G a = ord_na ∧ ¬ ex_excl G a = excl_yes)" pl_rlx)
				(by taut m1 m2 iw ir rx)))
		# No write is at least `rel`, no read at least `acq`, and there are no fences
		(theorem F pl_modes ((G class) (a set))
			#"plain_graph G → (¬ a ∈ imm_Wrel G ∧ ¬ a ∈ imm_Racq G) ∧ (¬ a ∈ imm_Frel G ∧ ¬ a ∈ imm_Facq G) ∧ (¬ a ∈ imm_Fsc G ∧ ¬ a ∈ ex_F G)"
			(proof
				(ma #"plain_graph G → ¬ a ∈ imm_Wrel G ∧ ¬ a ∈ imm_Racq G" pl_modes_access)
				(m3 #"a ∈ imm_Frel G ↔ a ∈ ex_F G ∧ at_least_rel (ex_ord G a)" in_imm_Frel)
				(m4 #"a ∈ imm_Facq G ↔ a ∈ ex_F G ∧ at_least_acq (ex_ord G a)" in_imm_Facq)
				(m5 #"a ∈ imm_Fsc G ↔ a ∈ ex_F G ∧ ex_ord G a = ord_sc" in_imm_Fsc)
				(nf #"plain_graph G → ¬ a ∈ ex_F G" pl_not_F)
				(by taut ma m3 m4 m5 nf)))
		(theorem F pl_excl ((G class) (a set)) #"plain_graph G → ¬ a ∈ ex_Rex G ∧ ¬ a ∈ ex_Wex G"
			(proof
				(m1 #"a ∈ ex_Rex G ↔ a ∈ ex_R G ∧ ex_excl G a = excl_yes" in_ex_Rex)
				(m2 #"a ∈ ex_Wex G ↔ a ∈ ex_W G ∧ ex_excl G a = excl_yes" in_ex_Wex)
				(iw #"a ∈ ex_W G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_write" in_ex_W)
				(ir #"a ∈ ex_R G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_read" in_ex_R)
				(rx #"plain_graph G → a ∈ ex_E G → (¬ at_least_acq (ex_ord G a) ∧ ¬ at_least_rel (ex_ord G a)) ∧ (¬ ex_ord G a = ord_na ∧ ¬ ex_excl G a = excl_yes)" pl_rlx)
				(by taut m1 m2 iw ir rx)))
		(theorem F pub plain_wf ((G class)) #"plain_graph G → ex_wf G"
			(proof
				(dd #"plain_graph G ↔ ex_wf G ∧ ((imm_data G = empty_class ∧ imm_addr G = empty_class) ∧ (imm_ctrl G = empty_class ∧ imm_casdep G = empty_class)) ∧ (imm_Wstrong G = empty_class ∧ ex_rmw G = empty_class) ∧ ∀ x (x ∈ ex_E G → (ex_ord G x = ord_rlx ∧ ex_excl G x = excl_no) ∧ ¬ x ∈ ex_F G)" Lbiid)
				(by taut dd)))
		(theorem F pl_wf_deps ((G class)) #"plain_graph G → imm_wf_deps G"
			(proof
				(ff #"plain_graph G → ((imm_data G = empty_class ∧ imm_addr G = empty_class) ∧ (imm_ctrl G = empty_class ∧ imm_casdep G = empty_class)) ∧ (imm_Wstrong G = empty_class ∧ ex_rmw G = empty_class)" pl_fields)
				(s1 #"imm_data G = empty_class → imm_data G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_W G)))" pl_sub)
				(s2 #"imm_addr G = empty_class → imm_addr G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_access G)))" pl_sub)
				(s3 #"imm_ctrl G = empty_class → imm_ctrl G ⊆ compose (identity_on (ex_R G)) (ex_po G)" pl_sub)
				(s5 #"imm_casdep G = empty_class → imm_casdep G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_Rex G)))" pl_sub)
				(nn #"imm_ctrl G = empty_class → ¬ related (compose (imm_ctrl G) (ex_po G)) x y" pl_none_left)
				(kk #"plain_graph G → related (compose (imm_ctrl G) (ex_po G)) x y → related (imm_ctrl G) x y" (by taut ff nn))
				(al #"plain_graph G → ∀ x ∀ y (related (compose (imm_ctrl G) (ex_po G)) x y → related (imm_ctrl G) x y)" (!! iald x (!! iald y kk)))
				(cs #"∀ x ∀ y (related (compose (imm_ctrl G) (ex_po G)) x y → related (imm_ctrl G) x y) → compose (imm_ctrl G) (ex_po G) ⊆ imm_ctrl G" (!! compose_sub x y))
				(ud #"imm_wf_deps G ↔ imm_data G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_W G))) ∧ imm_addr G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_access G))) ∧ (imm_ctrl G ⊆ compose (identity_on (ex_R G)) (ex_po G) ∧ compose (imm_ctrl G) (ex_po G) ⊆ imm_ctrl G) ∧ imm_casdep G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_Rex G)))" Lbiid)
				(by taut ff s1 s2 s3 s5 al cs ud)))
		(theorem F pub plain_imm_wf ((G class)) #"plain_graph G → imm_wf G"
			(proof
				(wf #"plain_graph G → ex_wf G" plain_wf)
				(ff #"plain_graph G → ((imm_data G = empty_class ∧ imm_addr G = empty_class) ∧ (imm_ctrl G = empty_class ∧ imm_casdep G = empty_class)) ∧ (imm_Wstrong G = empty_class ∧ ex_rmw G = empty_class)" pl_fields)
				(wd #"plain_graph G → imm_wf_deps G" pl_wf_deps)
				(ni #"imm_Wstrong G = empty_class → ¬ x ∈ imm_Wstrong G" pl_not_in)
				(ks #"plain_graph G → x ∈ imm_Wstrong G → ∃ y related (ex_rmw G) y x" (by taut ff ni))
				(ws #"plain_graph G → ∀ x (x ∈ imm_Wstrong G → ∃ y related (ex_rmw G) y x)" (!! iald x ks))
				(us #"imm_wf_strong G ↔ ∀ x (x ∈ imm_Wstrong G → ∃ y related (ex_rmw G) y x)" Lbiid)
				(ii #"x ∈ ex_init G ↔ x ∈ ex_E G ∧ ex_tid G x = tid_init" in_ex_init)
				(ev #"plain_graph G → x ∈ ex_E G → (ex_ord G x = ord_rlx ∧ ex_excl G x = excl_no) ∧ ¬ x ∈ ex_F G" pl_event)
				(k1 #"plain_graph G → x ∈ ex_init G → ex_ord G x = ord_na ∨ ex_ord G x = ord_rlx" (by taut ii ev))
				(a1 #"plain_graph G → ∀ x (x ∈ ex_init G → ex_ord G x = ord_na ∨ ex_ord G x = ord_rlx)" (!! iald x k1))
				(nf #"plain_graph G → ¬ x ∈ ex_F G" pl_not_F)
				(k2 #"plain_graph G → x ∈ ex_F G → at_least_acq (ex_ord G x) ∨ at_least_rel (ex_ord G x)" (by taut nf))
				(a2 #"plain_graph G → ∀ x (x ∈ ex_F G → at_least_acq (ex_ord G x) ∨ at_least_rel (ex_ord G x))" (!! iald x k2))
				(um #"imm_wf_modes G ↔ ∀ x (x ∈ ex_init G → ex_ord G x = ord_na ∨ ex_ord G x = ord_rlx) ∧ ∀ x (x ∈ ex_F G → at_least_acq (ex_ord G x) ∨ at_least_rel (ex_ord G x))" Lbiid)
				(uw #"imm_wf G ↔ ex_wf G ∧ imm_wf_deps G ∧ imm_wf_strong G ∧ imm_wf_modes G" Lbiid)
				(by taut wf wd ws us a1 a2 um uw)))
		(theorem F pl_no_release ((G class) (a b set)) #"plain_graph G → ¬ related (imm_release G) a b"
			(proof
				(uu #"related (union_class (identity_on (imm_Wrel G)) (compose (identity_on (imm_Frel G)) (ex_po G))) a z ↔ related (identity_on (imm_Wrel G)) a z ∨ related (compose (identity_on (imm_Frel G)) (ex_po G)) a z" related_union)
				(ii #"related (identity_on (imm_Wrel G)) a z ↔ a ∈ imm_Wrel G ∧ a = z" related_identity_on)
				(pp #"related (compose (identity_on (imm_Frel G)) (ex_po G)) a z ↔ a ∈ imm_Frel G ∧ related (ex_po G) a z" related_identity_compose)
				(mm #"plain_graph G → (¬ a ∈ imm_Wrel G ∧ ¬ a ∈ imm_Racq G) ∧ (¬ a ∈ imm_Frel G ∧ ¬ a ∈ imm_Facq G) ∧ (¬ a ∈ imm_Fsc G ∧ ¬ a ∈ ex_F G)" pl_modes)
				(hh #"plain_graph G → ¬ related (union_class (identity_on (imm_Wrel G)) (compose (identity_on (imm_Frel G)) (ex_po G))) a z" (by taut uu ii pp mm))
				(!! pl_left z hh)))
		(theorem F pub plain_no_sw ((G class) (a b set)) #"plain_graph G → ¬ related (imm_sw G) a b"
			(proof
				(rl #"plain_graph G → ¬ related (imm_release G) a z" pl_no_release)
				(!! pl_left z rl)))
		(theorem F pub plain_hb ((G class) (a b set)) #"plain_graph G → (related (imm_hb G) a b ↔ related (ex_po G) a b)"
			(proof
				(hp #"related (ex_po G) a b → related (imm_hb G) a b" imm_hb_po)
				(uu #"related (union_class (ex_po G) (imm_sw G)) x y ↔ related (ex_po G) x y ∨ related (imm_sw G) x y" related_union)
				(ns #"plain_graph G → ¬ related (imm_sw G) x y" plain_no_sw)
				(kk #"plain_graph G → related (union_class (ex_po G) (imm_sw G)) x y → related (ex_po G) x y" (by taut uu ns))
				(al #"plain_graph G → ∀ x ∀ y (related (union_class (ex_po G) (imm_sw G)) x y → related (ex_po G) x y)" (!! iald x (!! iald y kk)))
				(wf #"plain_graph G → ex_wf G" plain_wf)
				(po #"ex_wf G → strict_order (ex_E G) (ex_po G)" ex_po_order)
				(so #"strict_order (ex_E G) (ex_po G) ↔ relation_on (ex_E G) (ex_po G) ∧ irreflexive (ex_po G) ∧ transitive (ex_po G)" Lbiid)
				(cl #"∀ x ∀ y (related (union_class (ex_po G) (imm_sw G)) x y → related (ex_po G) x y) → transitive (ex_po G) → related (closure (union_class (ex_po G) (imm_sw G))) a b → related (ex_po G) a b" (!! closure_least_at x y))
				(uh #"related (imm_hb G) a b ↔ related (closure (union_class (ex_po G) (imm_sw G))) a b" Lbiid)
				(by taut hp al wf po so cl uh)))
		(theorem F pl_no_deps ((G class) (a b set)) #"plain_graph G → ¬ related (imm_deps G) a b"
			(proof
				(u1 #"related (imm_deps G) a b ↔ related (union_class (union_class (union_class (imm_data G) (imm_ctrl G)) (compose (imm_addr G) (optional (ex_po G)))) (imm_casdep G)) a b ∨ related (compose (identity_on (ex_Rex G)) (ex_po G)) a b" related_union)
				(u2 #"related (union_class (union_class (union_class (imm_data G) (imm_ctrl G)) (compose (imm_addr G) (optional (ex_po G)))) (imm_casdep G)) a b ↔ related (union_class (union_class (imm_data G) (imm_ctrl G)) (compose (imm_addr G) (optional (ex_po G)))) a b ∨ related (imm_casdep G) a b" related_union)
				(u3 #"related (union_class (union_class (imm_data G) (imm_ctrl G)) (compose (imm_addr G) (optional (ex_po G)))) a b ↔ related (union_class (imm_data G) (imm_ctrl G)) a b ∨ related (compose (imm_addr G) (optional (ex_po G))) a b" related_union)
				(u4 #"related (union_class (imm_data G) (imm_ctrl G)) a b ↔ related (imm_data G) a b ∨ related (imm_ctrl G) a b" related_union)
				(ff #"plain_graph G → ((imm_data G = empty_class ∧ imm_addr G = empty_class) ∧ (imm_ctrl G = empty_class ∧ imm_casdep G = empty_class)) ∧ (imm_Wstrong G = empty_class ∧ ex_rmw G = empty_class)" pl_fields)
				(n1 #"imm_data G = empty_class → ¬ related (imm_data G) a b" pl_none)
				(n2 #"imm_ctrl G = empty_class → ¬ related (imm_ctrl G) a b" pl_none)
				(n3 #"imm_addr G = empty_class → ¬ related (compose (imm_addr G) (optional (ex_po G))) a b" pl_none_left)
				(n4 #"imm_casdep G = empty_class → ¬ related (imm_casdep G) a b" pl_none)
				(p5 #"related (compose (identity_on (ex_Rex G)) (ex_po G)) a b ↔ a ∈ ex_Rex G ∧ related (ex_po G) a b" related_identity_compose)
				(ex #"plain_graph G → ¬ a ∈ ex_Rex G ∧ ¬ a ∈ ex_Wex G" pl_excl)
				(by taut u1 u2 u3 u4 ff n1 n2 n3 n4 p5 ex)))
		# No step of `deps ∪ rfi` is from a read, so no path of them is
		(theorem F pl_no_step ((G class) (a b set))
			#"plain_graph G → a ∈ ex_R G → ¬ related (union_class (imm_deps G) (imm_rfi G)) a b"
			(proof
				(uu #"related (union_class (imm_deps G) (imm_rfi G)) a b ↔ related (imm_deps G) a b ∨ related (imm_rfi G) a b" related_union)
				(ri #"related (imm_rfi G) a b ↔ related (ex_rf G) a b ∧ related (ex_po G) a b" related_imm_internal)
				(wf #"plain_graph G → ex_wf G" plain_wf)
				(ra #"ex_wf G → related (ex_rf G) a b → (a ∈ ex_W G ∧ b ∈ ex_R G) ∧ (ex_loc G a = ex_loc G b ∧ ex_val G a = ex_val G b)" ex_rf_at)
				(rw #"a ∈ ex_R G → ¬ a ∈ ex_W G" ex_R_not_W)
				(nd #"plain_graph G → ¬ related (imm_deps G) a b" pl_no_deps)
				(by taut uu ri wf ra rw nd)))
		(theorem F pl_no_path ((G class) (a b set))
			#"plain_graph G → a ∈ ex_R G → ¬ related (closure (union_class (imm_deps G) (imm_rfi G))) a b"
			(proof
				(cl #"related (closure (union_class (imm_deps G) (imm_rfi G))) a b ↔ related (union_class (imm_deps G) (imm_rfi G)) a b ∨ ∃ z (related (union_class (imm_deps G) (imm_rfi G)) a z ∧ related (closure (union_class (imm_deps G) (imm_rfi G))) z b)" (!! closure_left z))
				(s1 #"plain_graph G → a ∈ ex_R G → ¬ related (union_class (imm_deps G) (imm_rfi G)) a b" pl_no_step)
				(s2 #"plain_graph G → a ∈ ex_R G → ¬ related (union_class (imm_deps G) (imm_rfi G)) a z" pl_no_step)
				(kk #"related (union_class (imm_deps G) (imm_rfi G)) a z ∧ related (closure (union_class (imm_deps G) (imm_rfi G))) z b → ¬ (plain_graph G ∧ a ∈ ex_R G)" (by taut s2))
				(gg #"∃ z (related (union_class (imm_deps G) (imm_rfi G)) a z ∧ related (closure (union_class (imm_deps G) (imm_rfi G))) z b) → ¬ (plain_graph G ∧ a ∈ ex_R G)" (!! eex z kk))
				(by taut cl s1 gg)))
		(theorem F pub plain_ar ((G class) (a b set))
			#"plain_graph G → (related (imm_ar G) a b ↔ related (imm_rfe G) a b ∨ related (imm_detour G) a b)"
			(proof
				(u5 #"related (imm_ar G) a b ↔ related (union_class (union_class (union_class (union_class (imm_rfe G) (imm_bob G)) (imm_ppo G)) (imm_detour G)) (imm_psc G)) a b ∨ related (compose (identity_on (imm_Wstrong G)) (compose (ex_po G) (identity_on (ex_W G)))) a b" related_union)
				(u4 #"related (union_class (union_class (union_class (union_class (imm_rfe G) (imm_bob G)) (imm_ppo G)) (imm_detour G)) (imm_psc G)) a b ↔ related (union_class (union_class (union_class (imm_rfe G) (imm_bob G)) (imm_ppo G)) (imm_detour G)) a b ∨ related (imm_psc G) a b" related_union)
				(u3 #"related (union_class (union_class (union_class (imm_rfe G) (imm_bob G)) (imm_ppo G)) (imm_detour G)) a b ↔ related (union_class (union_class (imm_rfe G) (imm_bob G)) (imm_ppo G)) a b ∨ related (imm_detour G) a b" related_union)
				(u2 #"related (union_class (union_class (imm_rfe G) (imm_bob G)) (imm_ppo G)) a b ↔ related (union_class (imm_rfe G) (imm_bob G)) a b ∨ related (imm_ppo G) a b" related_union)
				(u1 #"related (union_class (imm_rfe G) (imm_bob G)) a b ↔ related (imm_rfe G) a b ∨ related (imm_bob G) a b" related_union)
				(bb #"related (imm_bob G) a b ↔ (related (ex_po G) a b ∧ b ∈ imm_Wrel G) ∨ (a ∈ imm_Racq G ∧ related (ex_po G) a b) ∨ (related (ex_po G) a b ∧ b ∈ ex_F G) ∨ (a ∈ ex_F G ∧ related (ex_po G) a b) ∨ (a ∈ imm_Wrel G ∧ (related (ex_po_loc G) a b ∧ b ∈ ex_W G))" related_imm_bob)
				(ma #"plain_graph G → (¬ a ∈ imm_Wrel G ∧ ¬ a ∈ imm_Racq G) ∧ (¬ a ∈ imm_Frel G ∧ ¬ a ∈ imm_Facq G) ∧ (¬ a ∈ imm_Fsc G ∧ ¬ a ∈ ex_F G)" pl_modes)
				(mb #"plain_graph G → (¬ b ∈ imm_Wrel G ∧ ¬ b ∈ imm_Racq G) ∧ (¬ b ∈ imm_Frel G ∧ ¬ b ∈ imm_Facq G) ∧ (¬ b ∈ imm_Fsc G ∧ ¬ b ∈ ex_F G)" pl_modes)
				(q2 #"plain_graph G → ¬ related (imm_bob G) a b" (by taut bb ma mb))
				(pp #"related (imm_ppo G) a b ↔ a ∈ ex_R G ∧ (related (closure (union_class (imm_deps G) (imm_rfi G))) a b ∧ b ∈ ex_W G)" related_imm_ppo)
				(np #"plain_graph G → a ∈ ex_R G → ¬ related (closure (union_class (imm_deps G) (imm_rfi G))) a b" pl_no_path)
				(q3 #"plain_graph G → ¬ related (imm_ppo G) a b" (by taut pp np))
				(p5 #"related (imm_psc G) a b ↔ a ∈ imm_Fsc G ∧ related (compose (imm_hb G) (compose (imm_eco G) (compose (imm_hb G) (identity_on (imm_Fsc G))))) a b" related_identity_compose)
				(q5 #"plain_graph G → ¬ related (imm_psc G) a b" (by taut p5 ma))
				(p6 #"related (compose (identity_on (imm_Wstrong G)) (compose (ex_po G) (identity_on (ex_W G)))) a b ↔ a ∈ imm_Wstrong G ∧ related (compose (ex_po G) (identity_on (ex_W G))) a b" related_identity_compose)
				(ff #"plain_graph G → ((imm_data G = empty_class ∧ imm_addr G = empty_class) ∧ (imm_ctrl G = empty_class ∧ imm_casdep G = empty_class)) ∧ (imm_Wstrong G = empty_class ∧ ex_rmw G = empty_class)" pl_fields)
				(ni #"imm_Wstrong G = empty_class → ¬ a ∈ imm_Wstrong G" pl_not_in)
				(q6 #"plain_graph G → ¬ related (compose (identity_on (imm_Wstrong G)) (compose (ex_po G) (identity_on (ex_W G)))) a b" (by taut p6 ff ni))
				(by taut u5 u4 u3 u2 u1 q2 q3 q5 q6)))
		(theorem F pub plain_ar_at ((G class) (a b set)) #"plain_graph G → related (imm_ar G) a b → a ∈ ex_W G ∧ b ∈ ex_R G"
			(proof
				(ar #"plain_graph G → (related (imm_ar G) a b ↔ related (imm_rfe G) a b ∨ related (imm_detour G) a b)" plain_ar)
				(wf #"plain_graph G → ex_wf G" plain_wf)
				(e1 #"related (imm_rfe G) a b ↔ related (ex_rf G) a b ∧ ¬ related (ex_po G) a b" related_imm_external)
				(r1 #"ex_wf G → related (ex_rf G) a b → (a ∈ ex_W G ∧ b ∈ ex_R G) ∧ (ex_loc G a = ex_loc G b ∧ ex_val G a = ex_val G b)" ex_rf_at)
				(dt #"related (imm_detour G) a b ↔ related (compose (imm_moe G) (imm_rfe G)) a b ∧ related (ex_po G) a b" related_inter)
				(cc #"related (compose (imm_moe G) (imm_rfe G)) a b ↔ ∃ z (related (imm_moe G) a z ∧ related (imm_rfe G) z b)" (!! related_compose z))
				(e2 #"related (imm_moe G) a z ↔ related (ex_mo G) a z ∧ ¬ related (ex_po G) a z" related_imm_external)
				(e3 #"related (imm_rfe G) z b ↔ related (ex_rf G) z b ∧ ¬ related (ex_po G) z b" related_imm_external)
				(r2 #"ex_wf G → related (ex_rf G) z b → (z ∈ ex_W G ∧ b ∈ ex_R G) ∧ (ex_loc G z = ex_loc G b ∧ ex_val G z = ex_val G b)" ex_rf_at)
				(mo #"ex_wf G → strict_order (ex_W G) (ex_mo G)" ex_mo_order)
				(so #"strict_order (ex_W G) (ex_mo G) → related (ex_mo G) a z → a ∈ ex_W G ∧ z ∈ ex_W G" strict_order_on)
				(kk #"related (imm_moe G) a z ∧ related (imm_rfe G) z b → ex_wf G → a ∈ ex_W G ∧ b ∈ ex_R G" (by taut e2 e3 r2 mo so))
				(gg #"∃ z (related (imm_moe G) a z ∧ related (imm_rfe G) z b) → ex_wf G → a ∈ ex_W G ∧ b ∈ ex_R G" (!! eex z kk))
				(by taut ar wf e1 r1 dt cc gg)))
		(theorem F pub plain_ar_acyclic ((G class)) #"plain_graph G → acyclic (imm_ar G)"
			(proof
				(t1 #"plain_graph G → related (imm_ar G) x x → x ∈ ex_W G ∧ x ∈ ex_R G" plain_ar_at)
				(rw #"x ∈ ex_R G → ¬ x ∈ ex_W G" ex_R_not_W)
				(k1 #"plain_graph G → ¬ related (imm_ar G) x x" (by taut t1 rw))
				(a1 #"plain_graph G → ∀ x ¬ related (imm_ar G) x x" (!! iald x k1))
				(ui #"irreflexive (imm_ar G) ↔ ∀ x ¬ related (imm_ar G) x x" Lbiid)
				(t2 #"plain_graph G → related (imm_ar G) x y → x ∈ ex_W G ∧ y ∈ ex_R G" plain_ar_at)
				(t3 #"plain_graph G → related (imm_ar G) y z → y ∈ ex_W G ∧ z ∈ ex_R G" plain_ar_at)
				(r2 #"y ∈ ex_R G → ¬ y ∈ ex_W G" ex_R_not_W)
				(k2 #"plain_graph G → related (imm_ar G) x y ∧ related (imm_ar G) y z → related (imm_ar G) x z" (by taut t2 t3 r2))
				(a2 #"plain_graph G → ∀ x ∀ y ∀ z (related (imm_ar G) x y ∧ related (imm_ar G) y z → related (imm_ar G) x z)" (!! iald x (!! iald y (!! iald z k2))))
				(ut #"transitive (imm_ar G) ↔ ∀ x ∀ y ∀ z (related (imm_ar G) x y ∧ related (imm_ar G) y z → related (imm_ar G) x z)" Lbiid)
				(ao #"irreflexive (imm_ar G) ∧ transitive (imm_ar G) → acyclic (imm_ar G)" acyclic_of_order)
				(by taut a1 ui a2 ut ao)))
		(theorem F pub related_imm_eco ((G class) (a b set) (bound z set))
			#"related (imm_eco G) a b ↔ related (ex_rf G) a b ∨ ∃ z (related (ex_mo G) a z ∧ (z = b ∨ related (ex_rf G) z b)) ∨ ∃ z (related (ex_fr G) a z ∧ (z = b ∨ related (ex_rf G) z b))"
			(proof
				(t1 #"related (imm_eco G) a b ↔ related (union_class (ex_rf G) (compose (ex_mo G) (optional (ex_rf G)))) a b ∨ related (compose (ex_fr G) (optional (ex_rf G))) a b" related_union)
				(t2 #"related (union_class (ex_rf G) (compose (ex_mo G) (optional (ex_rf G)))) a b ↔ related (ex_rf G) a b ∨ related (compose (ex_mo G) (optional (ex_rf G))) a b" related_union)
				(cm #"related (compose (ex_mo G) (optional (ex_rf G))) a b ↔ ∃ z (related (ex_mo G) a z ∧ related (optional (ex_rf G)) z b)" (!! related_compose z))
				(cf #"related (compose (ex_fr G) (optional (ex_rf G))) a b ↔ ∃ z (related (ex_fr G) a z ∧ related (optional (ex_rf G)) z b)" (!! related_compose z))
				(oo #"related (optional (ex_rf G)) z b ↔ z = b ∨ related (ex_rf G) z b" related_optional)
				(bm #"related (ex_mo G) a z ∧ related (optional (ex_rf G)) z b ↔ related (ex_mo G) a z ∧ (z = b ∨ related (ex_rf G) z b)" (by taut oo))
				(xm #"∃ z (related (ex_mo G) a z ∧ related (optional (ex_rf G)) z b) ↔ ∃ z (related (ex_mo G) a z ∧ (z = b ∨ related (ex_rf G) z b))" (!! exeqi z bm))
				(bf #"related (ex_fr G) a z ∧ related (optional (ex_rf G)) z b ↔ related (ex_fr G) a z ∧ (z = b ∨ related (ex_rf G) z b)" (by taut oo))
				(xf #"∃ z (related (ex_fr G) a z ∧ related (optional (ex_rf G)) z b) ↔ ∃ z (related (ex_fr G) a z ∧ (z = b ∨ related (ex_rf G) z b))" (!! exeqi z bf))
				(by taut t1 t2 cm cf xm xf)))
		# Coherence: `hb` is `po`, which is irreflexive, and no `eco` is back along it
		(theorem F pl_coherent ((G class) (bound x y set))
			#"plain_graph G → ∀ x ∀ y (related (ex_po G) x y → ¬ related (imm_eco G) y x) → imm_coherent G"
			(proof
				(cc #"related (compose (imm_hb G) (optional (imm_eco G))) u u ↔ ∃ w (related (imm_hb G) u w ∧ related (optional (imm_eco G)) w u)" (!! related_compose w))
				(hb #"plain_graph G → (related (imm_hb G) u w ↔ related (ex_po G) u w)" plain_hb)
				(oo #"related (optional (imm_eco G)) w u ↔ w = u ∨ related (imm_eco G) w u" related_optional)
				(hh #"∀ x ∀ y (related (ex_po G) x y → ¬ related (imm_eco G) y x) → ∀ x ∀ y (related (ex_po G) x y → ¬ related (imm_eco G) y x)" Lid)
				(is #"∀ x ∀ y (related (ex_po G) x y → ¬ related (imm_eco G) y x) → (related (ex_po G) u w → ¬ related (imm_eco G) w u)" (by inst hh u w))
				(es #"w = u → (related (ex_po G) u w ↔ related (ex_po G) u u)" (by congr))
				(wf #"plain_graph G → ex_wf G" plain_wf)
				(po #"ex_wf G → strict_order (ex_E G) (ex_po G)" ex_po_order)
				(ir #"strict_order (ex_E G) (ex_po G) → ¬ related (ex_po G) u u" strict_order_irrefl)
				(kk #"related (imm_hb G) u w ∧ related (optional (imm_eco G)) w u → ¬ (plain_graph G ∧ ∀ x ∀ y (related (ex_po G) x y → ¬ related (imm_eco G) y x))" (by taut hb oo is es wf po ir))
				(gg #"∃ w (related (imm_hb G) u w ∧ related (optional (imm_eco G)) w u) → ¬ (plain_graph G ∧ ∀ x ∀ y (related (ex_po G) x y → ¬ related (imm_eco G) y x))" (!! eex w kk))
				(nn #"plain_graph G ∧ ∀ x ∀ y (related (ex_po G) x y → ¬ related (imm_eco G) y x) → ¬ related (compose (imm_hb G) (optional (imm_eco G))) u u" (by taut cc gg))
				(al #"plain_graph G ∧ ∀ x ∀ y (related (ex_po G) x y → ¬ related (imm_eco G) y x) → ∀ u ¬ related (compose (imm_hb G) (optional (imm_eco G))) u u" (!! iald u nn))
				(ui #"irreflexive (compose (imm_hb G) (optional (imm_eco G))) ↔ ∀ u ¬ related (compose (imm_hb G) (optional (imm_eco G))) u u" Lbiid)
				(uc #"imm_coherent G ↔ irreflexive (compose (imm_hb G) (optional (imm_eco G)))" Lbiid)
				(by taut al ui uc)))
		(theorem F pl_atomic ((G class)) #"plain_graph G → imm_atomic G"
			(proof
				(ff #"plain_graph G → ((imm_data G = empty_class ∧ imm_addr G = empty_class) ∧ (imm_ctrl G = empty_class ∧ imm_casdep G = empty_class)) ∧ (imm_Wstrong G = empty_class ∧ ex_rmw G = empty_class)" pl_fields)
				(ua #"imm_atomic G ↔ inter_class (ex_rmw G) (compose (imm_fre G) (imm_moe G)) = empty_class" Lbiid)
				(sl #"inter_class (ex_rmw G) (compose (imm_fre G) (imm_moe G)) ⊆ ex_rmw G" inter_sub_left)
				(se #"ex_rmw G = empty_class → ex_rmw G ⊆ empty_class" sub_of_eq)
				(st #"inter_class (ex_rmw G) (compose (imm_fre G) (imm_moe G)) ⊆ ex_rmw G ∧ ex_rmw G ⊆ empty_class → inter_class (ex_rmw G) (compose (imm_fre G) (imm_moe G)) ⊆ empty_class" sub_trans)
				(ze #"inter_class (ex_rmw G) (compose (imm_fre G) (imm_moe G)) ⊆ empty_class → inter_class (ex_rmw G) (compose (imm_fre G) (imm_moe G)) = empty_class" sub_empty)
				(by taut ff ua sl se st ze)))
		# Publication: there are no barriers
		(theorem F pl_publication ((G class)) #"plain_graph G → raw_publication G"
			(proof
				(p1 #"related (compose (identity_on (ex_W G)) (compose (ex_po G) (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G))))) u u ↔ u ∈ ex_W G ∧ related (compose (ex_po G) (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G)))) u u" related_identity_compose)
				(c2 #"related (compose (ex_po G) (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G)))) u u ↔ ∃ w (related (ex_po G) u w ∧ related (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G))) w u)" (!! related_compose w))
				(p3 #"related (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G))) w u ↔ w ∈ raw_barrier G ∧ related (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G)) w u" related_identity_compose)
				(bb #"w ∈ raw_barrier G ↔ w ∈ imm_Wrel G ∨ w ∈ imm_Frel G" in_raw_barrier)
				(mm #"plain_graph G → (¬ w ∈ imm_Wrel G ∧ ¬ w ∈ imm_Racq G) ∧ (¬ w ∈ imm_Frel G ∧ ¬ w ∈ imm_Facq G) ∧ (¬ w ∈ imm_Fsc G ∧ ¬ w ∈ ex_F G)" pl_modes)
				(kk #"related (ex_po G) u w ∧ related (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G))) w u → ¬ plain_graph G" (by taut p3 bb mm))
				(gg #"∃ w (related (ex_po G) u w ∧ related (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G))) w u) → ¬ plain_graph G" (!! eex w kk))
				(nn #"plain_graph G → ¬ related (compose (identity_on (ex_W G)) (compose (ex_po G) (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G))))) u u" (by taut p1 c2 gg))
				(al #"plain_graph G → ∀ u ¬ related (compose (identity_on (ex_W G)) (compose (ex_po G) (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G))))) u u" (!! iald u nn))
				(ui #"irreflexive (compose (identity_on (ex_W G)) (compose (ex_po G) (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G))))) ↔ ∀ u ¬ related (compose (identity_on (ex_W G)) (compose (ex_po G) (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G))))) u u" Lbiid)
				(up #"raw_publication G ↔ irreflexive (compose (identity_on (ex_W G)) (compose (ex_po G) (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G)))))" Lbiid)
				(by taut al ui up)))
		(theorem F pub plain_consistent ((G class) (bound x y set))
			#"plain_graph G → ex_complete G → ∀ x ∀ y (related (ex_po G) x y → ¬ related (imm_eco G) y x) → raw_consistent G"
			(proof
				(iw #"plain_graph G → imm_wf G" plain_imm_wf)
				(co #"plain_graph G → ∀ x ∀ y (related (ex_po G) x y → ¬ related (imm_eco G) y x) → imm_coherent G" pl_coherent)
				(am #"plain_graph G → imm_atomic G" pl_atomic)
				(ac #"plain_graph G → acyclic (imm_ar G)" plain_ar_acyclic)
				(pu #"plain_graph G → raw_publication G" pl_publication)
				(uc #"imm_consistent G ↔ (imm_wf G ∧ ex_complete G) ∧ (imm_coherent G ∧ imm_atomic G ∧ acyclic (imm_ar G))" Lbiid)
				(ur #"raw_consistent G ↔ imm_consistent G ∧ raw_publication G" Lbiid)
				(by taut iw co am ac pu uc ur)))
		(theorem F pub plain_no_ub ((G class)) #"plain_graph G → ¬ raw_ub G"
			(proof
				(ub #"raw_ub G ↔ raw_consistent G ∧ racy G (imm_hb G)" Lbiid)
				(rc #"ex_race G (imm_hb G) u v ↔ (u ∈ ex_access G ∧ v ∈ ex_access G) ∧ ¬ u = v ∧ ex_loc G u = ex_loc G v ∧ (u ∈ ex_W G ∨ v ∈ ex_W G) ∧ (ex_ord G u = ord_na ∨ ex_ord G v = ord_na) ∧ ¬ related (imm_hb G) u v ∧ ¬ related (imm_hb G) v u" Lbiid)
				(sb #"ex_access G ⊆ ex_E G" ex_access_sub)
				(m1 #"ex_access G ⊆ ex_E G → u ∈ ex_access G → u ∈ ex_E G" sub_mem)
				(m2 #"ex_access G ⊆ ex_E G → v ∈ ex_access G → v ∈ ex_E G" sub_mem)
				(r1 #"plain_graph G → u ∈ ex_E G → (¬ at_least_acq (ex_ord G u) ∧ ¬ at_least_rel (ex_ord G u)) ∧ (¬ ex_ord G u = ord_na ∧ ¬ ex_excl G u = excl_yes)" pl_rlx)
				(r2 #"plain_graph G → v ∈ ex_E G → (¬ at_least_acq (ex_ord G v) ∧ ¬ at_least_rel (ex_ord G v)) ∧ (¬ ex_ord G v = ord_na ∧ ¬ ex_excl G v = excl_yes)" pl_rlx)
				(k1 #"ex_race G (imm_hb G) u v → ¬ plain_graph G" (by taut rc sb m1 m2 r1 r2))
				(k2 #"∃ u ∃ v ex_race G (imm_hb G) u v → ¬ plain_graph G" (!! eex u (!! eex v k1)))
				(dr #"racy G (imm_hb G) ↔ ∃ u ∃ v ex_race G (imm_hb G) u v" Lbiid)
				(by taut ub k2 dr)))))
