(define-library (model memory single single)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model memory exec derived) F) model/memory/exec/derived:))
	(export F)
	(begin
		(define F (unit "model/memory/single/single"))
		(import-unit F model/memory/exec/derived:F)
		(def F single_thread ((G class) (dummy t x set)) wff #"∃ t ∀ x (x ∈ ex_E G → ex_tid G x = tid_init ∨ ex_tid G x = t)")
		(def F single_order ((G class)) class #"union_class (union_class (union_class (ex_po G) (ex_rf G)) (ex_mo G)) (ex_fr G)")
		(def F single_consistent ((G class)) wff #"(ex_wf G ∧ ex_complete G) ∧ single_thread G ∧ acyclic (single_order G)")
		(theorem F pub related_single_order ((G class) (a b set))
			#"related (single_order G) a b ↔ related (ex_po G) a b ∨ related (ex_rf G) a b ∨ related (ex_mo G) a b ∨ related (ex_fr G) a b"
			(proof
				(u3 #"related (single_order G) a b ↔ related (union_class (union_class (ex_po G) (ex_rf G)) (ex_mo G)) a b ∨ related (ex_fr G) a b" related_union)
				(u2 #"related (union_class (union_class (ex_po G) (ex_rf G)) (ex_mo G)) a b ↔ related (union_class (ex_po G) (ex_rf G)) a b ∨ related (ex_mo G) a b"
					related_union)
				(u1 #"related (union_class (ex_po G) (ex_rf G)) a b ↔ related (ex_po G) a b ∨ related (ex_rf G) a b" related_union)
				(by taut u3 u2 u1)))
		(theorem F pub single_wf ((G class)) #"single_consistent G → ex_wf G ∧ ex_complete G"
			(proof
				(u #"single_consistent G ↔ (ex_wf G ∧ ex_complete G) ∧ single_thread G ∧ acyclic (single_order G)" Lbiid)
				(by taut u)))
		(theorem F pub single_acyclic ((G class) (a set)) #"single_consistent G → ¬ related (closure (single_order G)) a a"
			(proof
				(u #"single_consistent G ↔ (ex_wf G ∧ ex_complete G) ∧ single_thread G ∧ acyclic (single_order G)" Lbiid)
				(c #"acyclic (single_order G) → ¬ related (closure (single_order G)) a a" acyclic_at)
				(by taut u c)))
		# No step of the order is against the program order
		(theorem F single_not_back ((G class) (a b set)) #"acyclic (single_order G) → related (single_order G) a b → ¬ related (ex_po G) b a"
			(proof
				(so #"related (single_order G) b a ↔ related (ex_po G) b a ∨ related (ex_rf G) b a ∨ related (ex_mo G) b a ∨ related (ex_fr G) b a"
					related_single_order)
				(c1 #"related (single_order G) a b → related (closure (single_order G)) a b" related_closure_base)
				(c2 #"related (single_order G) b a → related (closure (single_order G)) b a" related_closure_base)
				(ct #"related (closure (single_order G)) a b ∧ related (closure (single_order G)) b a → related (closure (single_order G)) a a"
					related_closure_trans)
				(ac #"acyclic (single_order G) → ¬ related (closure (single_order G)) a a" acyclic_at)
				(by taut so c1 c2 ct ac)))
		# A step of the order between 2 different events, not both init, is along the program order: `t` is the thread
		(theorem F single_along ((G class) (t a b set) (bound x set))
			#"(ex_wf G ∧ acyclic (single_order G)) ∧ ∀ x (x ∈ ex_E G → ex_tid G x = tid_init ∨ ex_tid G x = t) → ((a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ¬ a = b) ∧ related (single_order G) a b ∧ ¬ (a ∈ ex_init G ∧ b ∈ ex_init G) → related (ex_po G) a b"
			(proof
				(h #"(ex_wf G ∧ acyclic (single_order G)) ∧ ∀ x (x ∈ ex_E G → ex_tid G x = tid_init ∨ ex_tid G x = t) → ∀ x (x ∈ ex_E G → ex_tid G x = tid_init ∨ ex_tid G x = t)"
					anr)
				(ta #"(ex_wf G ∧ acyclic (single_order G)) ∧ ∀ x (x ∈ ex_E G → ex_tid G x = tid_init ∨ ex_tid G x = t) → (a ∈ ex_E G → ex_tid G a = tid_init ∨ ex_tid G a = t)"
					(by inst h a))
				(tb #"(ex_wf G ∧ acyclic (single_order G)) ∧ ∀ x (x ∈ ex_E G → ex_tid G x = tid_init ∨ ex_tid G x = t) → (b ∈ ex_E G → ex_tid G b = tid_init ∨ ex_tid G b = t)"
					(by inst h b))
				(ia #"a ∈ ex_init G ↔ a ∈ ex_E G ∧ ex_tid G a = tid_init" in_ex_init)
				(ib #"b ∈ ex_init G ↔ b ∈ ex_E G ∧ ex_tid G b = tid_init" in_ex_init)
				(p1 #"ex_wf G → a ∈ ex_init G ∧ b ∈ ex_E G ∧ ¬ b ∈ ex_init G → related (ex_po G) a b" ex_po_init)
				(p2 #"ex_wf G → b ∈ ex_init G ∧ a ∈ ex_E G ∧ ¬ a ∈ ex_init G → related (ex_po G) b a" ex_po_init)
				(nb #"acyclic (single_order G) → related (single_order G) a b → ¬ related (ex_po G) b a" single_not_back)
				(tt #"ex_wf G → ¬ t = tid_init → total_on (ex_thread G t) (ex_po G)" ex_po_total)
				(to #"total_on (ex_thread G t) (ex_po G) → a ∈ ex_thread G t ∧ b ∈ ex_thread G t ∧ ¬ a = b → related (ex_po G) a b ∨ related (ex_po G) b a"
					total_on_at)
				(ha #"a ∈ ex_thread G t ↔ a ∈ ex_E G ∧ ex_tid G a = t" in_ex_thread)
				(hb #"b ∈ ex_thread G t ↔ b ∈ ex_E G ∧ ex_tid G b = t" in_ex_thread)
				(ne #"ex_tid G a = t → t = tid_init → ex_tid G a = tid_init" Teqtr)
				(k1 #"ex_wf G ∧ acyclic (single_order G) → a ∈ ex_init G ∧ ¬ b ∈ ex_init G ∧ b ∈ ex_E G ∧ related (single_order G) a b → related (ex_po G) a b"
					(by taut p1))
				(k2 #"ex_wf G ∧ acyclic (single_order G) → ¬ (b ∈ ex_init G ∧ ¬ a ∈ ex_init G ∧ a ∈ ex_E G ∧ related (single_order G) a b)" (by taut p2 nb))
				(k3 #"ex_wf G ∧ acyclic (single_order G) → (a ∈ ex_E G ∧ ex_tid G a = t) ∧ (b ∈ ex_E G ∧ ex_tid G b = t) ∧ ¬ a ∈ ex_init G ∧ ¬ a = b ∧ related (single_order G) a b → related (ex_po G) a b"
					(by taut ia nb tt to ha hb ne))
				(by taut ta tb ia ib k1 k2 k3)))
		(theorem F single_order_along ((G class) (t a b set) (bound x set))
			#"(ex_wf G ∧ acyclic (single_order G)) ∧ ∀ x (x ∈ ex_E G → ex_tid G x = tid_init ∨ ex_tid G x = t) → related (single_order G) a b → related (ex_po G) a b"
			(proof
				(al #"(ex_wf G ∧ acyclic (single_order G)) ∧ ∀ x (x ∈ ex_E G → ex_tid G x = tid_init ∨ ex_tid G x = t) → ((a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ¬ a = b) ∧ related (single_order G) a b ∧ ¬ (a ∈ ex_init G ∧ b ∈ ex_init G) → related (ex_po G) a b"
					(!! single_along x))
				(so #"related (single_order G) a b ↔ related (ex_po G) a b ∨ related (ex_rf G) a b ∨ related (ex_mo G) a b ∨ related (ex_fr G) a b"
					related_single_order)
				(rf #"ex_wf G → related (ex_rf G) a b → (a ∈ ex_W G ∧ b ∈ ex_R G) ∧ (ex_loc G a = ex_loc G b ∧ ex_val G a = ex_val G b)" ex_rf_at)
				(fr #"ex_wf G → related (ex_fr G) a b → (a ∈ ex_R G ∧ b ∈ ex_W G) ∧ ex_loc G a = ex_loc G b" ex_fr_at)
				(mo #"ex_wf G → strict_order (ex_W G) (ex_mo G)" ex_mo_order)
				(mn #"strict_order (ex_W G) (ex_mo G) → related (ex_mo G) a b → a ∈ ex_W G ∧ b ∈ ex_W G" strict_order_on)
				(mi #"strict_order (ex_W G) (ex_mo G) → ¬ related (ex_mo G) b b" strict_order_irrefl)
				(ml #"ex_wf G → related (ex_mo G) a b → ex_loc G a = ex_loc G b" ex_mo_loc)
				(iu #"ex_wf G → a ∈ ex_init G ∧ b ∈ ex_init G ∧ ex_loc G a = ex_loc G b → a = b" ex_init_unique)
				(wa #"a ∈ ex_W G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_write" in_ex_W)
				(wb #"b ∈ ex_W G ↔ b ∈ ex_E G ∧ ex_kind G b = kind_write" in_ex_W)
				(ra #"a ∈ ex_R G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_read" in_ex_R)
				(rb #"b ∈ ex_R G ↔ b ∈ ex_E G ∧ ex_kind G b = kind_read" in_ex_R)
				(na #"a ∈ ex_R G → ¬ a ∈ ex_W G" ex_R_not_W)
				(nb #"b ∈ ex_R G → ¬ b ∈ ex_W G" ex_R_not_W)
				(iw #"ex_wf G → ex_init G ⊆ ex_W G" ex_init_write)
				(sa #"ex_init G ⊆ ex_W G → a ∈ ex_init G → a ∈ ex_W G" sub_mem)
				(sb #"ex_init G ⊆ ex_W G → b ∈ ex_init G → b ∈ ex_W G" sub_mem)
				(e1 #"a = b → (a ∈ ex_W G ↔ b ∈ ex_W G)" (by congr))
				(e2 #"a = b → (related (ex_mo G) a b ↔ related (ex_mo G) b b)" (by congr))
				(kr #"ex_wf G → related (ex_rf G) a b → ((a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ¬ a = b) ∧ ¬ (a ∈ ex_init G ∧ b ∈ ex_init G)"
					(by taut rf wa rb nb iw sb e1))
				(kf #"ex_wf G → related (ex_fr G) a b → ((a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ¬ a = b) ∧ ¬ (a ∈ ex_init G ∧ b ∈ ex_init G)"
					(by taut fr ra wb na iw sa e1))
				(km #"ex_wf G → related (ex_mo G) a b → ((a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ¬ a = b) ∧ ¬ (a ∈ ex_init G ∧ b ∈ ex_init G)"
					(by taut mo mn mi ml iu wa wb e2))
				(by taut al so kr kf km)))
		(theorem F pub single_order_po ((G class) (a b set)) #"single_consistent G → related (single_order G) a b → related (ex_po G) a b"
			(proof
				(u #"single_consistent G ↔ (ex_wf G ∧ ex_complete G) ∧ single_thread G ∧ acyclic (single_order G)" Lbiid)
				(l #"(ex_wf G ∧ acyclic (single_order G)) ∧ ∀ x (x ∈ ex_E G → ex_tid G x = tid_init ∨ ex_tid G x = t) → related (single_order G) a b → related (ex_po G) a b"
					(!! single_order_along x))
				(e #"ex_wf G ∧ acyclic (single_order G) → (∃ t ∀ x (x ∈ ex_E G → ex_tid G x = tid_init ∨ ex_tid G x = t) → (related (single_order G) a b → related (ex_po G) a b))"
					(!! opsElim t (exp l)))
				(s #"single_thread G ↔ ∃ t ∀ x (x ∈ ex_E G → ex_tid G x = tid_init ∨ ex_tid G x = t)" Lbiid)
				(by taut u e s)))
		(theorem F pub single_rf_po ((G class) (a b set)) #"single_consistent G → related (ex_rf G) a b → related (ex_po G) a b"
			(proof
				(p #"single_consistent G → related (single_order G) a b → related (ex_po G) a b" single_order_po)
				(so #"related (single_order G) a b ↔ related (ex_po G) a b ∨ related (ex_rf G) a b ∨ related (ex_mo G) a b ∨ related (ex_fr G) a b"
					related_single_order)
				(by taut p so)))
		(theorem F pub single_mo_po ((G class) (a b set)) #"single_consistent G → related (ex_mo G) a b → related (ex_po G) a b"
			(proof
				(p #"single_consistent G → related (single_order G) a b → related (ex_po G) a b" single_order_po)
				(so #"related (single_order G) a b ↔ related (ex_po G) a b ∨ related (ex_rf G) a b ∨ related (ex_mo G) a b ∨ related (ex_fr G) a b"
					related_single_order)
				(by taut p so)))
		(theorem F pub single_fr_po ((G class) (a b set)) #"single_consistent G → related (ex_fr G) a b → related (ex_po G) a b"
			(proof
				(p #"single_consistent G → related (single_order G) a b → related (ex_po G) a b" single_order_po)
				(so #"related (single_order G) a b ↔ related (ex_po G) a b ∨ related (ex_rf G) a b ∨ related (ex_mo G) a b ∨ related (ex_fr G) a b"
					related_single_order)
				(by taut p so)))
		(theorem F pub single_eco_po ((G class) (a b set)) #"single_consistent G → related (ex_eco G) a b → related (ex_po G) a b"
			(proof
				(r #"single_consistent G → related (ex_rf G) x y → related (ex_po G) x y" single_rf_po)
				(m #"single_consistent G → related (ex_mo G) x y → related (ex_po G) x y" single_mo_po)
				(f #"single_consistent G → related (ex_fr G) x y → related (ex_po G) x y" single_fr_po)
				(u2 #"related (union_class (union_class (ex_rf G) (ex_mo G)) (ex_fr G)) x y ↔ related (union_class (ex_rf G) (ex_mo G)) x y ∨ related (ex_fr G) x y"
					related_union)
				(u1 #"related (union_class (ex_rf G) (ex_mo G)) x y ↔ related (ex_rf G) x y ∨ related (ex_mo G) x y" related_union)
				(k #"single_consistent G → (related (union_class (union_class (ex_rf G) (ex_mo G)) (ex_fr G)) x y → related (ex_po G) x y)" (by taut r m f u2 u1))
				(g #"single_consistent G → ∀ x ∀ y (related (union_class (union_class (ex_rf G) (ex_mo G)) (ex_fr G)) x y → related (ex_po G) x y)"
					(!! iald x (!! iald y k)))
				(cl #"∀ x ∀ y (related (union_class (union_class (ex_rf G) (ex_mo G)) (ex_fr G)) x y → related (ex_po G) x y) → transitive (ex_po G) → related (ex_eco G) a b → related (ex_po G) a b"
					(!! closure_least_at x y))
				(w #"single_consistent G → ex_wf G ∧ ex_complete G" single_wf)
				(o #"ex_wf G → strict_order (ex_E G) (ex_po G)" ex_po_order)
				(s #"strict_order (ex_E G) (ex_po G) ↔ relation_on (ex_E G) (ex_po G) ∧ irreflexive (ex_po G) ∧ transitive (ex_po G)" Lbiid)
				(by taut g cl w o s)))
		(theorem F single_order_none ((a b set)) #"¬ related (single_order empty_class) a b"
			(proof
				(w #"ex_wf empty_class" ex_wf_empty)
				(so #"related (single_order empty_class) a b ↔ related (ex_po empty_class) a b ∨ related (ex_rf empty_class) a b ∨ related (ex_mo empty_class) a b ∨ related (ex_fr empty_class) a b"
					related_single_order)
				(m1 #"¬ related (ex_po empty_class) a b" related_none)
				(m2 #"¬ related (ex_rf empty_class) a b" related_none)
				(m3 #"¬ related (ex_mo empty_class) a b" related_none)
				(fa #"ex_wf empty_class → related (ex_fr empty_class) a b → (a ∈ ex_R empty_class ∧ b ∈ ex_W empty_class) ∧ ex_loc empty_class a = ex_loc empty_class b"
					ex_fr_at)
				(rn #"¬ a ∈ ex_R empty_class" read_none)
				(by taut w so m1 m2 m3 fa rn)))
		(theorem F pub single_consistent_empty () #"single_consistent empty_class"
			(proof
				(w #"ex_wf empty_class" ex_wf_empty)
				(c #"ex_complete empty_class" ex_complete_empty)
				(n #"¬ x ∈ ex_E empty_class" event_none)
				(k #"x ∈ ex_E empty_class → ex_tid empty_class x = tid_init ∨ ex_tid empty_class x = t" (by taut n))
				(h #"T. → ∀ x (x ∈ ex_E empty_class → ex_tid empty_class x = tid_init ∨ ex_tid empty_class x = t)" (La1i (!! ax_gen x k)))
				(e #"T. → single_thread empty_class" (by exi h t))
				(tr #"T." tru)
				(nh #"¬ related (single_order empty_class) x y" single_order_none)
				(ni #"¬ related (single_order empty_class) x x" single_order_none)
				(nt #"related (single_order empty_class) x y ∧ related (single_order empty_class) y z → related (single_order empty_class) x z" (by taut nh))
				(ao #"irreflexive (single_order empty_class) ∧ transitive (single_order empty_class) → acyclic (single_order empty_class)" acyclic_of_order)
				(ir #"irreflexive (single_order empty_class)" (!! ax_gen x ni))
				(tv #"transitive (single_order empty_class)" (!! ax_gen x (!! ax_gen y (!! ax_gen z nt))))
				(u #"single_consistent empty_class ↔ (ex_wf empty_class ∧ ex_complete empty_class) ∧ single_thread empty_class ∧ acyclic (single_order empty_class)" Lbiid)
				(by taut w c e tr ao ir tv u)))))
