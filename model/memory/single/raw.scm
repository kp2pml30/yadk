(define-library (model memory single raw)
	(import (owl toplevel)
		(core file)
		(prefix (only (model memory exec within) F) model/memory/exec/within:)
		(prefix (only (model memory single single) F) model/memory/single/single:)
		(prefix (only (model memory raw ppo) F) model/memory/raw/ppo:)
		(prefix (only (model memory raw raw) F) model/memory/raw/raw:))
	(export F)
	(begin
		(define F (unit "model/memory/single/raw"))
		(import-unit F model/memory/exec/within:F)
		(import-unit F model/memory/single/single:F)
		(import-unit F model/memory/raw/ppo:F)
		(import-unit F model/memory/raw/raw:F)
		(theorem F sr_t ((G class)) #"single_consistent G ∧ imm_wf G → transitive (ex_po G)"
			(proof
				(w #"single_consistent G → ex_wf G ∧ ex_complete G" single_wf)
				(o #"ex_wf G → strict_order (ex_E G) (ex_po G)" ex_po_order)
				(by taut w o (strict_order (ex_E G) (ex_po G)))))
		(theorem F sr_irreflexive ((G class) (a set)) #"single_consistent G ∧ imm_wf G → ¬ related (ex_po G) a a"
			(proof
				(w #"single_consistent G → ex_wf G ∧ ex_complete G" single_wf)
				(o #"ex_wf G → irreflexive (ex_po G)" ex_po_irreflexive)
				(i #"irreflexive (ex_po G) → ¬ related (ex_po G) a a" irreflexive_at)
				(by taut w o i)))
		(theorem F sr_po ((G class) (a b set)) #"single_consistent G ∧ imm_wf G → related (ex_po G) a b → related (ex_po G) a b" (proof (by taut)))
		(theorem F sr_rf ((G class) (a b set)) #"single_consistent G ∧ imm_wf G → related (ex_rf G) a b → related (ex_po G) a b" '(anwl single_rf_po))
		(theorem F sr_mo ((G class) (a b set)) #"single_consistent G ∧ imm_wf G → related (ex_mo G) a b → related (ex_po G) a b" '(anwl single_mo_po))
		(theorem F sr_fr ((G class) (a b set)) #"single_consistent G ∧ imm_wf G → related (ex_fr G) a b → related (ex_po G) a b" '(anwl single_fr_po))
		(theorem F sr_eco ((G class) (a b set)) #"single_consistent G ∧ imm_wf G → related (ex_eco G) a b → related (ex_po G) a b" '(anwl single_eco_po))
		# What is outside the program order is nothing here
		(theorem F sr_rfe ((G class) (a b set)) #"single_consistent G ∧ imm_wf G → related (imm_rfe G) a b → related (ex_po G) a b"
			(proof
				(e #"related (imm_rfe G) a b ↔ related (ex_rf G) a b ∧ ¬ related (ex_po G) a b" related_imm_external)
				(r #"single_consistent G ∧ imm_wf G → related (ex_rf G) a b → related (ex_po G) a b" sr_rf)
				(by taut e r)))
		(theorem F sr_rfi ((G class) (a b set)) #"single_consistent G ∧ imm_wf G → related (imm_rfi G) a b → related (ex_po G) a b"
			(proof (e #"related (imm_rfi G) a b ↔ related (ex_rf G) a b ∧ related (ex_po G) a b" related_imm_internal) (by taut e)))
		(theorem F sr_rmw ((G class) (a b set)) #"single_consistent G ∧ imm_wf G → related (ex_rmw G) a b → related (ex_po G) a b"
			(proof
				(w #"single_consistent G → ex_wf G ∧ ex_complete G" single_wf)
				(r #"ex_wf G → related (ex_rmw G) a b → (a ∈ ex_Rex G ∧ b ∈ ex_Wex G) ∧ (related (immediate (ex_po G)) a b ∧ ex_loc G a = ex_loc G b)" ex_rmw_at)
				(i #"related (immediate (ex_po G)) a b ↔ related (ex_po G) a b ∧ ¬ ∃ z (related (ex_po G) a z ∧ related (ex_po G) z b)" (!! related_immediate z))
				(by taut w r i)))
		(theorem F sr_rs ((G class) (a b set)) #"single_consistent G ∧ imm_wf G → related (imm_rs G) a b → a = b ∨ related (ex_po G) a b"
			(proof
				(within_union
					(!! within_both z sr_t within_identity (!! within_both y sr_t (within_weak within_po_loc) within_identity))
					(!! within_both z sr_t within_identity
						(!! within_star x y sr_t (!! within_both w sr_t (within_optional within_po_loc) (within_weak (!! within_left v sr_t sr_rf (within_weak sr_rmw)))))))))
		(theorem F sr_release ((G class) (a b set)) #"single_consistent G ∧ imm_wf G → related (imm_release G) a b → a = b ∨ related (ex_po G) a b"
			(proof (!! within_both z sr_t (within_union within_identity (within_weak (!! within_right y sr_t within_identity sr_po))) sr_rs)))
		(theorem F sr_sw ((G class) (a b set)) #"single_consistent G ∧ imm_wf G → related (imm_sw G) a b → related (ex_po G) a b"
			(proof
				(!! within_right z sr_t sr_release
					(!! within_left y sr_t
						(within_union sr_rfi (!! within_right x sr_t (within_optional within_po_loc) sr_rfe))
						(within_union within_identity (within_weak (!! within_left w sr_t sr_po within_identity)))))))
		(theorem F sr_hb ((G class) (a b set)) #"single_consistent G ∧ imm_wf G → related (imm_hb G) a b → related (ex_po G) a b"
			(proof (!! within_closure x y sr_t (within_union sr_po sr_sw))))
		(theorem F sr_imm_eco ((G class) (a b set)) #"single_consistent G ∧ imm_wf G → related (imm_eco G) a b → related (ex_po G) a b"
			(proof
				(i #"related (imm_eco G) a b → related (ex_eco G) a b" imm_eco_sub)
				(e #"single_consistent G ∧ imm_wf G → related (ex_eco G) a b → related (ex_po G) a b" sr_eco)
				(by taut i e)))
		(theorem F sr_addr ((G class) (a b set)) #"single_consistent G ∧ imm_wf G → related (imm_addr G) a b → related (ex_po G) a b"
			(proof (h #"imm_wf G → related (imm_addr G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_access G)" imm_addr_at) (by taut h)))
		(theorem F sr_bob ((G class) (a b set)) #"single_consistent G ∧ imm_wf G → related (imm_bob G) a b → related (ex_po G) a b"
			(proof
				(h #"related (imm_bob G) a b ↔ (related (ex_po G) a b ∧ b ∈ imm_Wrel G) ∨ (a ∈ imm_Racq G ∧ related (ex_po G) a b) ∨ (related (ex_po G) a b ∧ b ∈ ex_F G) ∨ (a ∈ ex_F G ∧ related (ex_po G) a b) ∨ (a ∈ imm_Wrel G ∧ (related (ex_po_loc G) a b ∧ b ∈ ex_W G))"
					related_imm_bob)
				(l #"single_consistent G ∧ imm_wf G → related (ex_po_loc G) a b → related (ex_po G) a b" within_po_loc)
				(by taut h l)))
		(theorem F sr_psc ((G class) (a b set)) #"single_consistent G ∧ imm_wf G → related (imm_psc G) a b → related (ex_po G) a b"
			(proof
				(!! within_right z sr_t within_identity (!! within_left y sr_t sr_hb
					(within_weak (!! within_left x sr_t sr_imm_eco (within_weak (!! within_left w sr_t sr_hb within_identity))))))))
		(theorem F sr_ar ((G class) (a b set)) #"single_consistent G ∧ imm_wf G → related (imm_ar G) a b → related (ex_po G) a b"
			(proof
				(d #"related (imm_detour G) a b ↔ related (compose (imm_moe G) (imm_rfe G)) a b ∧ related (ex_po G) a b" related_inter)
				(within_union (within_union (within_union (within_union (within_union sr_rfe sr_bob) (anwr imm_ppo_po)) (by taut d)) sr_psc)
					(!! within_right z sr_t within_identity (!! within_left y sr_t sr_po within_identity)))))
		(theorem F sr_coherent ((G class)) #"single_consistent G ∧ imm_wf G → imm_coherent G"
			(proof
				(i #"single_consistent G ∧ imm_wf G → ¬ related (ex_po G) x x" sr_irreflexive)
				(h #"single_consistent G ∧ imm_wf G → related (compose (imm_hb G) (optional (imm_eco G))) x x → related (ex_po G) x x"
					(!! within_left z sr_t sr_hb (within_optional sr_imm_eco)))
				(n #"single_consistent G ∧ imm_wf G → ¬ related (compose (imm_hb G) (optional (imm_eco G))) x x" (by taut i h))
				(!! iald x n)))
		(theorem F sr_acyclic ((G class)) #"single_consistent G ∧ imm_wf G → acyclic (imm_ar G)"
			(proof
				(i #"single_consistent G ∧ imm_wf G → ¬ related (ex_po G) z z" sr_irreflexive)
				(h #"single_consistent G ∧ imm_wf G → related (closure (imm_ar G)) z z → related (ex_po G) z z" (!! within_closure x y sr_t sr_ar))
				(n #"single_consistent G ∧ imm_wf G → ¬ related (closure (imm_ar G)) z z" (by taut i h))
				(!! iald z n)))
		(theorem F sr_publication ((G class)) #"single_consistent G ∧ imm_wf G → raw_publication G"
			(proof
				(i #"single_consistent G ∧ imm_wf G → ¬ related (ex_po G) x x" sr_irreflexive)
				(h #"single_consistent G ∧ imm_wf G → related (compose (identity_on (ex_W G)) (compose (ex_po G) (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G))))) x x → related (ex_po G) x x"
					(!! within_right z sr_t within_identity (!! within_left y sr_t sr_po (!! within_both w sr_t within_identity
						(!! within_both v sr_t (!! within_star u t sr_t (within_weak (within_union sr_ar sr_addr))) (within_weak sr_eco))))))
				(n #"single_consistent G ∧ imm_wf G → ¬ related (compose (identity_on (ex_W G)) (compose (ex_po G) (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G))))) x x" (by taut i h))
				(!! iald x n)))
		(theorem F sr_atomic ((G class)) #"single_consistent G ∧ imm_wf G → imm_atomic G"
			(proof
				(m #"single_consistent G → related (ex_mo G) z y → related (ex_po G) z y" single_mo_po)
				(e #"related (imm_moe G) z y ↔ related (ex_mo G) z y ∧ ¬ related (ex_po G) z y" related_imm_external)
				(k #"single_consistent G ∧ imm_wf G → related (imm_fre G) x z → related (imm_moe G) z y → related empty_class x y" (by taut m e))
				(h #"(single_consistent G ∧ imm_wf G) ∧ ∃ z (related (imm_fre G) x z ∧ related (imm_moe G) z y) → related empty_class x y" (imp (!! opsElim z (by taut k))))
				(s #"single_consistent G ∧ imm_wf G → compose (imm_fre G) (imm_moe G) ⊆ empty_class" (!! relation_sub x y h))
				(r #"inter_class (ex_rmw G) (compose (imm_fre G) (imm_moe G)) ⊆ compose (imm_fre G) (imm_moe G)" inter_sub_right)
				(t #"inter_class (ex_rmw G) (compose (imm_fre G) (imm_moe G)) ⊆ compose (imm_fre G) (imm_moe G) ∧ compose (imm_fre G) (imm_moe G) ⊆ empty_class → inter_class (ex_rmw G) (compose (imm_fre G) (imm_moe G)) ⊆ empty_class"
					sub_trans)
				(q #"inter_class (ex_rmw G) (compose (imm_fre G) (imm_moe G)) ⊆ empty_class → inter_class (ex_rmw G) (compose (imm_fre G) (imm_moe G)) = empty_class" sub_empty)
				(by taut s r t q (imm_atomic G))))
		(theorem F pub single_raw ((G class)) #"single_consistent G ∧ imm_wf G → raw_consistent G"
			(proof
				(w #"single_consistent G → ex_wf G ∧ ex_complete G" single_wf)
				(c #"single_consistent G ∧ imm_wf G → imm_coherent G" sr_coherent)
				(a #"single_consistent G ∧ imm_wf G → imm_atomic G" sr_atomic)
				(r #"single_consistent G ∧ imm_wf G → acyclic (imm_ar G)" sr_acyclic)
				(p #"single_consistent G ∧ imm_wf G → raw_publication G" sr_publication)
				(by taut w c a r p (raw_consistent G) (imm_consistent G))))
		(theorem F sr_ordered ((G class) (t a b set) (bound x set))
			#"ex_wf G ∧ ∀ x (x ∈ ex_E G → ex_tid G x = tid_init ∨ ex_tid G x = t) → (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ¬ a = b ∧ ex_loc G a = ex_loc G b → related (ex_po G) a b ∨ related (ex_po G) b a"
			(proof
				(h #"ex_wf G ∧ ∀ x (x ∈ ex_E G → ex_tid G x = tid_init ∨ ex_tid G x = t) → ∀ x (x ∈ ex_E G → ex_tid G x = tid_init ∨ ex_tid G x = t)" anr)
				(ta #"ex_wf G ∧ ∀ x (x ∈ ex_E G → ex_tid G x = tid_init ∨ ex_tid G x = t) → (a ∈ ex_E G → ex_tid G a = tid_init ∨ ex_tid G a = t)" (by inst h a))
				(tb #"ex_wf G ∧ ∀ x (x ∈ ex_E G → ex_tid G x = tid_init ∨ ex_tid G x = t) → (b ∈ ex_E G → ex_tid G b = tid_init ∨ ex_tid G b = t)" (by inst h b))
				(ia #"a ∈ ex_init G ↔ a ∈ ex_E G ∧ ex_tid G a = tid_init" in_ex_init)
				(ib #"b ∈ ex_init G ↔ b ∈ ex_E G ∧ ex_tid G b = tid_init" in_ex_init)
				(iu #"ex_wf G → a ∈ ex_init G ∧ b ∈ ex_init G ∧ ex_loc G a = ex_loc G b → a = b" ex_init_unique)
				(p1 #"ex_wf G → a ∈ ex_init G ∧ b ∈ ex_E G ∧ ¬ b ∈ ex_init G → related (ex_po G) a b" ex_po_init)
				(p2 #"ex_wf G → b ∈ ex_init G ∧ a ∈ ex_E G ∧ ¬ a ∈ ex_init G → related (ex_po G) b a" ex_po_init)
				(tt #"ex_wf G → ¬ t = tid_init → total_on (ex_thread G t) (ex_po G)" ex_po_total)
				(to #"total_on (ex_thread G t) (ex_po G) → a ∈ ex_thread G t ∧ b ∈ ex_thread G t ∧ ¬ a = b → related (ex_po G) a b ∨ related (ex_po G) b a"
					total_on_at)
				(ha #"a ∈ ex_thread G t ↔ a ∈ ex_E G ∧ ex_tid G a = t" in_ex_thread)
				(hb #"b ∈ ex_thread G t ↔ b ∈ ex_E G ∧ ex_tid G b = t" in_ex_thread)
				(ne #"ex_tid G a = t → t = tid_init → ex_tid G a = tid_init" Teqtr)
				(by taut ta tb ia ib iu p1 p2 tt to ha hb ne)))
		(theorem F sr_no_race ((G class) (a b set)) #"single_consistent G → ¬ ex_race G (imm_hb G) a b"
			(proof
				(u #"single_consistent G ↔ (ex_wf G ∧ ex_complete G) ∧ single_thread G ∧ acyclic (single_order G)" Lbiid)
				(s #"single_thread G ↔ ∃ t ∀ x (x ∈ ex_E G → ex_tid G x = tid_init ∨ ex_tid G x = t)" Lbiid)
				(l #"ex_wf G ∧ ∀ x (x ∈ ex_E G → ex_tid G x = tid_init ∨ ex_tid G x = t) → (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ¬ a = b ∧ ex_loc G a = ex_loc G b → related (ex_po G) a b ∨ related (ex_po G) b a" (!! sr_ordered x))
				(e #"ex_wf G → (∃ t ∀ x (x ∈ ex_E G → ex_tid G x = tid_init ∨ ex_tid G x = t) → ((a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ¬ a = b ∧ ex_loc G a = ex_loc G b → related (ex_po G) a b ∨ related (ex_po G) b a))"
					(!! opsElim t (exp l)))
				(aa #"a ∈ ex_access G ↔ a ∈ ex_R G ∨ a ∈ ex_W G" in_ex_access) (ar #"a ∈ ex_R G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_read" in_ex_R) (aw #"a ∈ ex_W G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_write" in_ex_W)
				(ab #"b ∈ ex_access G ↔ b ∈ ex_R G ∨ b ∈ ex_W G" in_ex_access) (br #"b ∈ ex_R G ↔ b ∈ ex_E G ∧ ex_kind G b = kind_read" in_ex_R) (bw #"b ∈ ex_W G ↔ b ∈ ex_E G ∧ ex_kind G b = kind_write" in_ex_W)
				(p #"related (ex_po G) a b → related (imm_hb G) a b" imm_hb_po)
				(q #"related (ex_po G) b a → related (imm_hb G) b a" imm_hb_po)
				(by taut u s e aa ar aw ab br bw p q (ex_race G (imm_hb G) a b))))
		(theorem F pub single_no_ub ((G class)) #"single_consistent G → ¬ raw_ub G"
			(proof
				(n #"single_consistent G → ¬ ex_race G (imm_hb G) x y" sr_no_race)
				(k #"single_consistent G → ex_race G (imm_hb G) x y → ¬ T." (by taut n))
				(e #"single_consistent G → ∃ x ∃ y ex_race G (imm_hb G) x y → ¬ T." (!! opsElim x (!! opsElim y k)))
				(r #"racy G (imm_hb G) ↔ ∃ x ∃ y ex_race G (imm_hb G) x y" Lbiid)
				(by taut e r (raw_ub G))))))
