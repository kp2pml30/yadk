(define-library (model memory litmus raw)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model memory raw raw) F) model/memory/raw/raw:)
		(prefix (only (model memory object imm) F) model/memory/object/imm:))
	(export F)
	(begin
		(define F (unit "model/memory/litmus/raw"))
		(import-unit F model/memory/raw/raw:F)
		(import-unit F model/memory/object/imm:F)
		(theorem F lr_wf ((G class)) #"raw_consistent G → imm_consistent G ∧ (imm_wf G ∧ ex_wf G)"
			(proof
				(i #"raw_consistent G → imm_consistent G" raw_consistent_imm)
				(w #"imm_consistent G → imm_wf G" imm_consistent_wf)
				(e #"imm_wf G → ex_wf G" imm_wf_ex)
				(by taut i w e)))
		(theorem F lr_fr ((G class) (a b v set)) #"related (ex_rf G) v a ∧ related (ex_mo G) v b → related (ex_fr G) a b"
			(proof
				(f #"related (ex_fr G) a b ↔ ∃ z (related (ex_rf G) z a ∧ related (ex_mo G) z b)" (!! related_ex_fr z))
				(h #"related (ex_rf G) v a ∧ related (ex_mo G) v b → related (ex_rf G) v a ∧ related (ex_mo G) v b" Lid)
				(e #"related (ex_rf G) v a ∧ related (ex_mo G) v b → ∃ z (related (ex_rf G) z a ∧ related (ex_mo G) z b)" (by exi h v))
				(by taut f e)))
		# `mo ; rf?` and `fr ; rf?` are in `eco` of IMM, and so is `rf`
		(theorem F lr_eco ((G class) (a b c set))
			#"(related (ex_mo G) a c ∨ related (ex_fr G) a c) ∧ (c = b ∨ related (ex_rf G) c b) → related (imm_eco G) a b"
			(proof
				(t1 #"related (imm_eco G) a b ↔ related (union_class (ex_rf G) (compose (ex_mo G) (optional (ex_rf G)))) a b ∨ related (compose (ex_fr G) (optional (ex_rf G))) a b" related_union)
				(t2 #"related (union_class (ex_rf G) (compose (ex_mo G) (optional (ex_rf G)))) a b ↔ related (ex_rf G) a b ∨ related (compose (ex_mo G) (optional (ex_rf G))) a b" related_union)
				(cm #"related (compose (ex_mo G) (optional (ex_rf G))) a b ↔ ∃ z (related (ex_mo G) a z ∧ related (optional (ex_rf G)) z b)" (!! related_compose z))
				(cf #"related (compose (ex_fr G) (optional (ex_rf G))) a b ↔ ∃ z (related (ex_fr G) a z ∧ related (optional (ex_rf G)) z b)" (!! related_compose z))
				(o #"related (optional (ex_rf G)) c b ↔ c = b ∨ related (ex_rf G) c b" related_optional)
				(hm #"related (ex_mo G) a c ∧ related (optional (ex_rf G)) c b → related (ex_mo G) a c ∧ related (optional (ex_rf G)) c b" Lid)
				(xm #"related (ex_mo G) a c ∧ related (optional (ex_rf G)) c b → ∃ z (related (ex_mo G) a z ∧ related (optional (ex_rf G)) z b)" (by exi hm c))
				(hf #"related (ex_fr G) a c ∧ related (optional (ex_rf G)) c b → related (ex_fr G) a c ∧ related (optional (ex_rf G)) c b" Lid)
				(xf #"related (ex_fr G) a c ∧ related (optional (ex_rf G)) c b → ∃ z (related (ex_fr G) a z ∧ related (optional (ex_rf G)) z b)" (by exi hf c))
				(by taut t1 t2 cm cf o xm xf)))
		(theorem F lr_eco_rf ((G class) (a b set)) #"related (ex_rf G) a b → related (imm_eco G) a b"
			(proof
				(t1 #"related (imm_eco G) a b ↔ related (union_class (ex_rf G) (compose (ex_mo G) (optional (ex_rf G)))) a b ∨ related (compose (ex_fr G) (optional (ex_rf G))) a b" related_union)
				(t2 #"related (union_class (ex_rf G) (compose (ex_mo G) (optional (ex_rf G)))) a b ↔ related (ex_rf G) a b ∨ related (compose (ex_mo G) (optional (ex_rf G))) a b" related_union)
				(by taut t1 t2)))
		(theorem F lr_back ((G class) (a b set)) #"raw_consistent G → related (imm_hb G) a b → ¬ related (imm_eco G) b a"
			(proof
				(i #"raw_consistent G → imm_consistent G" raw_consistent_imm)
				(c #"imm_consistent G → related (imm_hb G) a b → ¬ b = a ∧ ¬ related (imm_eco G) b a" imm_coherent_at)
				(by taut i c)))
		(theorem F lr_po_back ((G class) (a b set)) #"raw_consistent G → related (ex_po G) a b → ¬ related (imm_eco G) b a"
			(proof
				(p #"related (ex_po G) a b → related (imm_hb G) a b" imm_hb_po)
				(c #"raw_consistent G → related (imm_hb G) a b → ¬ related (imm_eco G) b a" lr_back)
				(by taut p c)))
		# The steps of `ppo`
		(theorem F lr_dep ((G class) (a b set))
			#"related (imm_deps G) a b → related (closure (union_class (imm_deps G) (imm_rfi G))) a b"
			(proof
				(u #"related (union_class (imm_deps G) (imm_rfi G)) a b ↔ related (imm_deps G) a b ∨ related (imm_rfi G) a b" related_union)
				(k #"related (union_class (imm_deps G) (imm_rfi G)) a b → related (closure (union_class (imm_deps G) (imm_rfi G))) a b" related_closure_base)
				(by taut u k)))
		(theorem F lr_dep_step ((G class) (a b c set))
			#"related (closure (union_class (imm_deps G) (imm_rfi G))) a b ∧ related (imm_deps G) b c → related (closure (union_class (imm_deps G) (imm_rfi G))) a c"
			(proof
				(u #"related (union_class (imm_deps G) (imm_rfi G)) b c ↔ related (imm_deps G) b c ∨ related (imm_rfi G) b c" related_union)
				(k #"related (closure (union_class (imm_deps G) (imm_rfi G))) a b ∧ related (union_class (imm_deps G) (imm_rfi G)) b c → related (closure (union_class (imm_deps G) (imm_rfi G))) a c" related_closure_step)
				(by taut u k)))
		(theorem F lr_rfi_step ((G class) (a b c set))
			#"related (closure (union_class (imm_deps G) (imm_rfi G))) a b ∧ (related (ex_rf G) b c ∧ related (ex_po G) b c) → related (closure (union_class (imm_deps G) (imm_rfi G))) a c"
			(proof
				(u #"related (union_class (imm_deps G) (imm_rfi G)) b c ↔ related (imm_deps G) b c ∨ related (imm_rfi G) b c" related_union)
				(i #"related (imm_rfi G) b c ↔ related (ex_rf G) b c ∧ related (ex_po G) b c" related_imm_internal)
				(k #"related (closure (union_class (imm_deps G) (imm_rfi G))) a b ∧ related (union_class (imm_deps G) (imm_rfi G)) b c → related (closure (union_class (imm_deps G) (imm_rfi G))) a c" related_closure_step)
				(by taut u i k)))
		# A path of dependencies from a read to a write that is read from is in `ar`
		(theorem F lr_ppo ((G class) (a b c set))
			#"ex_wf G → (a ∈ ex_R G ∧ related (closure (union_class (imm_deps G) (imm_rfi G))) a b) ∧ related (ex_rf G) b c → related (imm_ar G) a b"
			(proof
				(ra #"ex_wf G → related (ex_rf G) b c → (b ∈ ex_W G ∧ c ∈ ex_R G) ∧ (ex_loc G b = ex_loc G c ∧ ex_val G b = ex_val G c)" ex_rf_at)
				(p #"related (imm_ppo G) a b ↔ a ∈ ex_R G ∧ (related (closure (union_class (imm_deps G) (imm_rfi G))) a b ∧ b ∈ ex_W G)" related_imm_ppo)
				(s #"imm_ppo G ⊆ imm_ar G" imm_ppo_sub_ar)
				(r #"imm_ppo G ⊆ imm_ar G → related (imm_ppo G) a b → related (imm_ar G) a b" related_sub)
				(by taut ra p s r)))
		(theorem F lr_rfe ((G class) (a b set)) #"related (ex_rf G) a b ∧ ¬ related (ex_po G) a b → related (imm_ar G) a b"
			(proof
				(e #"related (imm_rfe G) a b ↔ related (ex_rf G) a b ∧ ¬ related (ex_po G) a b" related_imm_external)
				(s #"imm_rfe G ⊆ imm_ar G" imm_rfe_sub_ar)
				(r #"imm_rfe G ⊆ imm_ar G → related (imm_rfe G) a b → related (imm_ar G) a b" related_sub)
				(by taut e s r)))
		(theorem F lr_cycle2 ((G class) (a b set)) #"raw_consistent G → ¬ (related (imm_ar G) a b ∧ related (imm_ar G) b a)"
			(proof
				(i #"raw_consistent G → imm_consistent G" raw_consistent_imm)
				(n #"imm_consistent G → ¬ related (closure (imm_ar G)) a a" imm_ar_acyclic)
				(k1 #"related (imm_ar G) a b → related (closure (imm_ar G)) a b" related_closure_base)
				(k2 #"related (closure (imm_ar G)) a b ∧ related (imm_ar G) b a → related (closure (imm_ar G)) a a" related_closure_step)
				(by taut i n k1 k2)))
		(theorem F lr_cycle4 ((G class) (a b c d set))
			#"raw_consistent G → ¬ ((related (imm_ar G) a b ∧ related (imm_ar G) b c) ∧ (related (imm_ar G) c d ∧ related (imm_ar G) d a))"
			(proof
				(i #"raw_consistent G → imm_consistent G" raw_consistent_imm)
				(n #"imm_consistent G → ¬ related (closure (imm_ar G)) a a" imm_ar_acyclic)
				(k1 #"related (imm_ar G) a b → related (closure (imm_ar G)) a b" related_closure_base)
				(k2 #"related (closure (imm_ar G)) a b ∧ related (imm_ar G) b c → related (closure (imm_ar G)) a c" related_closure_step)
				(k3 #"related (closure (imm_ar G)) a c ∧ related (imm_ar G) c d → related (closure (imm_ar G)) a d" related_closure_step)
				(k4 #"related (closure (imm_ar G)) a d ∧ related (imm_ar G) d a → related (closure (imm_ar G)) a a" related_closure_step)
				(by taut i n k1 k2 k3 k4)))
		(theorem F lr_po4 ((G class) (a b c d set))
			#"ex_wf G → ¬ ((related (ex_po G) a b ∧ related (ex_po G) b c) ∧ (related (ex_po G) c d ∧ related (ex_po G) d a))"
			(proof
				(o #"ex_wf G → strict_order (ex_E G) (ex_po G)" ex_po_order)
				(t1 #"strict_order (ex_E G) (ex_po G) → related (ex_po G) a b ∧ related (ex_po G) b c → related (ex_po G) a c" strict_order_trans)
				(t2 #"strict_order (ex_E G) (ex_po G) → related (ex_po G) a c ∧ related (ex_po G) c d → related (ex_po G) a d" strict_order_trans)
				(t3 #"strict_order (ex_E G) (ex_po G) → related (ex_po G) a d ∧ related (ex_po G) d a → related (ex_po G) a a" strict_order_trans)
				(n #"strict_order (ex_E G) (ex_po G) → ¬ related (ex_po G) a a" strict_order_irrefl)
				(by taut o t1 t2 t3 n)))
		# Load buffering where 1 of the 2 `rf` is inside a thread: the path from `a` to `d` is 1 step of `ppo`
		(theorem F lr_lb_half ((G class) (a b c d set))
			#"raw_consistent G → ¬ (((a ∈ ex_R G ∧ related (imm_deps G) a b) ∧ (related (ex_rf G) b c ∧ related (ex_po G) b c)) ∧ (related (imm_deps G) c d ∧ (related (ex_rf G) d a ∧ ¬ related (ex_po G) d a)))"
			(proof
				(w #"raw_consistent G → imm_consistent G ∧ (imm_wf G ∧ ex_wf G)" lr_wf)
				(d1 #"related (imm_deps G) a b → related (closure (union_class (imm_deps G) (imm_rfi G))) a b" lr_dep)
				(s1 #"related (closure (union_class (imm_deps G) (imm_rfi G))) a b ∧ (related (ex_rf G) b c ∧ related (ex_po G) b c) → related (closure (union_class (imm_deps G) (imm_rfi G))) a c" lr_rfi_step)
				(d2 #"related (closure (union_class (imm_deps G) (imm_rfi G))) a c ∧ related (imm_deps G) c d → related (closure (union_class (imm_deps G) (imm_rfi G))) a d" lr_dep_step)
				(p #"ex_wf G → (a ∈ ex_R G ∧ related (closure (union_class (imm_deps G) (imm_rfi G))) a d) ∧ related (ex_rf G) d a → related (imm_ar G) a d" lr_ppo)
				(e #"related (ex_rf G) d a ∧ ¬ related (ex_po G) d a → related (imm_ar G) d a" lr_rfe)
				(cy #"raw_consistent G → ¬ (related (imm_ar G) a d ∧ related (imm_ar G) d a)" lr_cycle2)
				(by taut w d1 s1 d2 p e cy)))
		(theorem F lr_lb ((G class) (a b c d set))
			#"raw_consistent G → ¬ (((a ∈ ex_R G ∧ related (ex_po G) a b) ∧ related (imm_deps G) a b) ∧ related (ex_rf G) b c ∧ ((c ∈ ex_R G ∧ related (ex_po G) c d) ∧ related (imm_deps G) c d) ∧ related (ex_rf G) d a)"
			(proof
				(w #"raw_consistent G → imm_consistent G ∧ (imm_wf G ∧ ex_wf G)" lr_wf)
				(h1 #"raw_consistent G → ¬ (((a ∈ ex_R G ∧ related (imm_deps G) a b) ∧ (related (ex_rf G) b c ∧ related (ex_po G) b c)) ∧ (related (imm_deps G) c d ∧ (related (ex_rf G) d a ∧ ¬ related (ex_po G) d a)))" lr_lb_half)
				(h2 #"raw_consistent G → ¬ (((c ∈ ex_R G ∧ related (imm_deps G) c d) ∧ (related (ex_rf G) d a ∧ related (ex_po G) d a)) ∧ (related (imm_deps G) a b ∧ (related (ex_rf G) b c ∧ ¬ related (ex_po G) b c)))" lr_lb_half)
				(d1 #"related (imm_deps G) a b → related (closure (union_class (imm_deps G) (imm_rfi G))) a b" lr_dep)
				(d2 #"related (imm_deps G) c d → related (closure (union_class (imm_deps G) (imm_rfi G))) c d" lr_dep)
				(p1 #"ex_wf G → (a ∈ ex_R G ∧ related (closure (union_class (imm_deps G) (imm_rfi G))) a b) ∧ related (ex_rf G) b c → related (imm_ar G) a b" lr_ppo)
				(p2 #"ex_wf G → (c ∈ ex_R G ∧ related (closure (union_class (imm_deps G) (imm_rfi G))) c d) ∧ related (ex_rf G) d a → related (imm_ar G) c d" lr_ppo)
				(e1 #"related (ex_rf G) b c ∧ ¬ related (ex_po G) b c → related (imm_ar G) b c" lr_rfe)
				(e2 #"related (ex_rf G) d a ∧ ¬ related (ex_po G) d a → related (imm_ar G) d a" lr_rfe)
				(c4 #"raw_consistent G → ¬ ((related (imm_ar G) a b ∧ related (imm_ar G) b c) ∧ (related (imm_ar G) c d ∧ related (imm_ar G) d a))" lr_cycle4)
				(o4 #"ex_wf G → ¬ ((related (ex_po G) a b ∧ related (ex_po G) b c) ∧ (related (ex_po G) c d ∧ related (ex_po G) d a))" lr_po4)
				(by taut w h1 h2 d1 d2 p1 p2 e1 e2 c4 o4)))
		# `data`, `ctrl` and `addr` are in `deps`
		(theorem F lr_deps ((G class) (a b set))
			#"related (imm_data G) a b ∨ related (imm_ctrl G) a b ∨ related (imm_addr G) a b → related (imm_deps G) a b"
			(proof
				(u1 #"related (imm_deps G) a b ↔ related (union_class (union_class (union_class (imm_data G) (imm_ctrl G)) (compose (imm_addr G) (optional (ex_po G)))) (imm_casdep G)) a b ∨ related (compose (identity_on (ex_Rex G)) (ex_po G)) a b" related_union)
				(u2 #"related (union_class (union_class (union_class (imm_data G) (imm_ctrl G)) (compose (imm_addr G) (optional (ex_po G)))) (imm_casdep G)) a b ↔ related (union_class (union_class (imm_data G) (imm_ctrl G)) (compose (imm_addr G) (optional (ex_po G)))) a b ∨ related (imm_casdep G) a b" related_union)
				(u3 #"related (union_class (union_class (imm_data G) (imm_ctrl G)) (compose (imm_addr G) (optional (ex_po G)))) a b ↔ related (union_class (imm_data G) (imm_ctrl G)) a b ∨ related (compose (imm_addr G) (optional (ex_po G))) a b" related_union)
				(u4 #"related (union_class (imm_data G) (imm_ctrl G)) a b ↔ related (imm_data G) a b ∨ related (imm_ctrl G) a b" related_union)
				(c #"related (compose (imm_addr G) (optional (ex_po G))) a b ↔ ∃ z (related (imm_addr G) a z ∧ related (optional (ex_po G)) z b)" (!! related_compose z))
				(o #"related (optional (ex_po G)) b b ↔ b = b ∨ related (ex_po G) b b" related_optional)
				(q #"b = b" mEqId)
				(h #"related (imm_addr G) a b ∧ related (optional (ex_po G)) b b → related (imm_addr G) a b ∧ related (optional (ex_po G)) b b" Lid)
				(e #"related (imm_addr G) a b ∧ related (optional (ex_po G)) b b → ∃ z (related (imm_addr G) a z ∧ related (optional (ex_po G)) z b)" (by exi h b))
				(by taut u1 u2 u3 u4 c o q e)))
		(theorem F pub lb_data_forbidden ((G class) (a b c d set))
			#"raw_consistent G → ¬ (related (imm_data G) a b ∧ related (ex_rf G) b c ∧ related (imm_data G) c d ∧ related (ex_rf G) d a)"
			(proof
				(w #"raw_consistent G → imm_consistent G ∧ (imm_wf G ∧ ex_wf G)" lr_wf)
				(ta #"imm_wf G → related (imm_data G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_W G)" imm_data_at)
				(tc #"imm_wf G → related (imm_data G) c d → c ∈ ex_R G ∧ (related (ex_po G) c d ∧ d ∈ ex_W G)" imm_data_at)
				(pa #"related (imm_data G) a b ∨ related (imm_ctrl G) a b ∨ related (imm_addr G) a b → related (imm_deps G) a b" lr_deps)
				(pc #"related (imm_data G) c d ∨ related (imm_ctrl G) c d ∨ related (imm_addr G) c d → related (imm_deps G) c d" lr_deps)
				(l #"raw_consistent G → ¬ (((a ∈ ex_R G ∧ related (ex_po G) a b) ∧ related (imm_deps G) a b) ∧ related (ex_rf G) b c ∧ ((c ∈ ex_R G ∧ related (ex_po G) c d) ∧ related (imm_deps G) c d) ∧ related (ex_rf G) d a)" lr_lb)
				(by taut w ta tc pa pc l)))
		(theorem F pub lb_addr_forbidden ((G class) (a b c d set))
			#"raw_consistent G → ¬ (related (imm_addr G) a b ∧ related (ex_rf G) b c ∧ related (imm_addr G) c d ∧ related (ex_rf G) d a)"
			(proof
				(w #"raw_consistent G → imm_consistent G ∧ (imm_wf G ∧ ex_wf G)" lr_wf)
				(ta #"imm_wf G → related (imm_addr G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_access G)" imm_addr_at)
				(tc #"imm_wf G → related (imm_addr G) c d → c ∈ ex_R G ∧ (related (ex_po G) c d ∧ d ∈ ex_access G)" imm_addr_at)
				(pa #"related (imm_data G) a b ∨ related (imm_ctrl G) a b ∨ related (imm_addr G) a b → related (imm_deps G) a b" lr_deps)
				(pc #"related (imm_data G) c d ∨ related (imm_ctrl G) c d ∨ related (imm_addr G) c d → related (imm_deps G) c d" lr_deps)
				(l #"raw_consistent G → ¬ (((a ∈ ex_R G ∧ related (ex_po G) a b) ∧ related (imm_deps G) a b) ∧ related (ex_rf G) b c ∧ ((c ∈ ex_R G ∧ related (ex_po G) c d) ∧ related (imm_deps G) c d) ∧ related (ex_rf G) d a)" lr_lb)
				(by taut w ta tc pa pc l)))
		(theorem F pub lb_ctrl_forbidden ((G class) (a b c d set))
			#"raw_consistent G → ¬ (related (imm_ctrl G) a b ∧ related (ex_rf G) b c ∧ related (imm_ctrl G) c d ∧ related (ex_rf G) d a)"
			(proof
				(w #"raw_consistent G → imm_consistent G ∧ (imm_wf G ∧ ex_wf G)" lr_wf)
				(ta #"imm_wf G → related (imm_ctrl G) a b → a ∈ ex_R G ∧ related (ex_po G) a b" imm_ctrl_at)
				(tc #"imm_wf G → related (imm_ctrl G) c d → c ∈ ex_R G ∧ related (ex_po G) c d" imm_ctrl_at)
				(pa #"related (imm_data G) a b ∨ related (imm_ctrl G) a b ∨ related (imm_addr G) a b → related (imm_deps G) a b" lr_deps)
				(pc #"related (imm_data G) c d ∨ related (imm_ctrl G) c d ∨ related (imm_addr G) c d → related (imm_deps G) c d" lr_deps)
				(l #"raw_consistent G → ¬ (((a ∈ ex_R G ∧ related (ex_po G) a b) ∧ related (imm_deps G) a b) ∧ related (ex_rf G) b c ∧ ((c ∈ ex_R G ∧ related (ex_po G) c d) ∧ related (imm_deps G) c d) ∧ related (ex_rf G) d a)" lr_lb)
				(by taut w ta tc pa pc l)))
		(theorem F lr_bob ((G class) (a b set)) #"related (ex_po G) a b ∧ b ∈ imm_Wrel G → related (imm_ar G) a b"
			(proof
				(bb #"related (imm_bob G) a b ↔ (related (ex_po G) a b ∧ b ∈ imm_Wrel G) ∨ (a ∈ imm_Racq G ∧ related (ex_po G) a b) ∨ (related (ex_po G) a b ∧ b ∈ ex_F G) ∨ (a ∈ ex_F G ∧ related (ex_po G) a b) ∨ (a ∈ imm_Wrel G ∧ (related (ex_po_loc G) a b ∧ b ∈ ex_W G))" related_imm_bob)
				(s #"imm_bob G ⊆ imm_ar G" imm_bob_sub_ar)
				(r #"imm_bob G ⊆ imm_ar G → related (imm_bob G) a b → related (imm_ar G) a b" related_sub)
				(by taut bb s r)))
		(theorem F pub lb_rel_forbidden ((G class) (a b c d set))
			#"raw_consistent G → ¬ ((related (ex_po G) a b ∧ b ∈ imm_Wrel G) ∧ related (ex_rf G) b c ∧ (related (ex_po G) c d ∧ d ∈ imm_Wrel G) ∧ related (ex_rf G) d a)"
			(proof
				(w #"raw_consistent G → imm_consistent G ∧ (imm_wf G ∧ ex_wf G)" lr_wf)
				(o #"ex_wf G → strict_order (ex_E G) (ex_po G)" ex_po_order)
				(t1 #"strict_order (ex_E G) (ex_po G) → related (ex_po G) a b ∧ related (ex_po G) b c → related (ex_po G) a c" strict_order_trans)
				(t2 #"strict_order (ex_E G) (ex_po G) → related (ex_po G) a c ∧ related (ex_po G) c d → related (ex_po G) a d" strict_order_trans)
				(t3 #"strict_order (ex_E G) (ex_po G) → related (ex_po G) c d ∧ related (ex_po G) d a → related (ex_po G) c a" strict_order_trans)
				(t4 #"strict_order (ex_E G) (ex_po G) → related (ex_po G) c a ∧ related (ex_po G) a b → related (ex_po G) c b" strict_order_trans)
				(b1 #"related (ex_po G) a b ∧ b ∈ imm_Wrel G → related (imm_ar G) a b" lr_bob)
				(b2 #"related (ex_po G) c d ∧ d ∈ imm_Wrel G → related (imm_ar G) c d" lr_bob)
				(b3 #"related (ex_po G) a d ∧ d ∈ imm_Wrel G → related (imm_ar G) a d" lr_bob)
				(b4 #"related (ex_po G) c b ∧ b ∈ imm_Wrel G → related (imm_ar G) c b" lr_bob)
				(e1 #"related (ex_rf G) b c ∧ ¬ related (ex_po G) b c → related (imm_ar G) b c" lr_rfe)
				(e2 #"related (ex_rf G) d a ∧ ¬ related (ex_po G) d a → related (imm_ar G) d a" lr_rfe)
				(c4 #"raw_consistent G → ¬ ((related (imm_ar G) a b ∧ related (imm_ar G) b c) ∧ (related (imm_ar G) c d ∧ related (imm_ar G) d a))" lr_cycle4)
				(c2 #"raw_consistent G → ¬ (related (imm_ar G) a d ∧ related (imm_ar G) d a)" lr_cycle2)
				(c3 #"raw_consistent G → ¬ (related (imm_ar G) c b ∧ related (imm_ar G) b c)" lr_cycle2)
				(o4 #"ex_wf G → ¬ ((related (ex_po G) a b ∧ related (ex_po G) b c) ∧ (related (ex_po G) c d ∧ related (ex_po G) d a))" lr_po4)
				(k1 #"raw_consistent G → related (ex_po G) a b ∧ related (ex_po G) c d → (related (ex_po G) b c → related (ex_po G) a d) ∧ (related (ex_po G) d a → related (ex_po G) c b)" (by taut w o t1 t2 t3 t4))
				(by taut w k1 b1 b2 b3 b4 e1 e2 c4 c2 c3 o4)))
		(theorem F pub co_ww_forbidden ((G class) (a b set)) #"raw_consistent G → ¬ (related (ex_po G) a b ∧ related (ex_mo G) b a)"
			(proof
				(c #"raw_consistent G → related (ex_po G) a b → ¬ related (imm_eco G) b a" lr_po_back)
				(q #"a = a" mEqId)
				(e #"(related (ex_mo G) b a ∨ related (ex_fr G) b a) ∧ (a = a ∨ related (ex_rf G) a a) → related (imm_eco G) b a" lr_eco)
				(by taut c q e)))
		(theorem F pub co_wr_forbidden ((G class) (a b v set))
			#"raw_consistent G → ¬ (related (ex_po G) a b ∧ related (ex_rf G) v b ∧ related (ex_mo G) v a)"
			(proof
				(c #"raw_consistent G → related (ex_po G) a b → ¬ related (imm_eco G) b a" lr_po_back)
				(f #"related (ex_rf G) v b ∧ related (ex_mo G) v a → related (ex_fr G) b a" lr_fr)
				(q #"a = a" mEqId)
				(e #"(related (ex_mo G) b a ∨ related (ex_fr G) b a) ∧ (a = a ∨ related (ex_rf G) a a) → related (imm_eco G) b a" lr_eco)
				(by taut c f q e)))
		(theorem F pub co_rw_forbidden ((G class) (a b v set))
			#"raw_consistent G → ¬ (related (ex_po G) a b ∧ related (ex_rf G) v a ∧ (v = b ∨ related (ex_mo G) b v))"
			(proof
				(c #"raw_consistent G → related (ex_po G) a b → ¬ related (imm_eco G) b a" lr_po_back)
				(g #"v = b → (related (ex_rf G) v a ↔ related (ex_rf G) b a)" (by congr))
				(r #"related (ex_rf G) b a → related (imm_eco G) b a" lr_eco_rf)
				(e #"(related (ex_mo G) b v ∨ related (ex_fr G) b v) ∧ (v = a ∨ related (ex_rf G) v a) → related (imm_eco G) b a" lr_eco)
				(by taut c g r e)))
		(theorem F pub co_rr_forbidden ((G class) (a b v w set))
			#"raw_consistent G → ¬ (related (ex_po G) a b ∧ related (ex_rf G) w a ∧ related (ex_rf G) v b ∧ related (ex_mo G) v w)"
			(proof
				(c #"raw_consistent G → related (ex_po G) a b → ¬ related (imm_eco G) b a" lr_po_back)
				(f #"related (ex_rf G) v b ∧ related (ex_mo G) v w → related (ex_fr G) b w" lr_fr)
				(e #"(related (ex_mo G) b w ∨ related (ex_fr G) b w) ∧ (w = a ∨ related (ex_rf G) w a) → related (imm_eco G) b a" lr_eco)
				(by taut c f e)))
		# A release write synchronizes with an acquire read of it: all optional parts of `sw` are the identity
		(theorem F lr_release ((G class) (b set)) #"b ∈ imm_Wrel G → related (imm_release G) b b"
			(proof
				(t #"related (imm_release G) b b ↔ ∃ z (related (union_class (identity_on (imm_Wrel G)) (compose (identity_on (imm_Frel G)) (ex_po G))) b z ∧ related (imm_rs G) z b)" (!! related_compose z))
				(h #"related (union_class (identity_on (imm_Wrel G)) (compose (identity_on (imm_Frel G)) (ex_po G))) b b ∧ related (imm_rs G) b b → related (union_class (identity_on (imm_Wrel G)) (compose (identity_on (imm_Frel G)) (ex_po G))) b b ∧ related (imm_rs G) b b" Lid)
				(e #"related (union_class (identity_on (imm_Wrel G)) (compose (identity_on (imm_Frel G)) (ex_po G))) b b ∧ related (imm_rs G) b b → ∃ z (related (union_class (identity_on (imm_Wrel G)) (compose (identity_on (imm_Frel G)) (ex_po G))) b z ∧ related (imm_rs G) z b)" (by exi h b))
				(u #"related (union_class (identity_on (imm_Wrel G)) (compose (identity_on (imm_Frel G)) (ex_po G))) b b ↔ related (identity_on (imm_Wrel G)) b b ∨ related (compose (identity_on (imm_Frel G)) (ex_po G)) b b" related_union)
				(i #"related (identity_on (imm_Wrel G)) b b ↔ b ∈ imm_Wrel G ∧ b = b" related_identity_on)
				(q #"b = b" mEqId)
				(m #"b ∈ imm_Wrel G ↔ b ∈ ex_W G ∧ at_least_rel (ex_ord G b)" in_imm_Wrel)
				(r #"related (imm_rs G) b b ↔ related (compose (identity_on (ex_W G)) (compose (ex_po_loc G) (identity_on (ex_W G)))) b b ∨ related (compose (identity_on (ex_W G)) (star (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))))) b b" related_union)
				(r1 #"related (compose (identity_on (ex_W G)) (star (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))))) b b ↔ b ∈ ex_W G ∧ related (star (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G)))) b b" related_identity_compose)
				(r2 #"related (star (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G)))) b b ↔ reaches (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) b b" related_star)
				(r3 #"reaches (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) b b" reaches_refl)
				(by taut t e u i q m r r1 r2 r3)))
		(theorem F lr_mid ((G class) (u r set))
			#"related (ex_rf G) u r → related (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) u r"
			(proof
				(t #"related (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) u r ↔ related (imm_rfi G) u r ∨ related (compose (optional (ex_po_loc G)) (imm_rfe G)) u r" related_union)
				(ti #"related (imm_rfi G) u r ↔ related (ex_rf G) u r ∧ related (ex_po G) u r" related_imm_internal)
				(te #"related (imm_rfe G) u r ↔ related (ex_rf G) u r ∧ ¬ related (ex_po G) u r" related_imm_external)
				(c #"related (compose (optional (ex_po_loc G)) (imm_rfe G)) u r ↔ ∃ z (related (optional (ex_po_loc G)) u z ∧ related (imm_rfe G) z r)" (!! related_compose z))
				(o #"related (optional (ex_po_loc G)) u u ↔ u = u ∨ related (ex_po_loc G) u u" related_optional)
				(q #"u = u" mEqId)
				(h #"related (optional (ex_po_loc G)) u u ∧ related (imm_rfe G) u r → related (optional (ex_po_loc G)) u u ∧ related (imm_rfe G) u r" Lid)
				(e #"related (optional (ex_po_loc G)) u u ∧ related (imm_rfe G) u r → ∃ z (related (optional (ex_po_loc G)) u z ∧ related (imm_rfe G) z r)" (by exi h u))
				(by taut t ti te c o q e)))
		(theorem F lr_sw ((G class) (b c set)) #"b ∈ imm_Wrel G ∧ related (ex_rf G) b c ∧ c ∈ imm_Racq G → related (imm_sw G) b c"
			(proof
				(l #"b ∈ imm_Wrel G → related (imm_release G) b b" lr_release)
				(m #"related (ex_rf G) b c → related (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) b c" lr_mid)
				(n #"related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) c c ↔ related (identity_on (imm_Racq G)) c c ∨ related (compose (ex_po G) (identity_on (imm_Facq G))) c c" related_union)
				(i #"related (identity_on (imm_Racq G)) c c ↔ c ∈ imm_Racq G ∧ c = c" related_identity_on)
				(q #"c = c" mEqId)
				(t2 #"related (compose (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G))))) b c ↔ ∃ z (related (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) b z ∧ related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) z c)" (!! related_compose z))
				(h2 #"related (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) b c ∧ related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) c c → related (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) b c ∧ related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) c c" Lid)
				(e2 #"related (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) b c ∧ related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) c c → ∃ z (related (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) b z ∧ related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) z c)" (by exi h2 c))
				(t1 #"related (imm_sw G) b c ↔ ∃ z (related (imm_release G) b z ∧ related (compose (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G))))) z c)" (!! related_compose z))
				(h1 #"related (imm_release G) b b ∧ related (compose (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G))))) b c → related (imm_release G) b b ∧ related (compose (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G))))) b c" Lid)
				(e1 #"related (imm_release G) b b ∧ related (compose (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G))))) b c → ∃ z (related (imm_release G) b z ∧ related (compose (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G))))) z c)" (by exi h1 b))
				(by taut l m n i q t2 e2 t1 e1)))
		(theorem F pub mp_forbidden ((G class) (a b c d v set))
			#"raw_consistent G → ¬ ((related (ex_po G) a b ∧ b ∈ imm_Wrel G) ∧ (related (ex_rf G) b c ∧ c ∈ imm_Racq G) ∧ related (ex_po G) c d ∧ (related (ex_rf G) v d ∧ related (ex_mo G) v a))"
			(proof
				(s #"b ∈ imm_Wrel G ∧ related (ex_rf G) b c ∧ c ∈ imm_Racq G → related (imm_sw G) b c" lr_sw)
				(sh #"imm_sw G ⊆ imm_hb G" imm_sw_sub_hb)
				(sr #"imm_sw G ⊆ imm_hb G → related (imm_sw G) b c → related (imm_hb G) b c" related_sub)
				(p1 #"related (ex_po G) a b → related (imm_hb G) a b" imm_hb_po)
				(p2 #"related (ex_po G) c d → related (imm_hb G) c d" imm_hb_po)
				(t1 #"related (imm_hb G) a b ∧ related (imm_hb G) b c → related (imm_hb G) a c" imm_hb_trans)
				(t2 #"related (imm_hb G) a c ∧ related (imm_hb G) c d → related (imm_hb G) a d" imm_hb_trans)
				(k #"raw_consistent G → related (imm_hb G) a d → ¬ related (imm_eco G) d a" lr_back)
				(f #"related (ex_rf G) v d ∧ related (ex_mo G) v a → related (ex_fr G) d a" lr_fr)
				(q #"a = a" mEqId)
				(e #"(related (ex_mo G) d a ∨ related (ex_fr G) d a) ∧ (a = a ∨ related (ex_rf G) a a) → related (imm_eco G) d a" lr_eco)
				(by taut s sh sr p1 p2 t1 t2 k f q e)))
		# `psc` from an `sc` fence to another: `hb`, a step of `fr`, `hb`
		(theorem F lr_psc ((G class) (f c b g v set))
			#"(f ∈ imm_Fsc G ∧ related (ex_po G) f c) ∧ (related (ex_rf G) v c ∧ related (ex_mo G) v b) ∧ (related (ex_po G) b g ∧ g ∈ imm_Fsc G) → related (imm_ar G) f g"
			(proof
				(hf #"related (ex_po G) f c → related (imm_hb G) f c" imm_hb_po)
				(hg #"related (ex_po G) b g → related (imm_hb G) b g" imm_hb_po)
				(r #"related (ex_rf G) v c ∧ related (ex_mo G) v b → related (ex_fr G) c b" lr_fr)
				(q #"b = b" mEqId)
				(e #"(related (ex_mo G) c b ∨ related (ex_fr G) c b) ∧ (b = b ∨ related (ex_rf G) b b) → related (imm_eco G) c b" lr_eco)
				(p1 #"related (imm_psc G) f g ↔ f ∈ imm_Fsc G ∧ related (compose (imm_hb G) (compose (imm_eco G) (compose (imm_hb G) (identity_on (imm_Fsc G))))) f g" related_identity_compose)
				(p2 #"related (compose (imm_hb G) (compose (imm_eco G) (compose (imm_hb G) (identity_on (imm_Fsc G))))) f g ↔ ∃ z (related (imm_hb G) f z ∧ related (compose (imm_eco G) (compose (imm_hb G) (identity_on (imm_Fsc G)))) z g)" (!! related_compose z))
				(h2 #"related (imm_hb G) f c ∧ related (compose (imm_eco G) (compose (imm_hb G) (identity_on (imm_Fsc G)))) c g → related (imm_hb G) f c ∧ related (compose (imm_eco G) (compose (imm_hb G) (identity_on (imm_Fsc G)))) c g" Lid)
				(e2 #"related (imm_hb G) f c ∧ related (compose (imm_eco G) (compose (imm_hb G) (identity_on (imm_Fsc G)))) c g → ∃ z (related (imm_hb G) f z ∧ related (compose (imm_eco G) (compose (imm_hb G) (identity_on (imm_Fsc G)))) z g)" (by exi h2 c))
				(p3 #"related (compose (imm_eco G) (compose (imm_hb G) (identity_on (imm_Fsc G)))) c g ↔ ∃ z (related (imm_eco G) c z ∧ related (compose (imm_hb G) (identity_on (imm_Fsc G))) z g)" (!! related_compose z))
				(h3 #"related (imm_eco G) c b ∧ related (compose (imm_hb G) (identity_on (imm_Fsc G))) b g → related (imm_eco G) c b ∧ related (compose (imm_hb G) (identity_on (imm_Fsc G))) b g" Lid)
				(e3 #"related (imm_eco G) c b ∧ related (compose (imm_hb G) (identity_on (imm_Fsc G))) b g → ∃ z (related (imm_eco G) c z ∧ related (compose (imm_hb G) (identity_on (imm_Fsc G))) z g)" (by exi h3 b))
				(p4 #"related (compose (imm_hb G) (identity_on (imm_Fsc G))) b g ↔ related (imm_hb G) b g ∧ g ∈ imm_Fsc G" related_compose_identity)
				(s #"imm_psc G ⊆ imm_ar G" imm_psc_sub_ar)
				(sr #"imm_psc G ⊆ imm_ar G → related (imm_psc G) f g → related (imm_ar G) f g" related_sub)
				(by taut hf hg r q e p1 p2 e2 p3 e3 p4 s sr)))
		(theorem F pub sb_sc_forbidden ((G class) (a f c b g d v u set))
			#"raw_consistent G → ¬ (((related (ex_po G) a f ∧ related (ex_po G) f c) ∧ f ∈ imm_Fsc G) ∧ ((related (ex_po G) b g ∧ related (ex_po G) g d) ∧ g ∈ imm_Fsc G) ∧ (related (ex_rf G) v c ∧ related (ex_mo G) v b) ∧ (related (ex_rf G) u d ∧ related (ex_mo G) u a))"
			(proof
				(p1 #"(f ∈ imm_Fsc G ∧ related (ex_po G) f c) ∧ (related (ex_rf G) v c ∧ related (ex_mo G) v b) ∧ (related (ex_po G) b g ∧ g ∈ imm_Fsc G) → related (imm_ar G) f g" lr_psc)
				(p2 #"(g ∈ imm_Fsc G ∧ related (ex_po G) g d) ∧ (related (ex_rf G) u d ∧ related (ex_mo G) u a) ∧ (related (ex_po G) a f ∧ f ∈ imm_Fsc G) → related (imm_ar G) g f" lr_psc)
				(cy #"raw_consistent G → ¬ (related (imm_ar G) f g ∧ related (imm_ar G) g f)" lr_cycle2)
				(by taut p1 p2 cy)))
		# The read of an update reads from a write before the write of the update in `mo`
		(theorem F lr_rmw_mo ((G class) (a b v set))
			#"raw_consistent G → related (ex_rmw G) a b ∧ related (ex_rf G) v a → related (ex_mo G) v b ∧ (ex_loc G v = ex_loc G b ∧ b ∈ ex_W G)"
			(proof
				(w #"raw_consistent G → imm_consistent G ∧ (imm_wf G ∧ ex_wf G)" lr_wf)
				(m #"ex_wf G → related (ex_rmw G) a b → (a ∈ ex_Rex G ∧ b ∈ ex_Wex G) ∧ (related (immediate (ex_po G)) a b ∧ ex_loc G a = ex_loc G b)" ex_rmw_at)
				(is #"immediate (ex_po G) ⊆ ex_po G" immediate_sub)
				(ir #"immediate (ex_po G) ⊆ ex_po G → related (immediate (ex_po G)) a b → related (ex_po G) a b" related_sub)
				(x #"b ∈ ex_Wex G ↔ b ∈ ex_W G ∧ ex_excl G b = excl_yes" in_ex_Wex)
				(ra #"ex_wf G → related (ex_rf G) v a → (v ∈ ex_W G ∧ a ∈ ex_R G) ∧ (ex_loc G v = ex_loc G a ∧ ex_val G v = ex_val G a)" ex_rf_at)
				(l #"ex_loc G v = ex_loc G a → ex_loc G a = ex_loc G b → ex_loc G v = ex_loc G b" Teqtr)
				(t #"ex_wf G → v ∈ ex_W G ∧ b ∈ ex_W G ∧ ex_loc G v = ex_loc G b ∧ ¬ v = b → related (ex_mo G) v b ∨ related (ex_mo G) b v" ex_mo_total)
				(c #"raw_consistent G → related (ex_po G) a b → ¬ related (imm_eco G) b a" lr_po_back)
				(g #"v = b → (related (ex_rf G) v a ↔ related (ex_rf G) b a)" (by congr))
				(r #"related (ex_rf G) b a → related (imm_eco G) b a" lr_eco_rf)
				(e #"(related (ex_mo G) b v ∨ related (ex_fr G) b v) ∧ (v = a ∨ related (ex_rf G) v a) → related (imm_eco G) b a" lr_eco)
				(by taut w m is ir x ra l t c g r e)))
		(theorem F pub rmw_twice_forbidden ((G class) (a b c d v set))
			#"raw_consistent G → ¬ ((related (ex_rmw G) a b ∧ related (ex_rmw G) c d ∧ ¬ b = d) ∧ (related (ex_rf G) v a ∧ related (ex_rf G) v c))"
			(proof
				(w #"raw_consistent G → imm_consistent G ∧ (imm_wf G ∧ ex_wf G)" lr_wf)
				(m1 #"raw_consistent G → related (ex_rmw G) a b ∧ related (ex_rf G) v a → related (ex_mo G) v b ∧ (ex_loc G v = ex_loc G b ∧ b ∈ ex_W G)" lr_rmw_mo)
				(m2 #"raw_consistent G → related (ex_rmw G) c d ∧ related (ex_rf G) v c → related (ex_mo G) v d ∧ (ex_loc G v = ex_loc G d ∧ d ∈ ex_W G)" lr_rmw_mo)
				(l #"ex_loc G v = ex_loc G b → ex_loc G v = ex_loc G d → ex_loc G b = ex_loc G d" Teqtr3)
				(t #"ex_wf G → b ∈ ex_W G ∧ d ∈ ex_W G ∧ ex_loc G b = ex_loc G d ∧ ¬ b = d → related (ex_mo G) b d ∨ related (ex_mo G) d b" ex_mo_total)
				(f1 #"related (ex_rf G) v c ∧ related (ex_mo G) v b → related (ex_fr G) c b" lr_fr)
				(f2 #"related (ex_rf G) v a ∧ related (ex_mo G) v d → related (ex_fr G) a d" lr_fr)
				(o #"imm_consistent G → object_atomic G" imm_atomic_object)
				(a1 #"object_atomic G → related (ex_rmw G) c d → ¬ (related (ex_fr G) c b ∧ related (ex_mo G) b d)" atomic_at)
				(a2 #"object_atomic G → related (ex_rmw G) a b → ¬ (related (ex_fr G) a d ∧ related (ex_mo G) d b)" atomic_at)
				(by taut w m1 m2 l t f1 f2 o a1 a2)))
		(theorem F pub publish_forbidden ((G class) (a b c d v set))
			#"raw_consistent G → ¬ ((related (ex_po G) a b ∧ b ∈ imm_Wrel G) ∧ (related (ex_rf G) b c ∧ ¬ related (ex_po G) b c) ∧ related (imm_addr G) c d ∧ (related (ex_rf G) v d ∧ related (ex_mo G) v a))"
			(proof
				(w #"raw_consistent G → imm_consistent G ∧ (imm_wf G ∧ ex_wf G)" lr_wf)
				(p #"raw_consistent G → raw_publication G" raw_consistent_publication)
				(k #"raw_publication G → a ∈ ex_W G ∧ (related (ex_po G) a b ∧ b ∈ raw_barrier G) → reaches (union_class (imm_ar G) (imm_addr G)) b d → ¬ related (ex_eco G) d a" raw_publication_at)
				(o #"ex_wf G → strict_order (ex_W G) (ex_mo G)" ex_mo_order)
				(on #"strict_order (ex_W G) (ex_mo G) → related (ex_mo G) v a → v ∈ ex_W G ∧ a ∈ ex_W G" strict_order_on)
				(bb #"b ∈ raw_barrier G ↔ b ∈ imm_Wrel G ∨ b ∈ imm_Frel G" in_raw_barrier)
				(e #"related (ex_rf G) b c ∧ ¬ related (ex_po G) b c → related (imm_ar G) b c" lr_rfe)
				(u1 #"related (union_class (imm_ar G) (imm_addr G)) b c ↔ related (imm_ar G) b c ∨ related (imm_addr G) b c" related_union)
				(u2 #"related (union_class (imm_ar G) (imm_addr G)) c d ↔ related (imm_ar G) c d ∨ related (imm_addr G) c d" related_union)
				(r0 #"reaches (union_class (imm_ar G) (imm_addr G)) b b" reaches_refl)
				(r1 #"reaches (union_class (imm_ar G) (imm_addr G)) b b ∧ related (union_class (imm_ar G) (imm_addr G)) b c → reaches (union_class (imm_ar G) (imm_addr G)) b c" reaches_step)
				(r2 #"reaches (union_class (imm_ar G) (imm_addr G)) b c ∧ related (union_class (imm_ar G) (imm_addr G)) c d → reaches (union_class (imm_ar G) (imm_addr G)) b d" reaches_step)
				(f #"related (ex_rf G) v d ∧ related (ex_mo G) v a → related (ex_fr G) d a" lr_fr)
				(ef #"related (ex_fr G) d a → related (ex_eco G) d a" ex_eco_fr)
				(by taut w p k o on bb e u1 u2 r0 r1 r2 f ef)))))
