(define-library (model memory raw paths)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model memory raw ppo) F) model/memory/raw/ppo:)
		(prefix (only (model memory raw raw) F) model/memory/raw/raw:))
	(export F)
	(begin
		(define F (unit "model/memory/raw/paths"))
		(import-unit F model/memory/raw/ppo:F)
		(import-unit F model/memory/raw/raw:F)
		(theorem F pa_trans ((G class) (a b c set)) #"imm_wf G → related (ex_po G) a b ∧ related (ex_po G) b c → related (ex_po G) a c"
			(proof
				(we #"imm_wf G → ex_wf G" imm_wf_ex)
				(so #"ex_wf G → strict_order (ex_E G) (ex_po G)" ex_po_order)
				(tr #"strict_order (ex_E G) (ex_po G) → related (ex_po G) a b ∧ related (ex_po G) b c → related (ex_po G) a c" strict_order_trans)
				(by taut we so tr)))
		# The parts of `ar` that the proofs here make
		(theorem F pa_bob_ar ((G class) (a b set)) #"related (imm_bob G) a b → related (imm_ar G) a b"
			(proof
				(sb #"imm_bob G ⊆ imm_ar G" imm_bob_sub_ar)
				(rs #"imm_bob G ⊆ imm_ar G → related (imm_bob G) a b → related (imm_ar G) a b" related_sub)
				(by taut sb rs)))
		(theorem F pa_fence_ar ((G class) (a b set)) #"related (ex_po G) a b ∧ b ∈ ex_F G → related (imm_ar G) a b"
			(proof
				(rb #"related (imm_bob G) a b ↔ (related (ex_po G) a b ∧ b ∈ imm_Wrel G) ∨ (a ∈ imm_Racq G ∧ related (ex_po G) a b) ∨ (related (ex_po G) a b ∧ b ∈ ex_F G) ∨ (a ∈ ex_F G ∧ related (ex_po G) a b) ∨ (a ∈ imm_Wrel G ∧ (related (ex_po_loc G) a b ∧ b ∈ ex_W G))" related_imm_bob)
				(ba #"related (imm_bob G) a b → related (imm_ar G) a b" pa_bob_ar)
				(by taut rb ba)))
		(theorem F pa_dep_ar ((G class) (a b set)) #"a ∈ ex_R G ∧ (related (imm_deps G) a b ∧ b ∈ ex_W G) → related (imm_ar G) a b"
			(proof
				(un #"related (union_class (imm_deps G) (imm_rfi G)) a b ↔ related (imm_deps G) a b ∨ related (imm_rfi G) a b" related_union)
				(cb #"related (union_class (imm_deps G) (imm_rfi G)) a b → related (closure (union_class (imm_deps G) (imm_rfi G))) a b" related_closure_base)
				(rp #"related (imm_ppo G) a b ↔ a ∈ ex_R G ∧ (related (closure (union_class (imm_deps G) (imm_rfi G))) a b ∧ b ∈ ex_W G)" related_imm_ppo)
				(sp #"imm_ppo G ⊆ imm_ar G" imm_ppo_sub_ar)
				(rs #"imm_ppo G ⊆ imm_ar G → related (imm_ppo G) a b → related (imm_ar G) a b" related_sub)
				(by taut un cb rp sp rs)))
		(theorem F pa_ar_parts ((G class) (a b set))
			#"related (imm_ar G) a b → (related (imm_rfe G) a b ∨ related (imm_bob G) a b ∨ related (imm_ppo G) a b) ∨ (related (imm_detour G) a b ∨ related (imm_psc G) a b ∨ related (compose (identity_on (imm_Wstrong G)) (compose (ex_po G) (identity_on (ex_W G)))) a b)"
			(proof
				(u5 #"related (imm_ar G) a b ↔ related (union_class (union_class (union_class (union_class (imm_rfe G) (imm_bob G)) (imm_ppo G)) (imm_detour G)) (imm_psc G)) a b ∨ related (compose (identity_on (imm_Wstrong G)) (compose (ex_po G) (identity_on (ex_W G)))) a b" related_union)
				(u4 #"related (union_class (union_class (union_class (union_class (imm_rfe G) (imm_bob G)) (imm_ppo G)) (imm_detour G)) (imm_psc G)) a b ↔ related (union_class (union_class (union_class (imm_rfe G) (imm_bob G)) (imm_ppo G)) (imm_detour G)) a b ∨ related (imm_psc G) a b" related_union)
				(u3 #"related (union_class (union_class (union_class (imm_rfe G) (imm_bob G)) (imm_ppo G)) (imm_detour G)) a b ↔ related (union_class (union_class (imm_rfe G) (imm_bob G)) (imm_ppo G)) a b ∨ related (imm_detour G) a b" related_union)
				(u2 #"related (union_class (union_class (imm_rfe G) (imm_bob G)) (imm_ppo G)) a b ↔ related (union_class (imm_rfe G) (imm_bob G)) a b ∨ related (imm_ppo G) a b" related_union)
				(u1 #"related (union_class (imm_rfe G) (imm_bob G)) a b ↔ related (imm_rfe G) a b ∨ related (imm_bob G) a b" related_union)
				(by taut u5 u4 u3 u2 u1)))
		(theorem F pa_bob_po ((G class) (a b set)) #"related (imm_bob G) a b → related (ex_po G) a b"
			(proof
				(rb #"related (imm_bob G) a b ↔ (related (ex_po G) a b ∧ b ∈ imm_Wrel G) ∨ (a ∈ imm_Racq G ∧ related (ex_po G) a b) ∨ (related (ex_po G) a b ∧ b ∈ ex_F G) ∨ (a ∈ ex_F G ∧ related (ex_po G) a b) ∨ (a ∈ imm_Wrel G ∧ (related (ex_po_loc G) a b ∧ b ∈ ex_W G))" related_imm_bob)
				(pl #"related (ex_po_loc G) a b ↔ related (ex_po G) a b ∧ related (ex_same_loc G) a b" related_ex_po_loc)
				(by taut rb pl)))
		# A step of `ar` is along `po`, or starts at a write or at a fence
		(theorem F pa_ar_po ((G class) (a b set)) #"imm_wf G → related (imm_ar G) a b → related (ex_po G) a b ∨ (a ∈ ex_W G ∨ a ∈ ex_F G)"
			(proof
				(pt #"related (imm_ar G) a b → (related (imm_rfe G) a b ∨ related (imm_bob G) a b ∨ related (imm_ppo G) a b) ∨ (related (imm_detour G) a b ∨ related (imm_psc G) a b ∨ related (compose (identity_on (imm_Wstrong G)) (compose (ex_po G) (identity_on (ex_W G)))) a b)" pa_ar_parts)
				(we #"imm_wf G → ex_wf G" imm_wf_ex)
				(re #"related (imm_rfe G) a b ↔ related (ex_rf G) a b ∧ ¬ related (ex_po G) a b" related_imm_external)
				(ra #"ex_wf G → related (ex_rf G) a b → (a ∈ ex_W G ∧ b ∈ ex_R G) ∧ (ex_loc G a = ex_loc G b ∧ ex_val G a = ex_val G b)" ex_rf_at)
				(bp #"related (imm_bob G) a b → related (ex_po G) a b" pa_bob_po)
				(pp #"imm_wf G → related (imm_ppo G) a b → related (ex_po G) a b" imm_ppo_po)
				(dt #"related (imm_detour G) a b ↔ related (compose (imm_moe G) (imm_rfe G)) a b ∧ related (ex_po G) a b" related_inter)
				(ps #"related (imm_psc G) a b ↔ a ∈ imm_Fsc G ∧ related (compose (imm_hb G) (compose (imm_eco G) (compose (imm_hb G) (identity_on (imm_Fsc G))))) a b" related_identity_compose)
				(fs #"a ∈ imm_Fsc G ↔ a ∈ ex_F G ∧ ex_ord G a = ord_sc" in_imm_Fsc)
				(s1 #"related (compose (identity_on (imm_Wstrong G)) (compose (ex_po G) (identity_on (ex_W G)))) a b ↔ a ∈ imm_Wstrong G ∧ related (compose (ex_po G) (identity_on (ex_W G))) a b" related_identity_compose)
				(s2 #"related (compose (ex_po G) (identity_on (ex_W G))) a b ↔ related (ex_po G) a b ∧ b ∈ ex_W G" related_compose_identity)
				(by taut pt we re ra bp pp dt ps fs s1 s2)))
		# `addr ; po?` is from a read, along `po`, and is in `deps`
		(theorem F pa_dep ((G class) (r z set))
			#"imm_wf G → related (compose (imm_addr G) (optional (ex_po G))) r z → r ∈ ex_R G ∧ (related (ex_po G) r z ∧ related (imm_deps G) r z)"
			(proof
				(cm #"related (compose (imm_addr G) (optional (ex_po G))) r z ↔ ∃ m (related (imm_addr G) r m ∧ related (optional (ex_po G)) m z)" (!! related_compose m))
				(op #"related (optional (ex_po G)) m z ↔ m = z ∨ related (ex_po G) m z" related_optional)
				(ad #"imm_wf G → related (imm_addr G) r m → r ∈ ex_R G ∧ (related (ex_po G) r m ∧ m ∈ ex_access G)" imm_addr_at)
				(cg #"m = z → (related (ex_po G) r m ↔ related (ex_po G) r z)" (by congr))
				(tr #"imm_wf G → related (ex_po G) r m ∧ related (ex_po G) m z → related (ex_po G) r z" pa_trans)
				(k1 #"imm_wf G → (related (imm_addr G) r m ∧ related (optional (ex_po G)) m z → r ∈ ex_R G ∧ related (ex_po G) r z)" (by taut op ad cg tr))
				(e1 #"imm_wf G → (∃ m (related (imm_addr G) r m ∧ related (optional (ex_po G)) m z) → r ∈ ex_R G ∧ related (ex_po G) r z)" (!! opsElim m k1))
				(d1 #"related (imm_deps G) r z ↔ related (union_class (union_class (union_class (imm_data G) (imm_ctrl G)) (compose (imm_addr G) (optional (ex_po G)))) (imm_casdep G)) r z ∨ related (compose (identity_on (ex_Rex G)) (ex_po G)) r z" related_union)
				(d2 #"related (union_class (union_class (union_class (imm_data G) (imm_ctrl G)) (compose (imm_addr G) (optional (ex_po G)))) (imm_casdep G)) r z ↔ related (union_class (union_class (imm_data G) (imm_ctrl G)) (compose (imm_addr G) (optional (ex_po G)))) r z ∨ related (imm_casdep G) r z" related_union)
				(d3 #"related (union_class (union_class (imm_data G) (imm_ctrl G)) (compose (imm_addr G) (optional (ex_po G)))) r z ↔ related (union_class (imm_data G) (imm_ctrl G)) r z ∨ related (compose (imm_addr G) (optional (ex_po G))) r z" related_union)
				(by taut cm e1 d1 d2 d3)))
		# Into a write it is `ppo`, into a fence `bob`
		(theorem F pa_land ((G class) (r z set))
			#"imm_wf G → related (compose (imm_addr G) (optional (ex_po G))) r z → z ∈ ex_W G ∨ z ∈ ex_F G → related (imm_ar G) r z"
			(proof
				(dp #"imm_wf G → related (compose (imm_addr G) (optional (ex_po G))) r z → r ∈ ex_R G ∧ (related (ex_po G) r z ∧ related (imm_deps G) r z)" pa_dep)
				(da #"r ∈ ex_R G ∧ (related (imm_deps G) r z ∧ z ∈ ex_W G) → related (imm_ar G) r z" pa_dep_ar)
				(fa #"related (ex_po G) r z ∧ z ∈ ex_F G → related (imm_ar G) r z" pa_fence_ar)
				(by taut dp da fa)))
		(theorem F pa_ext ((G class) (r z w set))
			#"imm_wf G → related (compose (imm_addr G) (optional (ex_po G))) r z ∧ related (ex_po G) z w → related (compose (imm_addr G) (optional (ex_po G))) r w"
			(proof
				(cz #"related (compose (imm_addr G) (optional (ex_po G))) r z ↔ ∃ m (related (imm_addr G) r m ∧ related (optional (ex_po G)) m z)" (!! related_compose m))
				(cw #"related (compose (imm_addr G) (optional (ex_po G))) r w ↔ ∃ m (related (imm_addr G) r m ∧ related (optional (ex_po G)) m w)" (!! related_compose m))
				(oz #"related (optional (ex_po G)) m z ↔ m = z ∨ related (ex_po G) m z" related_optional)
				(ow #"related (optional (ex_po G)) m w ↔ m = w ∨ related (ex_po G) m w" related_optional)
				(cg #"m = z → (related (ex_po G) m w ↔ related (ex_po G) z w)" (by congr))
				(tr #"imm_wf G → related (ex_po G) m z ∧ related (ex_po G) z w → related (ex_po G) m w" pa_trans)
				(k1 #"imm_wf G ∧ related (ex_po G) z w → (related (imm_addr G) r m ∧ related (optional (ex_po G)) m z → related (imm_addr G) r m ∧ related (optional (ex_po G)) m w)" (by taut oz ow cg tr))
				(e1 #"imm_wf G ∧ related (ex_po G) z w → (∃ m (related (imm_addr G) r m ∧ related (optional (ex_po G)) m z) → ∃ m (related (imm_addr G) r m ∧ related (optional (ex_po G)) m w))" (!! eximd m k1))
				(by taut cz cw e1)))
		(theorem F pa_addr_self ((G class) (z w set)) #"related (imm_addr G) z w → related (compose (imm_addr G) (optional (ex_po G))) z w"
			(proof
				(cw #"related (compose (imm_addr G) (optional (ex_po G))) z w ↔ ∃ m (related (imm_addr G) z m ∧ related (optional (ex_po G)) m w)" (!! related_compose m))
				(ow #"related (optional (ex_po G)) w w ↔ w = w ∨ related (ex_po G) w w" related_optional)
				(eq #"w = w" mEqId)
				(h1 #"related (imm_addr G) z w → related (imm_addr G) z w ∧ related (optional (ex_po G)) w w" (by taut ow eq))
				(x1 #"related (imm_addr G) z w → ∃ m (related (imm_addr G) z m ∧ related (optional (ex_po G)) m w)" (by exi h1 w))
				(by taut cw x1)))
		(def F path_wait ((G class) (v z set) (dummy r set)) wff
			#"∃ r (reaches (imm_ar G) v r ∧ related (compose (imm_addr G) (optional (ex_po G))) r z)")
		(def F path_at ((G class) (v z set)) wff #"reaches (imm_ar G) v z ∨ ((¬ z ∈ ex_W G ∧ ¬ z ∈ ex_F G) ∧ path_wait G v z)")
		(theorem F pa_place ((G class) (v r w set))
			#"imm_wf G → reaches (imm_ar G) v r ∧ related (compose (imm_addr G) (optional (ex_po G))) r w → path_at G v w"
			(proof
				(ld #"imm_wf G → related (compose (imm_addr G) (optional (ex_po G))) r w → w ∈ ex_W G ∨ w ∈ ex_F G → related (imm_ar G) r w" pa_land)
				(st #"reaches (imm_ar G) v r ∧ related (imm_ar G) r w → reaches (imm_ar G) v w" reaches_step)
				(h1 #"reaches (imm_ar G) v r ∧ related (compose (imm_addr G) (optional (ex_po G))) r w → reaches (imm_ar G) v r ∧ related (compose (imm_addr G) (optional (ex_po G))) r w" Lid)
				(x1 #"reaches (imm_ar G) v r ∧ related (compose (imm_addr G) (optional (ex_po G))) r w → ∃ m (reaches (imm_ar G) v m ∧ related (compose (imm_addr G) (optional (ex_po G))) m w)" (by exi h1 r))
				(uw #"path_wait G v w ↔ ∃ m (reaches (imm_ar G) v m ∧ related (compose (imm_addr G) (optional (ex_po G))) m w)" Lbiid)
				(by taut ld st x1 uw (path_at G v w))))
		(theorem F pa_step_reached ((G class) (v z w set))
			#"imm_wf G → reaches (imm_ar G) v z ∧ related (union_class (imm_ar G) (imm_addr G)) z w → path_at G v w"
			(proof
				(un #"related (union_class (imm_ar G) (imm_addr G)) z w ↔ related (imm_ar G) z w ∨ related (imm_addr G) z w" related_union)
				(st #"reaches (imm_ar G) v z ∧ related (imm_ar G) z w → reaches (imm_ar G) v w" reaches_step)
				(sf #"related (imm_addr G) z w → related (compose (imm_addr G) (optional (ex_po G))) z w" pa_addr_self)
				(pl #"imm_wf G → reaches (imm_ar G) v z ∧ related (compose (imm_addr G) (optional (ex_po G))) z w → path_at G v w" pa_place)
				(by taut un st sf pl (path_at G v w))))
		(theorem F pa_step_waiting ((G class) (v z w set))
			#"imm_wf G → ((¬ z ∈ ex_W G ∧ ¬ z ∈ ex_F G) ∧ path_wait G v z) ∧ related (union_class (imm_ar G) (imm_addr G)) z w → path_at G v w"
			(proof
				(un #"related (union_class (imm_ar G) (imm_addr G)) z w ↔ related (imm_ar G) z w ∨ related (imm_addr G) z w" related_union)
				(ap #"imm_wf G → related (imm_ar G) z w → related (ex_po G) z w ∨ (z ∈ ex_W G ∨ z ∈ ex_F G)" pa_ar_po)
				(ad #"imm_wf G → related (imm_addr G) z w → z ∈ ex_R G ∧ (related (ex_po G) z w ∧ w ∈ ex_access G)" imm_addr_at)
				(xt #"imm_wf G → related (compose (imm_addr G) (optional (ex_po G))) r z ∧ related (ex_po G) z w → related (compose (imm_addr G) (optional (ex_po G))) r w" pa_ext)
				(pl #"imm_wf G → reaches (imm_ar G) v r ∧ related (compose (imm_addr G) (optional (ex_po G))) r w → path_at G v w" pa_place)
				(k1 #"imm_wf G ∧ (¬ z ∈ ex_W G ∧ ¬ z ∈ ex_F G) ∧ related (union_class (imm_ar G) (imm_addr G)) z w → (reaches (imm_ar G) v r ∧ related (compose (imm_addr G) (optional (ex_po G))) r z → path_at G v w)" (by taut un ap ad xt pl))
				(e1 #"imm_wf G ∧ (¬ z ∈ ex_W G ∧ ¬ z ∈ ex_F G) ∧ related (union_class (imm_ar G) (imm_addr G)) z w → (∃ r (reaches (imm_ar G) v r ∧ related (compose (imm_addr G) (optional (ex_po G))) r z) → path_at G v w)" (!! opsElim r k1))
				(uw #"path_wait G v z ↔ ∃ r (reaches (imm_ar G) v r ∧ related (compose (imm_addr G) (optional (ex_po G))) r z)" Lbiid)
				(by taut e1 uw)))
		(theorem F pa_step ((G class) (v z w set)) #"imm_wf G → path_at G v z ∧ related (union_class (imm_ar G) (imm_addr G)) z w → path_at G v w"
			(proof
				(sr #"imm_wf G → reaches (imm_ar G) v z ∧ related (union_class (imm_ar G) (imm_addr G)) z w → path_at G v w" pa_step_reached)
				(sw #"imm_wf G → ((¬ z ∈ ex_W G ∧ ¬ z ∈ ex_F G) ∧ path_wait G v z) ∧ related (union_class (imm_ar G) (imm_addr G)) z w → path_at G v w" pa_step_waiting)
				(by taut sr sw (path_at G v z))))
		(theorem F pa_path ((G class) (v u set)) #"imm_wf G → reaches (union_class (imm_ar G) (imm_addr G)) v u → path_at G v u"
			(proof
				(mv #"v ∈ {e | path_at G v e} ↔ path_at G v v" (!! in_abs e (by subst)))
				(mx #"x ∈ {e | path_at G v e} ↔ path_at G v x" (!! in_abs e (by subst)))
				(my #"y ∈ {e | path_at G v e} ↔ path_at G v y" (!! in_abs e (by subst)))
				(mu #"u ∈ {e | path_at G v e} ↔ path_at G v u" (!! in_abs e (by subst)))
				(r0 #"reaches (imm_ar G) v v" reaches_refl)
				(st #"imm_wf G → path_at G v x ∧ related (union_class (imm_ar G) (imm_addr G)) x y → path_at G v y" pa_step)
				(k1 #"imm_wf G → (x ∈ {e | path_at G v e} ∧ related (union_class (imm_ar G) (imm_addr G)) x y → y ∈ {e | path_at G v e})" (by taut mx my st))
				(g1 #"imm_wf G → ∀ x ∀ y (x ∈ {e | path_at G v e} ∧ related (union_class (imm_ar G) (imm_addr G)) x y → y ∈ {e | path_at G v e})" (!! iald x (!! iald y k1)))
				(ri #"v ∈ {e | path_at G v e} → ∀ x ∀ y (x ∈ {e | path_at G v e} ∧ related (union_class (imm_ar G) (imm_addr G)) x y → y ∈ {e | path_at G v e}) → reaches (union_class (imm_ar G) (imm_addr G)) v u → u ∈ {e | path_at G v e}"
					(!! reaches_induction x y))
				(by taut mv mu r0 g1 ri (path_at G v v))))
		(theorem F pub imm_ar_addr_ar ((G class) (v u set))
			#"imm_wf G → reaches (union_class (imm_ar G) (imm_addr G)) v u ∧ (u ∈ ex_W G ∨ u ∈ ex_F G) → v = u ∨ related (closure (imm_ar G)) v u"
			(proof
				(pt #"imm_wf G → reaches (union_class (imm_ar G) (imm_addr G)) v u → path_at G v u" pa_path)
				(rc #"reaches (imm_ar G) v u → v = u ∨ related (closure (imm_ar G)) v u" reaches_closure)
				(by taut pt rc (path_at G v u))))
		(theorem F pub raw_no_loop ((G class) (u v set))
			#"imm_wf G ∧ imm_consistent G → u ∈ ex_W G ∧ (related (ex_po G) u v ∧ v ∈ raw_barrier G) → ¬ reaches (union_class (imm_ar G) (imm_addr G)) v u"
			(proof
				(ib #"v ∈ raw_barrier G ↔ v ∈ imm_Wrel G ∨ v ∈ imm_Frel G" in_raw_barrier)
				(fr #"v ∈ imm_Frel G ↔ v ∈ ex_F G ∧ at_least_rel (ex_ord G v)" in_imm_Frel)
				(rb #"related (imm_bob G) u v ↔ (related (ex_po G) u v ∧ v ∈ imm_Wrel G) ∨ (u ∈ imm_Racq G ∧ related (ex_po G) u v) ∨ (related (ex_po G) u v ∧ v ∈ ex_F G) ∨ (u ∈ ex_F G ∧ related (ex_po G) u v) ∨ (u ∈ imm_Wrel G ∧ (related (ex_po_loc G) u v ∧ v ∈ ex_W G))" related_imm_bob)
				(ba #"related (imm_bob G) u v → related (imm_ar G) u v" pa_bob_ar)
				(k1 #"related (ex_po G) u v ∧ v ∈ raw_barrier G → related (imm_ar G) u v" (by taut ib fr rb ba))
				(aa #"imm_wf G → reaches (union_class (imm_ar G) (imm_addr G)) v u ∧ (u ∈ ex_W G ∨ u ∈ ex_F G) → v = u ∨ related (closure (imm_ar G)) v u" imm_ar_addr_ar)
				(hp #"related (ex_po G) u v → related (imm_hb G) u v" imm_hb_po)
				(ch #"imm_consistent G → related (imm_hb G) u v → ¬ v = u ∧ ¬ related (imm_eco G) v u" imm_coherent_at)
				(cs #"related (closure (imm_ar G)) v u ∧ related (imm_ar G) u v → related (closure (imm_ar G)) v v" related_closure_step)
				(ac #"imm_consistent G → ¬ related (closure (imm_ar G)) v v" imm_ar_acyclic)
				(by taut k1 aa hp ch cs ac)))))
