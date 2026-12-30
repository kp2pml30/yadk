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
		# --Address dependencies
		# `bob`, `po` into a fence and a dependency from a read into a write are in `ar`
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
		# The 6 parts of `ar`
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
				(by taut k1 aa hp ch cs ac)))
		# --Happens-before
		(def F path_head ((G class) (x h set)) wff #"reaches (imm_ar G) x h ∧ (h ∈ ex_F G ∨ (h ∈ imm_Racq G ∨ h ∈ ex_Rex G))")
		(def F path_from ((G class) (x e set) (dummy h set)) wff #"path_head G x e ∨ ∃ h (path_head G x h ∧ related (ex_po G) h e)")
		# `po` from a fence, from a read at least `acq` or from an exclusive read, into a write or a fence, is in `ar`
		(theorem F ph_ar ((G class) (h c set))
			#"(h ∈ ex_F G ∨ (h ∈ imm_Racq G ∨ h ∈ ex_Rex G)) ∧ (related (ex_po G) h c ∧ (c ∈ ex_W G ∨ c ∈ ex_F G)) → related (imm_ar G) h c"
			(proof
				(rb #"related (imm_bob G) h c ↔ (related (ex_po G) h c ∧ c ∈ imm_Wrel G) ∨ (h ∈ imm_Racq G ∧ related (ex_po G) h c) ∨ (related (ex_po G) h c ∧ c ∈ ex_F G) ∨ (h ∈ ex_F G ∧ related (ex_po G) h c) ∨ (h ∈ imm_Wrel G ∧ (related (ex_po_loc G) h c ∧ c ∈ ex_W G))" related_imm_bob)
				(ba #"related (imm_bob G) h c → related (imm_ar G) h c" pa_bob_ar)
				(rx #"h ∈ ex_Rex G ↔ h ∈ ex_R G ∧ ex_excl G h = excl_yes" in_ex_Rex)
				(ic #"related (compose (identity_on (ex_Rex G)) (ex_po G)) h c ↔ h ∈ ex_Rex G ∧ related (ex_po G) h c" related_identity_compose)
				(d1 #"related (imm_deps G) h c ↔ related (union_class (union_class (union_class (imm_data G) (imm_ctrl G)) (compose (imm_addr G) (optional (ex_po G)))) (imm_casdep G)) h c ∨ related (compose (identity_on (ex_Rex G)) (ex_po G)) h c" related_union)
				(da #"h ∈ ex_R G ∧ (related (imm_deps G) h c ∧ c ∈ ex_W G) → related (imm_ar G) h c" pa_dep_ar)
				(by taut rb ba rx ic d1 da)))
		(theorem F ph_po ((G class) (x e d set)) #"imm_wf G → path_from G x e ∧ related (ex_po G) e d → path_from G x d"
			(proof
				(h1 #"path_head G x e ∧ related (ex_po G) e d → path_head G x e ∧ related (ex_po G) e d" Lid)
				(x1 #"path_head G x e ∧ related (ex_po G) e d → ∃ h (path_head G x h ∧ related (ex_po G) h d)" (by exi h1 e))
				(tr #"imm_wf G → related (ex_po G) h e ∧ related (ex_po G) e d → related (ex_po G) h d" pa_trans)
				(k1 #"imm_wf G ∧ related (ex_po G) e d → (path_head G x h ∧ related (ex_po G) h e → path_head G x h ∧ related (ex_po G) h d)" (by taut tr))
				(e1 #"imm_wf G ∧ related (ex_po G) e d → (∃ h (path_head G x h ∧ related (ex_po G) h e) → ∃ h (path_head G x h ∧ related (ex_po G) h d))" (!! eximd h k1))
				(ue #"path_from G x e ↔ path_head G x e ∨ ∃ h (path_head G x h ∧ related (ex_po G) h e)" Lbiid)
				(ud #"path_from G x d ↔ path_head G x d ∨ ∃ h (path_head G x h ∧ related (ex_po G) h d)" Lbiid)
				(by taut x1 e1 ue ud)))
		# At a write or a fence the path is one of `ar`
		(theorem F ph_land ((G class) (x c set)) #"path_from G x c ∧ (c ∈ ex_W G ∨ c ∈ ex_F G) → reaches (imm_ar G) x c"
			(proof
				(ha #"(h ∈ ex_F G ∨ (h ∈ imm_Racq G ∨ h ∈ ex_Rex G)) ∧ (related (ex_po G) h c ∧ (c ∈ ex_W G ∨ c ∈ ex_F G)) → related (imm_ar G) h c" ph_ar)
				(st #"reaches (imm_ar G) x h ∧ related (imm_ar G) h c → reaches (imm_ar G) x c" reaches_step)
				(k1 #"c ∈ ex_W G ∨ c ∈ ex_F G → (path_head G x h ∧ related (ex_po G) h c → reaches (imm_ar G) x c)" (by taut ha st (path_head G x h)))
				(e1 #"c ∈ ex_W G ∨ c ∈ ex_F G → (∃ h (path_head G x h ∧ related (ex_po G) h c) → reaches (imm_ar G) x c)" (!! opsElim h k1))
				(uc #"path_from G x c ↔ path_head G x c ∨ ∃ h (path_head G x h ∧ related (ex_po G) h c)" Lbiid)
				(by taut e1 uc (path_head G x c))))
		# `rf` is along `po`, or it is `rfe` from a write that `ar` reaches
		(theorem F ph_rf ((G class) (x c b set)) #"imm_wf G → path_from G x c ∧ related (ex_rf G) c b → path_from G x b ∨ reaches (imm_ar G) x b"
			(proof
				(we #"imm_wf G → ex_wf G" imm_wf_ex)
				(ra #"ex_wf G → related (ex_rf G) c b → (c ∈ ex_W G ∧ b ∈ ex_R G) ∧ (ex_loc G c = ex_loc G b ∧ ex_val G c = ex_val G b)" ex_rf_at)
				(pp #"imm_wf G → path_from G x c ∧ related (ex_po G) c b → path_from G x b" ph_po)
				(ld #"path_from G x c ∧ (c ∈ ex_W G ∨ c ∈ ex_F G) → reaches (imm_ar G) x c" ph_land)
				(re #"related (imm_rfe G) c b ↔ related (ex_rf G) c b ∧ ¬ related (ex_po G) c b" related_imm_external)
				(se #"imm_rfe G ⊆ imm_ar G" imm_rfe_sub_ar)
				(rs #"imm_rfe G ⊆ imm_ar G → related (imm_rfe G) c b → related (imm_ar G) c b" related_sub)
				(st #"reaches (imm_ar G) x c ∧ related (imm_ar G) c b → reaches (imm_ar G) x b" reaches_step)
				(by taut we ra pp ld re se rs st)))
		(theorem F ph_read ((G class) (x c b set))
			#"imm_wf G → path_from G x c ∧ (related (ex_rf G) c b ∧ (b ∈ imm_Racq G ∨ b ∈ ex_Rex G)) → path_from G x b"
			(proof
				(rf #"imm_wf G → path_from G x c ∧ related (ex_rf G) c b → path_from G x b ∨ reaches (imm_ar G) x b" ph_rf)
				(ub #"path_from G x b ↔ path_head G x b ∨ ∃ h (path_head G x h ∧ related (ex_po G) h b)" Lbiid)
				(by taut rf ub (path_head G x b))))
		(theorem F ph_fence ((G class) (x c b f set))
			#"imm_wf G → path_from G x c ∧ (related (ex_rf G) c b ∧ (related (ex_po G) b f ∧ f ∈ ex_F G)) → path_from G x f"
			(proof
				(rf #"imm_wf G → path_from G x c ∧ related (ex_rf G) c b → path_from G x b ∨ reaches (imm_ar G) x b" ph_rf)
				(pp #"imm_wf G → path_from G x b ∧ related (ex_po G) b f → path_from G x f" ph_po)
				(fa #"related (ex_po G) b f ∧ f ∈ ex_F G → related (imm_ar G) b f" pa_fence_ar)
				(st #"reaches (imm_ar G) x b ∧ related (imm_ar G) b f → reaches (imm_ar G) x f" reaches_step)
				(uf #"path_from G x f ↔ path_head G x f ∨ ∃ h (path_head G x h ∧ related (ex_po G) h f)" Lbiid)
				(by taut rf pp fa st uf (path_head G x f))))
		(theorem F ph_opt_loc ((G class) (x e c set)) #"imm_wf G → path_from G x e ∧ related (optional (ex_po_loc G)) e c → path_from G x c"
			(proof
				(op #"related (optional (ex_po_loc G)) e c ↔ e = c ∨ related (ex_po_loc G) e c" related_optional)
				(pl #"related (ex_po_loc G) e c ↔ related (ex_po G) e c ∧ related (ex_same_loc G) e c" related_ex_po_loc)
				(sb #"e = c → (path_from G x e ↔ path_from G x c)" (by subst))
				(pp #"imm_wf G → path_from G x e ∧ related (ex_po G) e c → path_from G x c" ph_po)
				(by taut op pl sb pp)))
		# 1 step of a release sequence, `po|loc? ; rf ; rmw`: the read is exclusive
		(theorem F ph_loop ((G class) (x e d set))
			#"imm_wf G → path_from G x e ∧ related (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) e d → path_from G x d"
			(proof
				(c1 #"related (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) e d ↔ ∃ c (related (optional (ex_po_loc G)) e c ∧ related (compose (ex_rf G) (ex_rmw G)) c d)" (!! related_compose c))
				(c2 #"related (compose (ex_rf G) (ex_rmw G)) c d ↔ ∃ b (related (ex_rf G) c b ∧ related (ex_rmw G) b d)" (!! related_compose b))
				(ol #"imm_wf G → path_from G x e ∧ related (optional (ex_po_loc G)) e c → path_from G x c" ph_opt_loc)
				(we #"imm_wf G → ex_wf G" imm_wf_ex)
				(rm #"ex_wf G → related (ex_rmw G) b d → (b ∈ ex_Rex G ∧ d ∈ ex_Wex G) ∧ (related (immediate (ex_po G)) b d ∧ ex_loc G b = ex_loc G d)" ex_rmw_at)
				(im #"related (immediate (ex_po G)) b d ↔ related (ex_po G) b d ∧ ¬ ∃ z (related (ex_po G) b z ∧ related (ex_po G) z d)" (!! related_immediate z))
				(rd #"imm_wf G → path_from G x c ∧ (related (ex_rf G) c b ∧ (b ∈ imm_Racq G ∨ b ∈ ex_Rex G)) → path_from G x b" ph_read)
				(pp #"imm_wf G → path_from G x b ∧ related (ex_po G) b d → path_from G x d" ph_po)
				(k2 #"imm_wf G ∧ path_from G x c → (related (ex_rf G) c b ∧ related (ex_rmw G) b d → path_from G x d)" (by taut we rm im rd pp))
				(e2 #"imm_wf G ∧ path_from G x c → (∃ b (related (ex_rf G) c b ∧ related (ex_rmw G) b d) → path_from G x d)" (!! opsElim b k2))
				(k1 #"imm_wf G ∧ path_from G x e → (related (optional (ex_po_loc G)) e c ∧ related (compose (ex_rf G) (ex_rmw G)) c d → path_from G x d)" (by taut ol c2 e2))
				(e1 #"imm_wf G ∧ path_from G x e → (∃ c (related (optional (ex_po_loc G)) e c ∧ related (compose (ex_rf G) (ex_rmw G)) c d) → path_from G x d)" (!! opsElim c k1))
				(by taut c1 e1)))
		(theorem F ph_star ((G class) (x e d set))
			#"imm_wf G → path_from G x e ∧ reaches (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) e d → path_from G x d"
			(proof
				(me #"e ∈ {v | path_from G x v} ↔ path_from G x e" (!! in_abs v (by subst)))
				(my #"y ∈ {v | path_from G x v} ↔ path_from G x y" (!! in_abs v (by subst)))
				(mz #"z ∈ {v | path_from G x v} ↔ path_from G x z" (!! in_abs v (by subst)))
				(md #"d ∈ {v | path_from G x v} ↔ path_from G x d" (!! in_abs v (by subst)))
				(lp #"imm_wf G → path_from G x y ∧ related (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) y z → path_from G x z" ph_loop)
				(k1 #"imm_wf G → (y ∈ {v | path_from G x v} ∧ related (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) y z → z ∈ {v | path_from G x v})" (by taut my mz lp))
				(g1 #"imm_wf G → ∀ y ∀ z (y ∈ {v | path_from G x v} ∧ related (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) y z → z ∈ {v | path_from G x v})" (!! iald y (!! iald z k1)))
				(ri #"e ∈ {v | path_from G x v} → ∀ y ∀ z (y ∈ {v | path_from G x v} ∧ related (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) y z → z ∈ {v | path_from G x v}) → reaches (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) e d → d ∈ {v | path_from G x v}"
					(!! reaches_induction y z))
				(by taut me md g1 ri)))
		(theorem F ph_rs ((G class) (x e d set)) #"imm_wf G → path_from G x e ∧ related (imm_rs G) e d → path_from G x d"
			(proof
				(un #"related (imm_rs G) e d ↔ related (compose (identity_on (ex_W G)) (compose (ex_po_loc G) (identity_on (ex_W G)))) e d ∨ related (compose (identity_on (ex_W G)) (star (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))))) e d" related_union)
				(i1 #"related (compose (identity_on (ex_W G)) (compose (ex_po_loc G) (identity_on (ex_W G)))) e d ↔ e ∈ ex_W G ∧ related (compose (ex_po_loc G) (identity_on (ex_W G))) e d" related_identity_compose)
				(i2 #"related (compose (ex_po_loc G) (identity_on (ex_W G))) e d ↔ related (ex_po_loc G) e d ∧ d ∈ ex_W G" related_compose_identity)
				(pl #"related (ex_po_loc G) e d ↔ related (ex_po G) e d ∧ related (ex_same_loc G) e d" related_ex_po_loc)
				(pp #"imm_wf G → path_from G x e ∧ related (ex_po G) e d → path_from G x d" ph_po)
				(i3 #"related (compose (identity_on (ex_W G)) (star (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))))) e d ↔ e ∈ ex_W G ∧ related (star (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G)))) e d" related_identity_compose)
				(sr #"related (star (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G)))) e d ↔ reaches (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) e d" related_star)
				(ss #"imm_wf G → path_from G x e ∧ reaches (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) e d → path_from G x d" ph_star)
				(by taut un i1 i2 pl pp i3 sr ss)))
		(theorem F ph_release ((G class) (x z a set)) #"imm_wf G → path_from G x z ∧ related (imm_release G) z a → path_from G x a"
			(proof
				(c1 #"related (imm_release G) z a ↔ ∃ w (related (union_class (identity_on (imm_Wrel G)) (compose (identity_on (imm_Frel G)) (ex_po G))) z w ∧ related (imm_rs G) w a)" (!! related_compose w))
				(un #"related (union_class (identity_on (imm_Wrel G)) (compose (identity_on (imm_Frel G)) (ex_po G))) z w ↔ related (identity_on (imm_Wrel G)) z w ∨ related (compose (identity_on (imm_Frel G)) (ex_po G)) z w" related_union)
				(i1 #"related (identity_on (imm_Wrel G)) z w ↔ z ∈ imm_Wrel G ∧ z = w" related_identity_on)
				(i2 #"related (compose (identity_on (imm_Frel G)) (ex_po G)) z w ↔ z ∈ imm_Frel G ∧ related (ex_po G) z w" related_identity_compose)
				(sb #"z = w → (path_from G x z ↔ path_from G x w)" (by subst))
				(pp #"imm_wf G → path_from G x z ∧ related (ex_po G) z w → path_from G x w" ph_po)
				(rs #"imm_wf G → path_from G x w ∧ related (imm_rs G) w a → path_from G x a" ph_rs)
				(k1 #"imm_wf G ∧ path_from G x z → (related (union_class (identity_on (imm_Wrel G)) (compose (identity_on (imm_Frel G)) (ex_po G))) z w ∧ related (imm_rs G) w a → path_from G x a)" (by taut un i1 i2 sb pp rs))
				(e1 #"imm_wf G ∧ path_from G x z → (∃ w (related (union_class (identity_on (imm_Wrel G)) (compose (identity_on (imm_Frel G)) (ex_po G))) z w ∧ related (imm_rs G) w a) → path_from G x a)" (!! opsElim w k1))
				(by taut c1 e1)))
		# The end of `sw`: `rf` into a read at least `acq`, or into a read before a fence
		(theorem F ph_tail ((G class) (x c b d set))
			#"imm_wf G → path_from G x c ∧ (related (ex_rf G) c b ∧ related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) b d) → path_from G x d"
			(proof
				(un #"related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) b d ↔ related (identity_on (imm_Racq G)) b d ∨ related (compose (ex_po G) (identity_on (imm_Facq G))) b d" related_union)
				(i1 #"related (identity_on (imm_Racq G)) b d ↔ b ∈ imm_Racq G ∧ b = d" related_identity_on)
				(i2 #"related (compose (ex_po G) (identity_on (imm_Facq G))) b d ↔ related (ex_po G) b d ∧ d ∈ imm_Facq G" related_compose_identity)
				(fq #"d ∈ imm_Facq G ↔ d ∈ ex_F G ∧ at_least_acq (ex_ord G d)" in_imm_Facq)
				(rd #"imm_wf G → path_from G x c ∧ (related (ex_rf G) c b ∧ (b ∈ imm_Racq G ∨ b ∈ ex_Rex G)) → path_from G x b" ph_read)
				(sb #"b = d → (path_from G x b ↔ path_from G x d)" (by subst))
				(fn #"imm_wf G → path_from G x c ∧ (related (ex_rf G) c b ∧ (related (ex_po G) b d ∧ d ∈ ex_F G)) → path_from G x d" ph_fence)
				(by taut un i1 i2 fq rd sb fn)))
		(theorem F ph_mid ((G class) (x a b d set))
			#"imm_wf G → path_from G x a ∧ (related (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) a b ∧ related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) b d) → path_from G x d"
			(proof
				(un #"related (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) a b ↔ related (imm_rfi G) a b ∨ related (compose (optional (ex_po_loc G)) (imm_rfe G)) a b" related_union)
				(ri #"related (imm_rfi G) a b ↔ related (ex_rf G) a b ∧ related (ex_po G) a b" related_imm_internal)
				(ta #"imm_wf G → path_from G x a ∧ (related (ex_rf G) a b ∧ related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) b d) → path_from G x d" ph_tail)
				(c1 #"related (compose (optional (ex_po_loc G)) (imm_rfe G)) a b ↔ ∃ c (related (optional (ex_po_loc G)) a c ∧ related (imm_rfe G) c b)" (!! related_compose c))
				(ol #"imm_wf G → path_from G x a ∧ related (optional (ex_po_loc G)) a c → path_from G x c" ph_opt_loc)
				(re #"related (imm_rfe G) c b ↔ related (ex_rf G) c b ∧ ¬ related (ex_po G) c b" related_imm_external)
				(tc #"imm_wf G → path_from G x c ∧ (related (ex_rf G) c b ∧ related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) b d) → path_from G x d" ph_tail)
				(k1 #"(imm_wf G ∧ path_from G x a) ∧ related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) b d → (related (optional (ex_po_loc G)) a c ∧ related (imm_rfe G) c b → path_from G x d)" (by taut ol re tc))
				(e1 #"(imm_wf G ∧ path_from G x a) ∧ related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) b d → (∃ c (related (optional (ex_po_loc G)) a c ∧ related (imm_rfe G) c b) → path_from G x d)" (!! opsElim c k1))
				(by taut un ri ta c1 e1)))
		(theorem F ph_sw ((G class) (x z d set)) #"imm_wf G → path_from G x z ∧ related (imm_sw G) z d → path_from G x d"
			(proof
				(c1 #"related (imm_sw G) z d ↔ ∃ a (related (imm_release G) z a ∧ related (compose (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G))))) a d)" (!! related_compose a))
				(c2 #"related (compose (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G))))) a d ↔ ∃ b (related (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) a b ∧ related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) b d)" (!! related_compose b))
				(rl #"imm_wf G → path_from G x z ∧ related (imm_release G) z a → path_from G x a" ph_release)
				(md #"imm_wf G → path_from G x a ∧ (related (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) a b ∧ related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) b d) → path_from G x d" ph_mid)
				(k2 #"imm_wf G ∧ path_from G x a → (related (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) a b ∧ related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) b d → path_from G x d)" (by taut md))
				(e2 #"imm_wf G ∧ path_from G x a → (∃ b (related (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) a b ∧ related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) b d) → path_from G x d)" (!! opsElim b k2))
				(k1 #"imm_wf G ∧ path_from G x z → (related (imm_release G) z a ∧ related (compose (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G))))) a d → path_from G x d)" (by taut rl c2 e2))
				(e1 #"imm_wf G ∧ path_from G x z → (∃ a (related (imm_release G) z a ∧ related (compose (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G))))) a d) → path_from G x d)" (!! opsElim a k1))
				(by taut c1 e1)))
		(theorem F ph_step ((G class) (x z d set)) #"imm_wf G → path_from G x z ∧ related (union_class (ex_po G) (imm_sw G)) z d → path_from G x d"
			(proof
				(un #"related (union_class (ex_po G) (imm_sw G)) z d ↔ related (ex_po G) z d ∨ related (imm_sw G) z d" related_union)
				(pp #"imm_wf G → path_from G x z ∧ related (ex_po G) z d → path_from G x d" ph_po)
				(sw #"imm_wf G → path_from G x z ∧ related (imm_sw G) z d → path_from G x d" ph_sw)
				(by taut un pp sw)))
		(theorem F ph_path ((G class) (x y set)) #"imm_wf G → x ∈ ex_F G → related (imm_hb G) x y → path_from G x y"
			(proof
				(mc #"c ∈ {v | path_from G x v} ↔ path_from G x c" (!! in_abs v (by subst)))
				(md #"d ∈ {v | path_from G x v} ↔ path_from G x d" (!! in_abs v (by subst)))
				(my #"y ∈ {v | path_from G x v} ↔ path_from G x y" (!! in_abs v (by subst)))
				(r0 #"reaches (imm_ar G) x x" reaches_refl)
				(ux #"path_from G x x ↔ path_head G x x ∨ ∃ h (path_head G x h ∧ related (ex_po G) h x)" Lbiid)
				(s0 #"imm_wf G → path_from G x x ∧ related (union_class (ex_po G) (imm_sw G)) x d → path_from G x d" ph_step)
				(st #"imm_wf G → path_from G x c ∧ related (union_class (ex_po G) (imm_sw G)) c d → path_from G x d" ph_step)
				(k1 #"imm_wf G ∧ x ∈ ex_F G → (related (union_class (ex_po G) (imm_sw G)) x d → d ∈ {v | path_from G x v})" (by taut md r0 ux s0 (path_head G x x)))
				(k2 #"imm_wf G ∧ x ∈ ex_F G → (c ∈ {v | path_from G x v} ∧ related (union_class (ex_po G) (imm_sw G)) c d → d ∈ {v | path_from G x v})" (by taut mc md st))
				(g1 #"imm_wf G ∧ x ∈ ex_F G → ∀ d (related (union_class (ex_po G) (imm_sw G)) x d → d ∈ {v | path_from G x v})" (!! iald d k1))
				(g2 #"imm_wf G ∧ x ∈ ex_F G → ∀ c ∀ d (c ∈ {v | path_from G x v} ∧ related (union_class (ex_po G) (imm_sw G)) c d → d ∈ {v | path_from G x v})" (!! iald c (!! iald d k2)))
				(ci #"∀ d (related (union_class (ex_po G) (imm_sw G)) x d → d ∈ {v | path_from G x v}) → ∀ c ∀ d (c ∈ {v | path_from G x v} ∧ related (union_class (ex_po G) (imm_sw G)) c d → d ∈ {v | path_from G x v}) → related (imm_hb G) x y → y ∈ {v | path_from G x v}"
					(!! closure_induction c d))
				(by taut g1 g2 ci my)))
		(theorem F pub imm_fence_hb_ar ((G class) (x y set))
			#"imm_wf G ∧ imm_consistent G → (x ∈ ex_F G ∧ y ∈ ex_F G) ∧ related (imm_hb G) x y → related (closure (imm_ar G)) x y"
			(proof
				(pt #"imm_wf G → x ∈ ex_F G → related (imm_hb G) x y → path_from G x y" ph_path)
				(ld #"path_from G x y ∧ (y ∈ ex_W G ∨ y ∈ ex_F G) → reaches (imm_ar G) x y" ph_land)
				(rc #"reaches (imm_ar G) x y → x = y ∨ related (closure (imm_ar G)) x y" reaches_closure)
				(cg #"x = y → (related (imm_hb G) x y ↔ related (imm_hb G) y y)" (by congr))
				(ch #"imm_consistent G → related (imm_hb G) y y → ¬ y = y ∧ ¬ related (imm_eco G) y y" imm_coherent_at)
				(eq #"y = y" mEqId)
				(by taut pt ld rc cg ch eq)))))
