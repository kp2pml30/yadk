(define-library (model memory raw reuse)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model memory raw paths) F) model/memory/raw/paths:))
	(export F)
	(begin
		(define F (unit "model/memory/raw/reuse"))
		(import-unit F model/memory/raw/paths:F)
		(def F raw_overlap ((O L M class)) wff #"¬ L = M ∧ (related O L M ∨ related O M L)")
		(def F raw_own ((G class) (a set)) wff #"a ∈ ex_access G ∧ ¬ a ∈ ex_init G")
		(def F raw_seen ((G class)) class
			#"union_class (imm_hb G) (compose (ex_po G) (compose (identity_on (raw_barrier G)) (star (union_class (imm_ar G) (imm_addr G)))))")
		(def F raw_mixed_at ((G O class) (a b set)) wff
			#"(raw_own G a ∧ raw_own G b) ∧ (a ∈ ex_W G ∨ b ∈ ex_W G) ∧ raw_overlap O (ex_loc G a) (ex_loc G b) ∧ (¬ related (raw_seen G) a b ∧ ¬ related (raw_seen G) b a)")
		(def F raw_mixed ((G O class) (dummy x y set)) wff #"∃ x ∃ y raw_mixed_at G O x y")
		(def F raw_stale_at ((G O class) (a b set) (dummy v set)) wff
			#"((raw_own G a ∧ a ∈ ex_W G) ∧ (raw_own G b ∧ b ∈ ex_R G)) ∧ raw_overlap O (ex_loc G a) (ex_loc G b) ∧ related (raw_seen G) a b ∧ ¬ ∃ v ((v ∈ ex_W G ∧ ex_loc G v = ex_loc G b) ∧ (related (raw_seen G) a v ∧ related (raw_seen G) v b))")
		(def F raw_stale ((G O class) (dummy x y set)) wff #"∃ x ∃ y raw_stale_at G O x y")
		(def F raw_reuse ((G O class)) wff #"raw_consistent G ∧ (raw_mixed G O ∨ raw_stale G O)")
		(theorem F pub raw_seen_hb ((G class) (a b set)) #"related (imm_hb G) a b → related (raw_seen G) a b"
			(proof
				(u #"related (raw_seen G) a b ↔ related (imm_hb G) a b ∨ related (compose (ex_po G) (compose (identity_on (raw_barrier G)) (star (union_class (imm_ar G) (imm_addr G))))) a b" related_union)
				(by taut u)))
		(theorem F pub raw_seen_published ((G class) (a b c set))
			#"related (ex_po G) a b ∧ b ∈ raw_barrier G → reaches (union_class (imm_ar G) (imm_addr G)) b c → related (raw_seen G) a c"
			(proof
				(u #"related (raw_seen G) a c ↔ related (imm_hb G) a c ∨ related (compose (ex_po G) (compose (identity_on (raw_barrier G)) (star (union_class (imm_ar G) (imm_addr G))))) a c" related_union)
				(c1 #"related (compose (ex_po G) (compose (identity_on (raw_barrier G)) (star (union_class (imm_ar G) (imm_addr G))))) a c ↔ ∃ z (related (ex_po G) a z ∧ related (compose (identity_on (raw_barrier G)) (star (union_class (imm_ar G) (imm_addr G)))) z c)" (!! related_compose z))
				(h1 #"related (ex_po G) a b ∧ related (compose (identity_on (raw_barrier G)) (star (union_class (imm_ar G) (imm_addr G)))) b c → related (ex_po G) a b ∧ related (compose (identity_on (raw_barrier G)) (star (union_class (imm_ar G) (imm_addr G)))) b c" Lid)
				(e1 #"related (ex_po G) a b ∧ related (compose (identity_on (raw_barrier G)) (star (union_class (imm_ar G) (imm_addr G)))) b c → ∃ z (related (ex_po G) a z ∧ related (compose (identity_on (raw_barrier G)) (star (union_class (imm_ar G) (imm_addr G)))) z c)" (by exi h1 b))
				(p2 #"related (compose (identity_on (raw_barrier G)) (star (union_class (imm_ar G) (imm_addr G)))) b c ↔ b ∈ raw_barrier G ∧ related (star (union_class (imm_ar G) (imm_addr G))) b c" related_identity_compose)
				(s #"related (star (union_class (imm_ar G) (imm_addr G))) b c ↔ reaches (union_class (imm_ar G) (imm_addr G)) b c" related_star)
				(by taut u c1 e1 p2 s)))
		# `rf` from `c` to `a` before the barrier `b` that reaches `c`: along `po` a loop, else a cycle of `ar` through `b`
		(theorem F rs_published_no_rf ((G class) (a b c set))
			#"raw_consistent G → (related (ex_po G) a b ∧ b ∈ raw_barrier G) ∧ reaches (union_class (imm_ar G) (imm_addr G)) b c → ¬ related (ex_rf G) c a"
			(proof
				(ci #"raw_consistent G → imm_consistent G" raw_consistent_imm)
				(cw #"imm_consistent G → imm_wf G" imm_consistent_wf)
				(we #"imm_wf G → ex_wf G" imm_wf_ex)
				(ra #"ex_wf G → related (ex_rf G) c a → (c ∈ ex_W G ∧ a ∈ ex_R G) ∧ (ex_loc G c = ex_loc G a ∧ ex_val G c = ex_val G a)" ex_rf_at)
				(tr #"imm_wf G → related (ex_po G) c a ∧ related (ex_po G) a b → related (ex_po G) c b" pa_trans)
				(nl #"imm_wf G ∧ imm_consistent G → c ∈ ex_W G ∧ (related (ex_po G) c b ∧ b ∈ raw_barrier G) → ¬ reaches (union_class (imm_ar G) (imm_addr G)) b c" raw_no_loop)
				(k1 #"raw_consistent G → (related (ex_po G) a b ∧ b ∈ raw_barrier G) ∧ reaches (union_class (imm_ar G) (imm_addr G)) b c → related (ex_rf G) c a → c ∈ ex_W G ∧ ¬ related (ex_po G) c a" (by taut ci cw we ra tr nl))
				(e1 #"related (imm_rfe G) c a ↔ related (ex_rf G) c a ∧ ¬ related (ex_po G) c a" related_imm_external)
				(s1 #"imm_rfe G ⊆ imm_ar G" imm_rfe_sub_ar)
				(m1 #"imm_rfe G ⊆ imm_ar G → related (imm_rfe G) c a → related (imm_ar G) c a" related_sub)
				(bb #"b ∈ raw_barrier G ↔ b ∈ imm_Wrel G ∨ b ∈ imm_Frel G" in_raw_barrier)
				(bf #"b ∈ imm_Frel G ↔ b ∈ ex_F G ∧ at_least_rel (ex_ord G b)" in_imm_Frel)
				(bo #"related (imm_bob G) a b ↔ (related (ex_po G) a b ∧ b ∈ imm_Wrel G) ∨ (a ∈ imm_Racq G ∧ related (ex_po G) a b) ∨ (related (ex_po G) a b ∧ b ∈ ex_F G) ∨ (a ∈ ex_F G ∧ related (ex_po G) a b) ∨ (a ∈ imm_Wrel G ∧ (related (ex_po_loc G) a b ∧ b ∈ ex_W G))" related_imm_bob)
				(s2 #"imm_bob G ⊆ imm_ar G" imm_bob_sub_ar)
				(m2 #"imm_bob G ⊆ imm_ar G → related (imm_bob G) a b → related (imm_ar G) a b" related_sub)
				(k2 #"related (ex_po G) a b ∧ b ∈ raw_barrier G → related (imm_ar G) a b" (by taut bb bf bo s2 m2))
				(cb #"related (imm_ar G) c a → related (closure (imm_ar G)) c a" related_closure_base)
				(cs #"related (closure (imm_ar G)) c a ∧ related (imm_ar G) a b → related (closure (imm_ar G)) c b" related_closure_step)
				(ct #"related (closure (imm_ar G)) c b ∧ related (closure (imm_ar G)) b c → related (closure (imm_ar G)) c c" related_closure_trans)
				(ce #"b = c → (related (closure (imm_ar G)) c b ↔ related (closure (imm_ar G)) c c)" (by congr))
				(k3 #"related (imm_ar G) c a ∧ related (imm_ar G) a b → b = c ∨ related (closure (imm_ar G)) b c → related (closure (imm_ar G)) c c" (by taut cb cs ct ce))
				(pa #"imm_wf G → reaches (union_class (imm_ar G) (imm_addr G)) b c ∧ (c ∈ ex_W G ∨ c ∈ ex_F G) → b = c ∨ related (closure (imm_ar G)) b c" imm_ar_addr_ar)
				(ac #"imm_consistent G → ¬ related (closure (imm_ar G)) c c" imm_ar_acyclic)
				(by taut ci cw k1 e1 s1 m1 k2 k3 pa ac)))
		(theorem F pub raw_seen_no_rf ((G class) (a c set)) #"raw_consistent G → related (raw_seen G) a c → ¬ related (ex_rf G) c a"
			(proof
				(ci #"raw_consistent G → imm_consistent G" raw_consistent_imm)
				(co #"imm_consistent G → related (imm_hb G) a c → ¬ c = a ∧ ¬ related (imm_eco G) c a" imm_coherent_at)
				(u1 #"related (imm_eco G) c a ↔ related (union_class (ex_rf G) (compose (ex_mo G) (optional (ex_rf G)))) c a ∨ related (compose (ex_fr G) (optional (ex_rf G))) c a" related_union)
				(u2 #"related (union_class (ex_rf G) (compose (ex_mo G) (optional (ex_rf G)))) c a ↔ related (ex_rf G) c a ∨ related (compose (ex_mo G) (optional (ex_rf G))) c a" related_union)
				(k1 #"raw_consistent G → related (imm_hb G) a c → ¬ related (ex_rf G) c a" (by taut ci co u1 u2))
				(u3 #"related (raw_seen G) a c ↔ related (imm_hb G) a c ∨ related (compose (ex_po G) (compose (identity_on (raw_barrier G)) (star (union_class (imm_ar G) (imm_addr G))))) a c" related_union)
				(c1 #"related (compose (ex_po G) (compose (identity_on (raw_barrier G)) (star (union_class (imm_ar G) (imm_addr G))))) a c ↔ ∃ z (related (ex_po G) a z ∧ related (compose (identity_on (raw_barrier G)) (star (union_class (imm_ar G) (imm_addr G)))) z c)" (!! related_compose z))
				(p2 #"related (compose (identity_on (raw_barrier G)) (star (union_class (imm_ar G) (imm_addr G)))) z c ↔ z ∈ raw_barrier G ∧ related (star (union_class (imm_ar G) (imm_addr G))) z c" related_identity_compose)
				(s3 #"related (star (union_class (imm_ar G) (imm_addr G))) z c ↔ reaches (union_class (imm_ar G) (imm_addr G)) z c" related_star)
				(l1 #"raw_consistent G → (related (ex_po G) a z ∧ z ∈ raw_barrier G) ∧ reaches (union_class (imm_ar G) (imm_addr G)) z c → ¬ related (ex_rf G) c a" rs_published_no_rf)
				(k2 #"raw_consistent G ∧ related (ex_rf G) c a → (related (ex_po G) a z ∧ related (compose (identity_on (raw_barrier G)) (star (union_class (imm_ar G) (imm_addr G)))) z c → ¬ T.)" (by taut p2 s3 l1))
				(k3 #"raw_consistent G ∧ related (ex_rf G) c a → (∃ z (related (ex_po G) a z ∧ related (compose (identity_on (raw_barrier G)) (star (union_class (imm_ar G) (imm_addr G)))) z c) → ¬ T.)" (!! opsElim z k2))
				(by taut k1 u3 c1 k3)))
		(theorem F pub raw_mixed_of ((G O class) (a b set)) #"raw_mixed_at G O a b → raw_mixed G O"
			(proof (h #"raw_mixed_at G O a b → raw_mixed_at G O a b" Lid) (by exi h a b)))
		(theorem F pub raw_stale_of ((G O class) (a b set)) #"raw_stale_at G O a b → raw_stale G O"
			(proof (h #"raw_stale_at G O a b → raw_stale_at G O a b" Lid) (by exi h a b)))
		(theorem F pub raw_reuse_consistent ((G O class)) #"raw_reuse G O → raw_consistent G"
			(proof (u #"raw_reuse G O ↔ raw_consistent G ∧ (raw_mixed G O ∨ raw_stale G O)" Lbiid) (by taut u)))
		(theorem F pub raw_fresh_between ((G O class) (a b set) (bound v set))
			#"¬ raw_stale G O → ((raw_own G a ∧ a ∈ ex_W G) ∧ (raw_own G b ∧ b ∈ ex_R G)) ∧ raw_overlap O (ex_loc G a) (ex_loc G b) ∧ related (raw_seen G) a b → ∃ v ((v ∈ ex_W G ∧ ex_loc G v = ex_loc G b) ∧ (related (raw_seen G) a v ∧ related (raw_seen G) v b))"
			(proof
				(s #"raw_stale_at G O a b → raw_stale G O" raw_stale_of)
				(u #"raw_stale_at G O a b ↔ ((raw_own G a ∧ a ∈ ex_W G) ∧ (raw_own G b ∧ b ∈ ex_R G)) ∧ raw_overlap O (ex_loc G a) (ex_loc G b) ∧ related (raw_seen G) a b ∧ ¬ ∃ v ((v ∈ ex_W G ∧ ex_loc G v = ex_loc G b) ∧ (related (raw_seen G) a v ∧ related (raw_seen G) v b))" Lbiid)
				(by taut s u)))
		(theorem F pub raw_mixed_ordered ((G O class) (a b set))
			#"¬ raw_mixed G O → (raw_own G a ∧ raw_own G b) ∧ (a ∈ ex_W G ∨ b ∈ ex_W G) ∧ raw_overlap O (ex_loc G a) (ex_loc G b) → related (raw_seen G) a b ∨ related (raw_seen G) b a"
			(proof
				(s #"raw_mixed_at G O a b → raw_mixed G O" raw_mixed_of)
				(u #"raw_mixed_at G O a b ↔ (raw_own G a ∧ raw_own G b) ∧ (a ∈ ex_W G ∨ b ∈ ex_W G) ∧ raw_overlap O (ex_loc G a) (ex_loc G b) ∧ (¬ related (raw_seen G) a b ∧ ¬ related (raw_seen G) b a)" Lbiid)
				(by taut s u)))
		(theorem F pub raw_published_no_mix ((G O class) (a b c set))
			#"related (ex_po G) a b ∧ b ∈ raw_barrier G → reaches (union_class (imm_ar G) (imm_addr G)) b c → ¬ raw_mixed_at G O a c"
			(proof
				(p #"related (ex_po G) a b ∧ b ∈ raw_barrier G → reaches (union_class (imm_ar G) (imm_addr G)) b c → related (raw_seen G) a c" raw_seen_published)
				(u #"raw_mixed_at G O a c ↔ (raw_own G a ∧ raw_own G c) ∧ (a ∈ ex_W G ∨ c ∈ ex_W G) ∧ raw_overlap O (ex_loc G a) (ex_loc G c) ∧ (¬ related (raw_seen G) a c ∧ ¬ related (raw_seen G) c a)" Lbiid)
				(by taut p u)))
		(theorem F pub raw_published_fresh ((G O class) (a b c w set))
			#"(related (ex_po G) a w ∧ related (ex_po G) w b) ∧ b ∈ raw_barrier G ∧ (w ∈ ex_W G ∧ ex_loc G w = ex_loc G c) → reaches (union_class (imm_ar G) (imm_addr G)) b c → ¬ raw_stale_at G O a c"
			(proof
				(h #"related (ex_po G) a w → related (imm_hb G) a w" imm_hb_po)
				(s1 #"related (imm_hb G) a w → related (raw_seen G) a w" raw_seen_hb)
				(p #"related (ex_po G) w b ∧ b ∈ raw_barrier G → reaches (union_class (imm_ar G) (imm_addr G)) b c → related (raw_seen G) w c" raw_seen_published)
				(e0 #"(w ∈ ex_W G ∧ ex_loc G w = ex_loc G c) ∧ (related (raw_seen G) a w ∧ related (raw_seen G) w c) → (w ∈ ex_W G ∧ ex_loc G w = ex_loc G c) ∧ (related (raw_seen G) a w ∧ related (raw_seen G) w c)" Lid)
				(e1 #"(w ∈ ex_W G ∧ ex_loc G w = ex_loc G c) ∧ (related (raw_seen G) a w ∧ related (raw_seen G) w c) → ∃ v ((v ∈ ex_W G ∧ ex_loc G v = ex_loc G c) ∧ (related (raw_seen G) a v ∧ related (raw_seen G) v c))" (by exi e0 w))
				(u #"raw_stale_at G O a c ↔ ((raw_own G a ∧ a ∈ ex_W G) ∧ (raw_own G c ∧ c ∈ ex_R G)) ∧ raw_overlap O (ex_loc G a) (ex_loc G c) ∧ related (raw_seen G) a c ∧ ¬ ∃ v ((v ∈ ex_W G ∧ ex_loc G v = ex_loc G c) ∧ (related (raw_seen G) a v ∧ related (raw_seen G) v c))" Lbiid)
				(by taut h s1 p e1 u)))
		(theorem F pub raw_apart_no_reuse ((G O class) (bound x y set))
			#"∀ x ∀ y (raw_own G x ∧ raw_own G y → ¬ raw_overlap O (ex_loc G x) (ex_loc G y)) → ¬ raw_reuse G O"
			(proof
				(h #"∀ x ∀ y (raw_own G x ∧ raw_own G y → ¬ raw_overlap O (ex_loc G x) (ex_loc G y)) → ∀ x ∀ y (raw_own G x ∧ raw_own G y → ¬ raw_overlap O (ex_loc G x) (ex_loc G y))" Lid)
				(i #"∀ x ∀ y (raw_own G x ∧ raw_own G y → ¬ raw_overlap O (ex_loc G x) (ex_loc G y)) → (raw_own G a ∧ raw_own G b → ¬ raw_overlap O (ex_loc G a) (ex_loc G b))" (by inst h a b))
				(um #"raw_mixed_at G O a b ↔ (raw_own G a ∧ raw_own G b) ∧ (a ∈ ex_W G ∨ b ∈ ex_W G) ∧ raw_overlap O (ex_loc G a) (ex_loc G b) ∧ (¬ related (raw_seen G) a b ∧ ¬ related (raw_seen G) b a)" Lbiid)
				(us #"raw_stale_at G O a b ↔ ((raw_own G a ∧ a ∈ ex_W G) ∧ (raw_own G b ∧ b ∈ ex_R G)) ∧ raw_overlap O (ex_loc G a) (ex_loc G b) ∧ related (raw_seen G) a b ∧ ¬ ∃ v ((v ∈ ex_W G ∧ ex_loc G v = ex_loc G b) ∧ (related (raw_seen G) a v ∧ related (raw_seen G) v b))" Lbiid)
				(k1 #"∀ x ∀ y (raw_own G x ∧ raw_own G y → ¬ raw_overlap O (ex_loc G x) (ex_loc G y)) → raw_mixed_at G O a b → ¬ T." (by taut i um))
				(k2 #"∀ x ∀ y (raw_own G x ∧ raw_own G y → ¬ raw_overlap O (ex_loc G x) (ex_loc G y)) → raw_stale_at G O a b → ¬ T." (by taut i us))
				(e1 #"∀ x ∀ y (raw_own G x ∧ raw_own G y → ¬ raw_overlap O (ex_loc G x) (ex_loc G y)) → ∃ a ∃ b raw_mixed_at G O a b → ¬ T." (!! opsElim a (!! opsElim b k1)))
				(e2 #"∀ x ∀ y (raw_own G x ∧ raw_own G y → ¬ raw_overlap O (ex_loc G x) (ex_loc G y)) → ∃ a ∃ b raw_stale_at G O a b → ¬ T." (!! opsElim a (!! opsElim b k2)))
				(dm #"raw_mixed G O ↔ ∃ a ∃ b raw_mixed_at G O a b" Lbiid)
				(ds #"raw_stale G O ↔ ∃ a ∃ b raw_stale_at G O a b" Lbiid)
				(by taut e1 e2 dm ds (raw_reuse G O))))))
