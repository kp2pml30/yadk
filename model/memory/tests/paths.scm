(define-library (model memory tests paths)
	(import (owl toplevel)
		(core file)
		(prefix (only (model memory raw paths) F) model/memory/raw/paths:))
	(export F)
	(begin
		(define F (unit "model/memory/tests/paths"))
		(import-unit F model/memory/raw/paths:F)
		(theorem F pub fence_hb_not_back ((G class) (x y set))
			#"imm_consistent G → (x ∈ ex_F G ∧ y ∈ ex_F G) ∧ related (imm_hb G) x y → ¬ related (imm_ar G) y x"
			(proof
				(wf #"imm_consistent G → imm_wf G" imm_consistent_wf)
				(fh #"imm_wf G ∧ imm_consistent G → (x ∈ ex_F G ∧ y ∈ ex_F G) ∧ related (imm_hb G) x y → related (closure (imm_ar G)) x y" imm_fence_hb_ar)
				(cs #"related (closure (imm_ar G)) x y ∧ related (imm_ar G) y x → related (closure (imm_ar G)) x x" related_closure_step)
				(ac #"imm_consistent G → ¬ related (closure (imm_ar G)) x x" imm_ar_acyclic)
				(by taut wf fh cs ac)))
		(theorem F pub barrier_no_addr_back ((G class) (u v w set))
			#"raw_consistent G → u ∈ ex_W G ∧ (related (ex_po G) u v ∧ v ∈ raw_barrier G) → ¬ (related (imm_ar G) v w ∧ related (imm_addr G) w u)"
			(proof
				(ci #"raw_consistent G → imm_consistent G" raw_consistent_imm)
				(wf #"imm_consistent G → imm_wf G" imm_consistent_wf)
				(r0 #"reaches (union_class (imm_ar G) (imm_addr G)) v v" reaches_refl)
				(u1 #"related (union_class (imm_ar G) (imm_addr G)) v w ↔ related (imm_ar G) v w ∨ related (imm_addr G) v w" related_union)
				(u2 #"related (union_class (imm_ar G) (imm_addr G)) w u ↔ related (imm_ar G) w u ∨ related (imm_addr G) w u" related_union)
				(s1 #"reaches (union_class (imm_ar G) (imm_addr G)) v v ∧ related (union_class (imm_ar G) (imm_addr G)) v w → reaches (union_class (imm_ar G) (imm_addr G)) v w" reaches_step)
				(s2 #"reaches (union_class (imm_ar G) (imm_addr G)) v w ∧ related (union_class (imm_ar G) (imm_addr G)) w u → reaches (union_class (imm_ar G) (imm_addr G)) v u" reaches_step)
				(nl #"imm_wf G ∧ imm_consistent G → u ∈ ex_W G ∧ (related (ex_po G) u v ∧ v ∈ raw_barrier G) → ¬ reaches (union_class (imm_ar G) (imm_addr G)) v u" raw_no_loop)
				(by taut ci wf r0 u1 u2 s1 s2 nl)))))
