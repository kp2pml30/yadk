(define-library (backend baseline proof raw-elf-endpoint)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw cutinduction) F) model/yair/raw/cutinduction:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-endpoint"))
		(import-unit F model/yair/raw/cutinduction:F)

		(theorem F rbe_endpointCut ((P M class) (l b z s m h set) (bound w n set))
			#"z = pair s (pair m h) → yc_reached P l M b z → ∃ w ∃ n yc_cut P l M b s w n"
			(proof
				(eq #"z = pair s (pair m h) → z = pair u (pair v j) → s = u ∧ m = v ∧ h = j" yd_same_source)
				(cg #"s = u → (yc_cut P l M b s w n ↔ yc_cut P l M b u w n)" (by subst))
				(!! opsElim u @ !! opsElim v @ !! opsElim j @ !! eximd w @ !! eximd n @ exp
					@ mpbird (Lsyl cg (Lsyl anll (sylc eq anl (Lsyl anll anr)))) anrr)))
		(theorem F rbe_endpoint ((P M class) (l t b s m h set) (bound w n set) (hm #"is_set M"))
			#"yc_safe P l M t b → yq_at P l b M s m h → ∃ w ∃ n yc_cut P l M b s w n"
			(proof
				(a #"pr b (pr mz k) ∈ P ∧ q = pair (ym_start k) (pair M mz) → yc_reached P l M b q" (yc_reached_start hm))
				(i #"yc_safe P l M t b → yc_reached P l M b q → reaches (yq_step P l) q z → yc_reached P l M b z" (yc_reached_path hm))
				(r #"z = pair s (pair m h) → yc_reached P l M b z → ∃ w ∃ n yc_cut P l M b s w n" (!! rbe_endpointCut w n))
				(p #"yc_safe P l M t b → (pr b (pr mz k) ∈ P ∧ q = pair (ym_start k) (pair M mz)) ∧ (z = pair s (pair m h) ∧ reaches (yq_step P l) q z) → ∃ w ∃ n yc_cut P l M b s w n" (by taut a i r))
				(!! opsElim k @ !! opsElim q @ !! opsElim z p)))
		(theorem F pub rbe_endpointInv ((P M class) (l t b s m h set) (hm #"is_set M"))
			#"ym_wf P (adjoin_class empty_class (pair t b)) M ∧ yb_layout P l ∧ ¬ ym_ub P (adjoin_class empty_class (pair t b)) M → yq_at P l b M s m h → ym_inv s"
			'(syl6 (!! eex w (!! eex n yc_cut_inv)) (Lsyl (!! rbe_endpoint w n hm) yc_safe_of)))
	))
