(define-library (model yair raw cutinduction)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw cutstart) F) model/yair/raw/cutstart:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/cutinduction"))
		(import-unit F model/yair/raw/cutstart:F)
		# Each sequential step preserves the existence of a cut
		(theorem F yc_reached_path ((P M class) (l t b q z set) (hm #"is_set M"))
			#"yc_safe P l M t b → yc_reached P l M b q → reaches (yq_step P l) q z → yc_reached P l M b z"
			(proof
				(mq #"q ∈ {v | yc_reached P l M b v} ↔ yc_reached P l M b q" (!! in_abs v (by subst)))
				(mx #"x ∈ {v | yc_reached P l M b v} ↔ yc_reached P l M b x" (!! in_abs v (by subst)))
				(my #"y ∈ {v | yc_reached P l M b v} ↔ yc_reached P l M b y" (!! in_abs v (by subst)))
				(mz1 #"z ∈ {v | yc_reached P l M b v} ↔ yc_reached P l M b z" (!! in_abs v (by subst)))
				(s #"yc_safe P l M t b → yc_reached P l M b x → related (yq_step P l) x y → yc_reached P l M b y" (yc_reached_step hm))
				(f #"yc_safe P l M t b → x ∈ {v | yc_reached P l M b v} ∧ related (yq_step P l) x y → y ∈ {v | yc_reached P l M b v}" (by taut mx my s))
				(g #"yc_safe P l M t b → ∀ x ∀ y (x ∈ {v | yc_reached P l M b v} ∧ related (yq_step P l) x y → y ∈ {v | yc_reached P l M b v})" (!! iald x (!! iald y f)))
				(i #"q ∈ {v | yc_reached P l M b v} → ∀ x ∀ y (x ∈ {v | yc_reached P l M b v} ∧ related (yq_step P l) x y → y ∈ {v | yc_reached P l M b v}) → reaches (yq_step P l) q z → z ∈ {v | yc_reached P l M b v}" (!! reaches_induction x y))
				(by taut mq mz1 g i)))
		(theorem F yc_reached_trace ((P M class) (l t b z s m h set) (hm #"is_set M"))
			#"yc_safe P l M t b → z = pair s (pair m h) → yc_reached P l M b z → h ∈ ym_traces P (adjoin_class empty_class (pair t b)) M"
			(proof
				(e #"yc_reached P l M b z → ∃ u ∃ v ∃ j ∃ w ∃ n (z = pair u (pair v j) ∧ yq_at P l b M u v j ∧ yc_cut P l M b u w n)" (!! yc_reached_elim u v j w n))
				(d #"z = pair s (pair m h) → z = pair u (pair v j) → s = u ∧ m = v ∧ h = j" yd_same_source)
				(c #"h = j → (h ∈ ym_traces P (adjoin_class empty_class (pair t b)) M ↔ j ∈ ym_traces P (adjoin_class empty_class (pair t b)) M)" (by congr))
				(r #"yc_safe P l M t b → yc_cut P l M b u w n → yq_at P l b M u v j → j ∈ ym_traces P (adjoin_class empty_class (pair t b)) M" (yc_cut_trace hm))
				(p #"z = pair u (pair v j) ∧ yq_at P l b M u v j ∧ yc_cut P l M b u w n → yc_safe P l M t b → z = pair s (pair m h) → h ∈ ym_traces P (adjoin_class empty_class (pair t b)) M" (by taut d c r))
				(a #"yc_reached P l M b z → yc_safe P l M t b → z = pair s (pair m h) → h ∈ ym_traces P (adjoin_class empty_class (pair t b)) M" (Lsyl (!! eex u (!! eex v (!! eex j (!! eex w (!! eex n p))))) e))
				(by taut a)))
		(theorem F yc_safe_trace ((P M class) (l t b s m h set) (hm #"is_set M"))
			#"yc_safe P l M t b → yq_at P l b M s m h → h ∈ ym_traces P (adjoin_class empty_class (pair t b)) M"
			(proof
				(a #"pr b (pr mz k) ∈ P ∧ q = pair (ym_start k) (pair M mz) → yc_reached P l M b q" (yc_reached_start hm))
				(i #"yc_safe P l M t b → yc_reached P l M b q → reaches (yq_step P l) q z → yc_reached P l M b z" (yc_reached_path hm))
				(r #"yc_safe P l M t b → z = pair s (pair m h) → yc_reached P l M b z → h ∈ ym_traces P (adjoin_class empty_class (pair t b)) M" (yc_reached_trace hm))
				(p #"yc_safe P l M t b → (pr b (pr mz k) ∈ P ∧ q = pair (ym_start k) (pair M mz)) ∧ (z = pair s (pair m h) ∧ reaches (yq_step P l) q z) → h ∈ ym_traces P (adjoin_class empty_class (pair t b)) M" (by taut a i r))
				(!! opsElim k (!! opsElim q (!! opsElim z p)))))
	))
