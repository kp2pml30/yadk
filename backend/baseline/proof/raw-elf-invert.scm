(define-library (backend baseline proof raw-elf-invert)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw bodies) F) model/yair/raw/bodies:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-invert"))
		(import-unit F model/yair/raw/bodies:F)
		(theorem F rbe_jumpCase ((W L M class) (s u g d c e t n k b a set))
			#"(s = ym_state g d c e t n k ∧ related (ym_step W L M) s u) ∧ (k = yb_jump b a ∨ k = yb_jumpInd b a) → yi_step_jump W L g d c e t n k u"
			'(Lsyl (yi_case_jump Lid) (iand (Lsyl yi_case_of anl) anr)))
		(theorem F rbe_jumpUse ((W L class) (Q wff) (u g d c e t n k b a set) (bound j set)
				(h #"(yb_argsOk g a ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ W) ∧ u = ym_state (yb_args g a) (ym_deps_args d a) c e t n j → Q"))
			#"yi_step_jump W L g d c e t n k u ∧ k = yb_jump b a → Q"
			(proof (by cases (open yi_step_jump) h)))
		(theorem F rbe_indUse ((W L class) (Q wff) (u g d c e t n k b a set) (bound j w set)
				(h #"(yb_argsOk g a ∧ (yb_at g b (yb_code (yb_types (yb_args g a))) w ∧ yb_blockAt W L (yb_types (yb_args g a)) w j)) ∧ u = ym_state (yb_args g a) (ym_deps_args d a) (union_class c (ym_deps d b)) e t n j → Q"))
			#"yi_step_jump W L g d c e t n k u ∧ k = yb_jumpInd b a → Q"
			(proof (by cases (open yi_step_jump) h)))
		(theorem F pub rbe_invertJump ((W L M class) (s u g d c e t n k b a set) (bound j set))
			#"(s = ym_state g d c e t n k ∧ related (ym_step W L M) s u) ∧ k = yb_jump b a → ∃ j ((yb_argsOk g a ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ W) ∧ u = ym_state (yb_args g a) (ym_deps_args d a) c e t n j)"
			(proof
				(p #"((yb_argsOk g a ∧ pr b (pr (yb_types (yb_args g a)) j1) ∈ W) ∧ u = ym_state (yb_args g a) (ym_deps_args d a) c e t n j1) → ∃ j ((yb_argsOk g a ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ W) ∧ u = ym_state (yb_args g a) (ym_deps_args d a) c e t n j)" (by builds))
				(Lsyl (!! rbe_jumpUse j1 p) (iand (Lsyl rbe_jumpCase (iand anl (orld anr))) anr))))
		(theorem F pub rbe_invertInd ((W L M class) (s u g d c e t n k b a set) (bound j w set))
			#"(s = ym_state g d c e t n k ∧ related (ym_step W L M) s u) ∧ k = yb_jumpInd b a → ∃ j ∃ w ((yb_argsOk g a ∧ (yb_at g b (yb_code (yb_types (yb_args g a))) w ∧ yb_blockAt W L (yb_types (yb_args g a)) w j)) ∧ u = ym_state (yb_args g a) (ym_deps_args d a) (union_class c (ym_deps d b)) e t n j)"
			(proof
				(p #"((yb_argsOk g a ∧ (yb_at g b (yb_code (yb_types (yb_args g a))) w1 ∧ yb_blockAt W L (yb_types (yb_args g a)) w1 j1)) ∧ u = ym_state (yb_args g a) (ym_deps_args d a) (union_class c (ym_deps d b)) e t n j1) → ∃ j ∃ w ((yb_argsOk g a ∧ (yb_at g b (yb_code (yb_types (yb_args g a))) w ∧ yb_blockAt W L (yb_types (yb_args g a)) w j)) ∧ u = ym_state (yb_args g a) (ym_deps_args d a) (union_class c (ym_deps d b)) e t n j)" (by builds))
				(Lsyl (!! rbe_indUse j1 w1 p) (iand (Lsyl rbe_jumpCase (iand anl (orrd anr))) anr))))
	))
