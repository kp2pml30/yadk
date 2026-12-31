(define-library (backend baseline proof raw-elf-next)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx lib context) an)
		(prefix (only (backend baseline proof raw-elf-invert) F) backend/baseline/proof/raw-elf-invert:)
		(prefix (only (backend baseline proof raw-elf-rejoin) F) backend/baseline/proof/raw-elf-rejoin:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-next"))
		(import-unit F backend/baseline/proof/raw-elf-invert:F)
		(import-unit F backend/baseline/proof/raw-elf-rejoin:F)

		# Transport the entire inversion before reentry adds the code witness
		(theorem F rbe_sxArgsSet ((X class)) #"xSet (sxd_from1 (sxd_nats X))" '(ax_mp sxd_spSet sxd_from1Set))
		(define (lift at cg)
			`(!! opsUse b (La1i hb) @ !! opsUse a (La1i ha) @ Lmpd anll @ mpbii ,at @ Lsyl ,cg @ iand anlr anr))
		(theorem F rbe_sxJumpEq ((W L M B A C D class) (s u g d c e t n k set) (bound j set))
			#"B = C ∧ A = D → (((s = ym_state g d c e t n k ∧ related (ym_step W L M) s u) ∧ k = yb_jump B A → ∃ j ((yb_argsOk g A ∧ pr B (pr (yb_types (yb_args g A)) j) ∈ W) ∧ u = ym_state (yb_args g A) (ym_deps_args d A) c e t n j)) ↔ ((s = ym_state g d c e t n k ∧ related (ym_step W L M) s u) ∧ k = yb_jump C D → ∃ j ((yb_argsOk g D ∧ pr C (pr (yb_types (yb_args g D)) j) ∈ W) ∧ u = ym_state (yb_args g D) (ym_deps_args d D) c e t n j)))" (proof (by congr)))
		(theorem F rbe_sxJump ((W L M B A class) (s u g d c e t n k set) (bound j set) (hb #"xSet B") (ha #"xSet A"))
			#"(s = ym_state g d c e t n k ∧ related (ym_step W L M) s u) ∧ k = yb_jump B A → ∃ j ((yb_argsOk g A ∧ pr B (pr (yb_types (yb_args g A)) j) ∈ W) ∧ u = ym_state (yb_args g A) (ym_deps_args d A) c e t n j)"
			(lift '(!! rbe_invertJump j) '(!! rbe_sxJumpEq j)))
		(theorem F rbe_sxIndEq ((W L M B A C D class) (s u g d c e t n k set) (bound j w set))
			#"B = C ∧ A = D → (((s = ym_state g d c e t n k ∧ related (ym_step W L M) s u) ∧ k = yb_jumpInd B A → ∃ j ∃ w ((yb_argsOk g A ∧ (yb_at g B (yb_code (yb_types (yb_args g A))) w ∧ yb_blockAt W L (yb_types (yb_args g A)) w j)) ∧ u = ym_state (yb_args g A) (ym_deps_args d A) (union_class c (ym_deps d B)) e t n j)) ↔ ((s = ym_state g d c e t n k ∧ related (ym_step W L M) s u) ∧ k = yb_jumpInd C D → ∃ j ∃ w ((yb_argsOk g D ∧ (yb_at g C (yb_code (yb_types (yb_args g D))) w ∧ yb_blockAt W L (yb_types (yb_args g D)) w j)) ∧ u = ym_state (yb_args g D) (ym_deps_args d D) (union_class c (ym_deps d C)) e t n j)))" (proof (by congr)))
		(theorem F rbe_sxInd ((W L M B A class) (s u g d c e t n k set) (bound j w set) (hb #"xSet B") (ha #"xSet A"))
			#"(s = ym_state g d c e t n k ∧ related (ym_step W L M) s u) ∧ k = yb_jumpInd B A → ∃ j ∃ w ((yb_argsOk g A ∧ (yb_at g B (yb_code (yb_types (yb_args g A))) w ∧ yb_blockAt W L (yb_types (yb_args g A)) w j)) ∧ u = ym_state (yb_args g A) (ym_deps_args d A) (union_class c (ym_deps d B)) e t n j)"
			(lift '(!! rbe_invertInd j w) '(!! rbe_sxIndEq j w)))

		(define (next names step join row edge)
			`(Lmpd ,step
				,(foldr (λ (x p) `(!! eximd ,x ,p))
					`(exp (Lmpd (Lsyl ,join (iand ,(an 'l 'l 'l) ,row))
						(!! eximd z @ !! eximd v @ !! eximd i @ exp @ iand
							(iand (iand ,(an 'l 'r 'l 'l) ,(an 'r 'r 'l 'l)) ,(an 'l 'r 'r))
							(iand (iand ,(an 'r 'l 'l) ,edge) (iand ,(an 'r 'r 'l 'r) ,(an 'r 'r 'r)))))) names)))
		(theorem F pub rbe_nextJump ((W E L Ls Z M X Y class) (s u g d c e t n k w set) (bound j z v i set))
			#"((yb_layout W L ∧ rbe_rows W E L Ls Z) ∧ (s = ym_state g d c e t n k ∧ related (ym_step W L M) s u)) ∧ (k = yb_jump (natv Y) (sxd_from1 (sxd_nats X)) ∧ rbe_target W L Ls Z Y w) → ∃ j ∃ z ∃ v ∃ i (((yb_argsOk g (sxd_from1 (sxd_nats X)) ∧ rbe_sig v (yb_types (yb_args g (sxd_from1 (sxd_nats X))))) ∧ u = ym_state (yb_args g (sxd_from1 (sxd_nats X))) (ym_deps_args d (sxd_from1 (sxd_nats X))) c e t n j) ∧ ((z = yb_types (yb_args g (sxd_from1 (sxd_nats X))) ∧ (pr (natv Y) (pr (yb_types (yb_args g (sxd_from1 (sxd_nats X)))) j) ∈ W ∧ pr (natv Y) w ∈ L)) ∧ ((pNat i ∧ w = x_addr i) ∧ rbe_Code W E L Ls Z j (bl_enter v) (ab_params v (sx_B1 sx_Z)) i)))"
			(next '(j) '(Lsyl (!! rbe_sxJump j sxd_natvSet rbe_sxArgsSet) (iand anlr anrl))
				'(!! rbe_rejoin z v i rbe_sxArgsSet) `(iand ,(an 'l 'r 'r) ,(an 'r 'l 'r))
				`(iand ,(an 'l 'r 'l 'r) ,(an 'r 'l 'r))))
		(theorem F pub rbe_nextInd ((W E L Ls Z M X Y class) (s u g d c e t n k set) (bound j w z v i set))
			#"((yb_layout W L ∧ rbe_rows W E L Ls Z) ∧ (s = ym_state g d c e t n k ∧ related (ym_step W L M) s u)) ∧ k = yb_jumpInd (natv Y) (sxd_from1 (sxd_nats X)) → ∃ j ∃ w ∃ z ∃ v ∃ i (((yb_argsOk g (sxd_from1 (sxd_nats X)) ∧ rbe_sig v (yb_types (yb_args g (sxd_from1 (sxd_nats X))))) ∧ u = ym_state (yb_args g (sxd_from1 (sxd_nats X))) (ym_deps_args d (sxd_from1 (sxd_nats X))) (union_class c (ym_deps d (natv Y))) e t n j) ∧ ((z = yb_types (yb_args g (sxd_from1 (sxd_nats X))) ∧ (yb_at g (natv Y) (yb_code z) w ∧ yb_blockAt W L (yb_types (yb_args g (sxd_from1 (sxd_nats X)))) w j)) ∧ ((pNat i ∧ w = x_addr i) ∧ rbe_Code W E L Ls Z j (bl_enter v) (ab_params v (sx_B1 sx_Z)) i)))"
			(next '(j w) '(Lsyl (!! rbe_sxInd j w sxd_natvSet rbe_sxArgsSet) (iand anlr anr))
				'(!! rbe_rejoinInd z v i rbe_sxArgsSet) (an 'r 'l 'r)
				`(iand ,(an 'r 'l 'r) ,(an 'l 'r 'l 'r 'r))))
	))
