(define-library (backend baseline proof raw-elf-rejoin)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-rows) F) backend/baseline/proof/raw-elf-rows:)
		(prefix (only (backend amd64-baseline proof hops) F) backend/amd64-baseline/proof/hops:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-rejoin"))
		(import-unit F backend/baseline/proof/raw-elf-rows:F)
		(import-unit F backend/amd64-baseline/proof/hops:F)

		(theorem F rbe_argsSetEq ((G A B class)) #"A = B → (xSet (yb_args G A) ↔ xSet (yb_args G B))" (proof (by congr)))
		(theorem F rbe_rejoinSet ((g set) (A class)) #"xSet A → xSet (yb_types (yb_args g A))"
			'(Lsyl abj_typesSet (!! opsUse a Lid (mpbid (Lsyl rbe_argsSetEq anr) (La1i (! abj_argsSet a g))))))
		(theorem F rbe_targetLabel ((W L Ls Z Y V class)) #"rbe_target W L Ls Z Y V → pr (natv Y) V ∈ L"
			(with-dummies (b) 'anlr))
		(theorem F rbe_labelEq ((W L V T J B D class))
			#"B = D → ((pr B V ∈ L ∧ pr B (pr T J) ∈ W) ↔ (pr D V ∈ L ∧ pr D (pr T J) ∈ W))" (proof (by congr)))
		(theorem F rbe_targetAt ((W L Ls Z Y V T J class))
			#"rbe_target W L Ls Z Y V ∧ pr (natv Y) (pr T J) ∈ W → yb_blockAt W L T V J"
			'(!! xPut b (! sxd_natvSet Y) (mpbird (Lsyl rbe_labelEq anr) (iand (Lsyl rbe_targetLabel anll) anlr))))
		(theorem F rbe_bindingEq ((G B V S T class))
			#"S = T → (yb_at G B (yb_code S) V ↔ yb_at G B (yb_code T) V)" (proof (by congr)))

		(define (rejoin block link)
			(let ((types '(ax_mp ha (! rbe_rejoinSet g A))))
				`(!! xPut s ,types @ Lmpd
					(Lsyl (!! rbe_reentry u i ,types xSetS xSetS) (iand anll ,block))
					(!! eximd u @ !! eximd i @ exp @ iand (iand anlr (anwl ,link)) anr))))
		(theorem F pub rbe_rejoin ((W E L Ls Z Y A class) (g w j set) (bound s u i set) (ha #"xSet A"))
			#"(yb_layout W L ∧ rbe_rows W E L Ls Z) ∧ (rbe_target W L Ls Z Y w ∧ pr (natv Y) (pr (yb_types (yb_args g A)) j) ∈ W) → ∃ s ∃ u ∃ i ((s = yb_types (yb_args g A) ∧ pr (natv Y) w ∈ L) ∧ ((rbe_sig u (yb_types (yb_args g A)) ∧ (pNat i ∧ w = x_addr i)) ∧ rbe_Code W E L Ls Z j (bl_enter u) (ab_params u (sx_B1 sx_Z)) i))"
			(rejoin '(Lsyl rbe_targetAt anlr) '(Lsyl rbe_targetLabel (Lsyl anl anlr))))
		(theorem F pub rbe_rejoinInd ((W E L Ls Z B A class) (g w j set) (bound s u i set) (ha #"xSet A"))
			#"(yb_layout W L ∧ rbe_rows W E L Ls Z) ∧ (yb_at g B (yb_code (yb_types (yb_args g A))) w ∧ yb_blockAt W L (yb_types (yb_args g A)) w j) → ∃ s ∃ u ∃ i ((s = yb_types (yb_args g A) ∧ yb_at g B (yb_code s) w) ∧ ((rbe_sig u (yb_types (yb_args g A)) ∧ (pNat i ∧ w = x_addr i)) ∧ rbe_Code W E L Ls Z j (bl_enter u) (ab_params u (sx_B1 sx_Z)) i))"
			(rejoin '(Lsyl anr anlr) '(mpbird (Lsyl rbe_bindingEq anr) (Lsyl anl anlr))))
	))
