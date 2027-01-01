(define-library (backend baseline proof loop-end-graph)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof loop-state) F) backend/baseline/proof/loop-state:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-graph"))
		(import-unit F backend/baseline/proof/loop-state:F)

		(theorem F lce_graph_mem ((L Z class) (p set) (bound j set))
			#"p ∈ lc_labels L Z ↔ ∃ j ((sx_isNat j ∧ paLT (natv j) (natv Z)) ∧ p = pair (natv j) (natv (bl_address (ab_quad_at L j))))"
			(proof (by member)))
		(theorem F lce_graph_pair ((L Z class) (b v set) (bound j set))
			#"pair b v ∈ lc_labels L Z ↔ ∃ j ((sx_isNat j ∧ paLT (natv j) (natv Z)) ∧ pair b v = pair (natv j) (natv (bl_address (ab_quad_at L j))))"
			(proof
				(c #"p = pair b v → (p ∈ lc_labels L Z ↔ pair b v ∈ lc_labels L Z)" (by congr))
				(!! pair_name p (bitrd (bicomd c) (bitrd (La1i (!! lce_graph_mem j)) (!! exeqd j (aneq2d Teqeq1)))))))
		(theorem F lce_graph_nat ((L J class))
			#"sx_isLabels L ∧ sx_isNat J → pNat (natv J) ∧ pNat (natv (bl_address (ab_quad_at L J)))"
			'(iand (Lsyl natvNat anr) (Lsyl natvNat (Lsyl bl_addressTy (sylc ab_quad_atTy anl anr)))))
		(theorem F pub lce_graph ((L Z class) (b v set) (bound j set))
			#"sx_isLabels L → (pair b v ∈ lc_labels L Z ↔ ∃ j ((sx_isNat j ∧ paLT (natv j) (natv Z)) ∧ (b = natv j ∧ v = natv (bl_address (ab_quad_at L j)))))"
			(proof
				(n #"sx_isLabels L ∧ sx_isNat j → is_set (natv j) ∧ is_set (natv (bl_address (ab_quad_at L j)))"
					(iand (Lsyl yn_number (anld lce_graph_nat)) (Lsyl yn_number (anrd lce_graph_nat))))
				(i #"is_set (natv j) → is_set (natv (bl_address (ab_quad_at L j))) → pair b v = pair (natv j) (natv (bl_address (ab_quad_at L j))) → b = natv j ∧ v = natv (bl_address (ab_quad_at L j))"
					(ax_mp set_is_set (ax_mp set_is_set pair_inj)))
				(e #"b = natv j → v = natv (bl_address (ab_quad_at L j)) → pair b v = pair (natv j) (natv (bl_address (ab_quad_at L j)))" pair_eq)
				(k #"sx_isLabels L → (((sx_isNat j ∧ paLT (natv j) (natv Z)) ∧ pair b v = pair (natv j) (natv (bl_address (ab_quad_at L j)))) ↔ ((sx_isNat j ∧ paLT (natv j) (natv Z)) ∧ (b = natv j ∧ v = natv (bl_address (ab_quad_at L j)))))" (by taut n i e))
				(bitrd (La1i (!! lce_graph_pair j)) (!! exeqd j k))))

		# Both coordinates of every graph element are naturals
		(theorem F lce_graph_element ((A B class) (o p set) (bound x y set))
			#"(zOmega o ∧ p = pair A B) ∧ (pNat A ∧ pNat B) → ∃ x ∃ y (p = pair x y ∧ x ∈ o ∧ y ∈ o)"
			(proof
				(i #"zOmega o → (a ∈ o ↔ finiteNat a)" (bitrd (La1i (bitr set_mem mMember)) (!! omegaFinite a)))
				(j #"zOmega o → (b ∈ o ↔ finiteNat b)" (bitrd (La1i (bitr set_mem mMember)) (!! omegaFinite b)))
				(c #"a = A ∧ b = B → (p = pair a b ↔ p = pair A B)" (by congr anl anr))
				(h #"(((zOmega o ∧ p = pair A B) ∧ (pNat A ∧ pNat B)) ∧ (finiteNat a ∧ a = A)) ∧ (finiteNat b ∧ b = B) → p = pair a b ∧ a ∈ o ∧ b ∈ o" (by taut i j c))
				(k #"(((zOmega o ∧ p = pair A B) ∧ (pNat A ∧ pNat B)) ∧ (finiteNat a ∧ a = A)) ∧ (finiteNat b ∧ b = B) → ∃ x ∃ y (p = pair x y ∧ x ∈ o ∧ y ∈ o)" (by exi h a b))
				(!! opsUseNat a anrl (!! opsUseNat b (Lsyl anrr anl) k))))
		(theorem F lce_graph_on ((L Z class) (o set))
			#"zOmega o ∧ sx_isLabels L → relation_on o (lc_labels L Z)"
			(proof
				(e #"zOmega o ∧ sx_isLabels L → (sx_isNat j ∧ paLT (natv j) (natv Z)) ∧ p = pair (natv j) (natv (bl_address (ab_quad_at L j))) → ∃ x ∃ y (p = pair x y ∧ x ∈ o ∧ y ∈ o)"
					(exp (Lsyl (!! lce_graph_element x y) (iand (iand anll anrr) (Lsyl lce_graph_nat (iand anlr (Lsyl anl anrl)))))))
				(!! iald p (exp (sylc (!! opsElim j e) anl (Lsyl (bi1i (!! lce_graph_mem j)) anr))))))
		(theorem F pub lce_labels_set ((L Z class)) #"sx_isLabels L → is_set (lc_labels L Z)"
			'(ax_mp (!! omegaExists o) (!! eex o (exp (Lsyl (ax_mp set_is_set relation_on_is_set) lce_graph_on)))))
		(theorem F pub lce_layout_set ((L Z class)) #"sx_isLabels L → is_set (lc_layout L Z)" 'lce_labels_set)
	))
