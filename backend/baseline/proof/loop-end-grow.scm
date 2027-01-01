(define-library (backend baseline proof loop-end-grow)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof loop-end-prefix) F) backend/baseline/proof/loop-end-prefix:)
		(prefix (only (backend amd64-baseline proof natlists) F) backend/amd64-baseline/proof/natlists:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-grow"))
		(import-unit F backend/baseline/proof/loop-end-prefix:F)
		(import-unit F backend/amd64-baseline/proof/natlists:F)

		(theorem F lce_prefix_copy ((M C L T R class) (bound j set))
			#"lce_prefix M C L R → T = L → lce_prefix M C T R"
			(proof
				(x #"T = L → (sx_isLabels T ↔ sx_isLabels L)" sx_indCong)
				(y #"T = L → (abs_lb T ↔ abs_lb L)" abg_lbCg)
				(c #"T = L → (sx_isLabels T ∧ abs_lb T ↔ sx_isLabels L ∧ abs_lb L)" (by taut x y))
				(a #"T = L → natv (bl_address (ab_quad_at T j)) = natv (bl_address (ab_quad_at L j))" (Lsyl natvEq (Lsyl bl_addressEq (sylc ab_quad_atEq Lid (La1i mEqId)))))
				(b #"T = L → (ll_set (ll_entry M C (natv j)) (natv (bl_address (ab_quad_at T j))) ↔ ll_set (ll_entry M C (natv j)) (natv (bl_address (ab_quad_at L j))))" (by congr a))
				(d #"lce_prefix M C L R ∧ T = L → sx_isNat j ∧ paLT (natv j) R → ll_set (ll_entry M C (natv j)) (natv (bl_address (ab_quad_at T j)))"
					(exp (mpbird (Lsyl b anlr) (sylc (!! lce_prefix_at j) anll anr))))
				(exp (!! lce_prefix_of j (mpbird (Lsyl c anr) (Lsyl lce_prefix_labels anl)) d))))
		(theorem F pub lce_prefix_exists ((M C L R class) (bound l set))
			#"lce_prefix M C L R → ∃ l lce_prefix M C l R"
			(proof
				(s #"lce_prefix M C L R → is_set L" (Lsyl sx_indSet (anld lce_prefix_labels)))
				(Lmpd s (!! eximd l (!! lce_prefix_copy j)))))
		(theorem F lce_grow_value ((E V X class))
			#"(ll_set E X ∧ (pNat X ∧ paLT X elf_codeEnd)) ∧ (sx_isNat V ∧ natv V = X) → (sx_isNat V ∧ paLT (natv V) u100000000) ∧ ll_set E (natv V)"
			(proof
				(b #"pNat X ∧ paLT X u80000000 → paLT X u100000000" (by lia :cert ((0 1))))
				(c #"natv V = X → (paLT (natv V) u100000000 ↔ paLT X u100000000)" (by congr))
				(d #"natv V = X → (ll_set E (natv V) ↔ ll_set E X)" (by congr))
				(iand (iand anrl (mpbird (Lsyl c anrr) (Lsyl b anlr))) (mpbird (Lsyl d anrr) anll))))
		(theorem F lce_grow_one ((M C L R X class) (bound t set))
			#"(lce_prefix M C L R ∧ pNat R) ∧ (ll_set (ll_entry M C R) X ∧ (pNat X ∧ paLT X elf_codeEnd)) → ∃ t lce_prefix M C t (ms R)"
			'(!! opsUse n (Lsyl (!! abl_natOf n) anlr)
				(!! opsUse v (Lsyl (!! abl_natOf v) (Lsyl anrl anlr))
					(Lsyl (!! lce_prefix_exists t) (Lsyl lce_prefix_step
						(iand (iand (Lsyl anll anll) anlr) (Lsyl lce_grow_value (iand (Lsyl anr anll) anr))))))))
		(theorem F pub lce_grow ((M C class) (bound r v l t set))
			#"finiteNat r ∧ ∃ v (ll_set (ll_entry M C r) v ∧ (pNat v ∧ paLT v elf_codeEnd)) → (∃ l lce_prefix M C l r) → ∃ t lce_prefix M C t (ms r)"
			(proof
				(g #"lce_prefix M C l r ∧ pNat r → (∃ v (ll_set (ll_entry M C r) v ∧ (pNat v ∧ paLT v elf_codeEnd))) → ∃ t lce_prefix M C t (ms r)"
					(!! opsElim v (exp (!! lce_grow_one t))))
				(!! opsElim l (exp (sylc g (iand anr (Lsyl indNatCv anll)) anlr)))))
	))
