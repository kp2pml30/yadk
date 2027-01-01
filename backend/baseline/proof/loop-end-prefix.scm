(define-library (backend baseline proof loop-end-prefix)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof labels-state) F) backend/baseline/proof/labels-state:)
		(prefix (only (backend baseline proof loop-end-insert) F) backend/baseline/proof/loop-end-insert:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-prefix"))
		(import-unit F backend/baseline/proof/labels-state:F)
		(import-unit F backend/baseline/proof/loop-end-insert:F)

		(def F lce_prefix ((M C L R class) (dummy j set)) wff
			#"(sx_isLabels L ∧ abs_lb L) ∧ ∀ j (sx_isNat j ∧ paLT (natv j) R → ll_set (ll_entry M C (natv j)) (natv (bl_address (ab_quad_at L j))))")
		(theorem F lce_prefix_view ((M C L R class) (bound j set))
			#"lce_prefix M C L R → (sx_isLabels L ∧ abs_lb L) ∧ ∀ j (sx_isNat j ∧ paLT (natv j) R → ll_set (ll_entry M C (natv j)) (natv (bl_address (ab_quad_at L j))))" 'Lid)
		(theorem F pub lce_prefix_labels ((M C L R class)) #"lce_prefix M C L R → sx_isLabels L ∧ abs_lb L"
			'(anld (!! lce_prefix_view j)))
		(theorem F pub lce_prefix_at ((M C L R class) (bound j set))
			#"lce_prefix M C L R → sx_isNat j ∧ paLT (natv j) R → ll_set (ll_entry M C (natv j)) (natv (bl_address (ab_quad_at L j)))"
			'(Lsyl (!! eal j) (anrd (!! lce_prefix_view j))))
		(theorem F lce_prefix_of ((Q wff) (M C L R class) (bound j set) (ty #"Q → sx_isLabels L ∧ abs_lb L")
				(at #"Q → sx_isNat j ∧ paLT (natv j) R → ll_set (ll_entry M C (natv j)) (natv (bl_address (ab_quad_at L j)))"))
			#"Q → lce_prefix M C L R" '(iand ty (!! iald j at)))
		(theorem F pub lce_prefix_zero ((M C class)) #"lce_prefix M C sx_noLabel mz"
			'(ax_mp tru (!! lce_prefix_of j (La1i (iani sx_isLabels_noLabel abs_lbNo))
				(La1i (sylc absurdr anr (Lsyl ordZeroLeast (Lsyl natvNat anl)))))))

		(theorem F lce_prefix_case ((J N R class))
			#"(sx_isNat N ∧ natv N = R) ∧ (sx_isNat J ∧ paLT (natv J) (ms R)) → (paLT (natv J) R ∧ ¬ J = N) ∨ (J = N ∧ natv J = R)"
			(proof
				(s #"(pNat (natv J) ∧ pNat R) ∧ paLT (natv J) (ms R) → paLT (natv J) R ∨ natv J = R" abg_ltMs)
				(n #"natv N = R → (pNat (natv N) ↔ pNat R)" (by congr))
				(a #"sx_isNat N → pNat (natv N)" natvNat) (b #"sx_isNat J → pNat (natv J)" natvNat)
				(t #"natv N = R → (paLT (natv J) (natv N) ↔ paLT (natv J) R)" ordLtCongR)
				(d #"sx_isNat J ∧ paLT (natv J) (natv N) → ¬ J = N" abg_ltNe)
				(e #"natv J = R ∧ natv N = R → natv J = natv N" (mEqTrd anl (opsSym anr)))
				(i #"sx_isNat J → sx_isNat N → natv J = natv N → J = N" natvInj)
				(by taut s n a b t d e i)))
		(theorem F lce_prefix_read ((Q wff) (M C L R N V class) (bound j set)
				(old #"Q → lce_prefix M C L R") (key #"Q → sx_isNat N ∧ natv N = R")
				(val #"Q → sx_isNat V ∧ paLT (natv V) u100000000") (entry #"Q → ll_set (ll_entry M C R) (natv V)"))
			#"Q → sx_isNat j ∧ paLT (natv j) (ms R) → ll_set (ll_entry M C (natv j)) (natv (bl_address (ab_quad_at (ab_label L N (ab_quad V)) j)))"
			(proof
				(ty #"Q → sx_isLabels L ∧ sx_isNat N" (iand (anld (Lsyl lce_prefix_labels old)) (anld key)))
				(d #"Q → sx_isNat j ∧ paLT (natv j) (ms R) → (paLT (natv j) R ∧ ¬ j = N) ∨ (j = N ∧ natv j = R)" (exp (Lsyl lce_prefix_case (iand (anwl key) anr))))
				(a #"Q → sx_isNat j ∧ paLT (natv j) R → ll_set (ll_entry M C (natv j)) (natv (bl_address (ab_quad_at L j)))" (Lsyl (!! lce_prefix_at j) old))
				(b #"Q → sx_isNat j ∧ ¬ j = N → natv (bl_address (ab_quad_at (ab_label L N (ab_quad V)) j)) = natv (bl_address (ab_quad_at L j))"
					(exp (Lsyl lce_insert_other (iand (anwl (iand ty (anld val))) anr))))
				(c #"j = N → natv (bl_address (ab_quad_at (ab_label L N (ab_quad V)) j)) = natv (bl_address (ab_quad_at (ab_label L N (ab_quad V)) N))"
					(Lsyl natvEq (Lsyl bl_addressEq (sylc ab_quad_atEq (La1i mEqId) Lid))))
				(e #"Q → j = N → natv (bl_address (ab_quad_at (ab_label L N (ab_quad V)) j)) = natv V"
					(exp (mEqTrd (Lsyl c anr) (anwl (Lsyl lce_insert_at (iand ty val))))))
				(r #"natv (bl_address (ab_quad_at (ab_label L N (ab_quad V)) j)) = natv (bl_address (ab_quad_at L j)) → (ll_set (ll_entry M C (natv j)) (natv (bl_address (ab_quad_at (ab_label L N (ab_quad V)) j))) ↔ ll_set (ll_entry M C (natv j)) (natv (bl_address (ab_quad_at L j))))" (by congr))
				(s #"natv j = R ∧ natv (bl_address (ab_quad_at (ab_label L N (ab_quad V)) j)) = natv V → (ll_set (ll_entry M C (natv j)) (natv (bl_address (ab_quad_at (ab_label L N (ab_quad V)) j))) ↔ ll_set (ll_entry M C R) (natv V))" (by congr anl anr))
				(by taut d a b e entry r s)))
		(theorem F pub lce_prefix_step ((M C L R N V class))
			#"(lce_prefix M C L R ∧ (sx_isNat N ∧ natv N = R)) ∧ ((sx_isNat V ∧ paLT (natv V) u100000000) ∧ ll_set (ll_entry M C R) (natv V)) → lce_prefix M C (ab_label L N (ab_quad V)) (ms R)"
			'(!! lce_prefix_of j (Lsyl lce_insert (iand (Lsyl lce_prefix_labels anll) (iand (Lsyl anl anlr) (Lsyl anl anrl))))
				(!! lce_prefix_read j anll anlr anrl anrr)))
	))
