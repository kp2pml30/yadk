(define-library (backend baseline proof loop-end-exact)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof loop-end-graph) F) backend/baseline/proof/loop-end-graph:)
		(prefix (only (backend baseline proof loop-end-grow) F) backend/baseline/proof/loop-end-grow:)
		(prefix (only (backend baseline proof loop-end-cut) F) backend/baseline/proof/loop-end-cut:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-exact"))
		(import-unit F backend/baseline/proof/loop-end-graph:F)
		(import-unit F backend/baseline/proof/loop-end-grow:F)
		(import-unit F backend/baseline/proof/loop-end-cut:F)

		(theorem F lce_exact_read ((M C L K class) (b set) (bound j set))
			#"lce_prefix M C L K → (sx_isNat j ∧ paLT (natv j) K) ∧ b = natv j → word_below K b ∧ ll_set (ll_entry M C b) (natv (bl_address (ab_quad_at L j)))"
			(proof
				(c #"b = natv j → (pNat b ↔ pNat (natv j))" (by congr))
				(d #"b = natv j → (paLT b K ↔ paLT (natv j) K)" (by congr))
				(e #"b = natv j → (ll_set (ll_entry M C b) (natv (bl_address (ab_quad_at L j))) ↔ ll_set (ll_entry M C (natv j)) (natv (bl_address (ab_quad_at L j))))" (by congr))
				(n #"(sx_isNat j ∧ paLT (natv j) K) ∧ b = natv j → word_below K b"
					(iand (Lsyl yi_fin (mpbird (Lsyl c anr) (Lsyl natvNat anll))) (mpbird (Lsyl d anr) anlr)))
				(exp (iand (Lsyl n anr) (mpbird (Lsyl e anrr) (sylc (!! lce_prefix_at j) anl anrl))))))
		(theorem F lce_exact_address ((M C L K class) (b v set) (bound j set))
			#"(lce_prefix M C L K ∧ yb_bits u40 (ll_entry M C b)) ∧ (word_below K b ∧ ll_set (ll_entry M C b) v) → ∃ j ((sx_isNat j ∧ paLT (natv j) K) ∧ (b = natv j ∧ v = natv (bl_address (ab_quad_at L j))))"
			(proof
				(d #"natv j = b → (paLT (natv j) K ↔ paLT b K)" (by congr))
				(k #"word_below K b ∧ (sx_isNat j ∧ natv j = b) → (sx_isNat j ∧ paLT (natv j) K) ∧ b = natv j"
					(iand (iand anrl (mpbird (Lsyl d anrr) (Lsyl anr anl))) (opsSym anrr)))
				(r #"lce_prefix M C L K → (sx_isNat j ∧ paLT (natv j) K) ∧ b = natv j → word_below K b ∧ ll_set (ll_entry M C b) (natv (bl_address (ab_quad_at L j)))" (!! lce_exact_read j))
				(s #"yb_bits u40 (ll_entry M C b) ∧ (ll_set (ll_entry M C b) v ∧ ll_set (ll_entry M C b) (natv (bl_address (ab_quad_at L j)))) → v = natv (bl_address (ab_quad_at L j))" lce_same_address)
				(h #"(lce_prefix M C L K ∧ yb_bits u40 (ll_entry M C b)) ∧ (word_below K b ∧ ll_set (ll_entry M C b) v) → sx_isNat j ∧ natv j = b → (sx_isNat j ∧ paLT (natv j) K) ∧ (b = natv j ∧ v = natv (bl_address (ab_quad_at L j)))" (by taut k r s))
				(Lmpd (Lsyl (!! abl_natOf j) (word_belowNat anrl)) (!! eximd j h))))
		(theorem F pub lce_exact ((Q wff) (M C L Z class) (b v set) (prefix #"Q → lce_prefix M C L (natv Z)")
				(bits #"Q → word_below (natv Z) b → yb_bits u40 (ll_entry M C b)"))
			#"Q → (pair b v ∈ lc_labels L Z ↔ word_below (natv Z) b ∧ ll_set (ll_entry M C b) v)"
			(proof
				(g #"Q → (pair b v ∈ lc_labels L Z ↔ ∃ j ((sx_isNat j ∧ paLT (natv j) (natv Z)) ∧ (b = natv j ∧ v = natv (bl_address (ab_quad_at L j)))))"
					(Lsyl (!! lce_graph j) (anld (Lsyl lce_prefix_labels prefix))))
				(r #"Q → (sx_isNat j ∧ paLT (natv j) (natv Z)) ∧ b = natv j → word_below (natv Z) b ∧ ll_set (ll_entry M C b) (natv (bl_address (ab_quad_at L j)))" (Lsyl (!! lce_exact_read j) prefix))
				(c #"v = natv (bl_address (ab_quad_at L j)) → (ll_set (ll_entry M C b) v ↔ ll_set (ll_entry M C b) (natv (bl_address (ab_quad_at L j))))" (by congr))
				(f #"Q → (sx_isNat j ∧ paLT (natv j) (natv Z)) ∧ (b = natv j ∧ v = natv (bl_address (ab_quad_at L j))) → word_below (natv Z) b ∧ ll_set (ll_entry M C b) v" (by taut r c))
				(bitrd g (ibid (!! opsElim j f) (exp (Lsyl (!! lce_exact_address j) (iand (iand (anwl prefix) (sylc bits anl anrl)) anr)))))))
	))
