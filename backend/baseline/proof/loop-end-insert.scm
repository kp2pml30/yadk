(define-library (backend baseline proof loop-end-insert)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx lib context) mp*)
		(prefix (only (backend amd64-baseline proof words) F) backend/amd64-baseline/proof/words:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-insert"))
		(import-unit F backend/amd64-baseline/proof/words:F)

		(theorem F pub lce_insert ((L N V class))
			#"(sx_isLabels L /\ abs_lb L) /\ (sx_isNat N /\ sx_isNat V) -> sx_isLabels (ab_label L N (ab_quad V)) /\ abs_lb (ab_label L N (ab_quad V))"
			`(iand ,(mp* 'ab_labelTy 'anll 'anrl '(Lsyl ab_quadTy anrr))
				,(mp* 'abs_lbLabel 'anll 'anlr 'anrl '(Lsyl abs_quadQb anrr))))
		(theorem F pub lce_insert_at ((L N V class))
			#"(sx_isLabels L /\ sx_isNat N) /\ (sx_isNat V /\ paLT (natv V) u100000000) -> natv (bl_address (ab_quad_at (ab_label L N (ab_quad V)) N)) = natv V"
			`(mEqTrd (Lsyl natvEq (Lsyl bl_addressEq ,(mp* 'abs_atLabel 'anll 'anlr '(Lsyl ab_quadTy anrl))))
				(Lsyl abg_addressIs anr)))
		(theorem F pub lce_insert_other ((L N V J class))
			#"((sx_isLabels L /\ sx_isNat N) /\ sx_isNat V) /\ (sx_isNat J /\ ~ J = N) -> natv (bl_address (ab_quad_at (ab_label L N (ab_quad V)) J)) = natv (bl_address (ab_quad_at L J))"
			`(Lsyl natvEq (Lsyl bl_addressEq ,(mp* 'abs_atLabelNe '(Lsyl anl anll) '(Lsyl anr anll) 'anrl '(Lsyl ab_quadTy anlr) 'anrr))))
	))
