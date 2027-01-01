(define-library (backend baseline proof loop-end-rules)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-code) F) backend/baseline/proof/raw-elf-code:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-rules"))
		(import-unit F backend/baseline/proof/raw-elf-code:F)

		# Keep the generated operation test opaque and only move its count argument
		(theorem F lce_rule_fit ((Z N D X class))
			#"Z = N → (rbe_fit Z D X ↔ rbe_fit N D X)"
			'(aneq2d (Lsyl Teqeq1 (sxn_syl3 ab_fits_opEq (La1i mEqId) Lid (La1i mEqId)))))
		(theorem F lce_rule_target ((W L T Ls Z N X A class))
			#"L = T ∧ Z = N → (rbe_target W L Ls Z X A ↔ rbe_target W T Ls N X A)"
			(proof
				(n #"L = T ∧ Z = N → natv Z = natv N" (Lsyl natvEq anr))
				(by congr n)))
		(theorem F lce_rule_bind ((W L T Ls Z N D X G class))
			#"L = T ∧ Z = N → (rbe_letOp W L Ls Z D X G ↔ rbe_letOp W T Ls N D X G)"
			(with-dummies (a k l o s)
				'(aneqd (Lsyl lce_rule_fit anr) (oreq1d (oreq1d (aneq2d (oreq2d (aneq2d (!! exeqd t lce_rule_target)))))))))
		(theorem F lce_rule_effect ((Z N D X G class))
			#"Z = N → (rbe_doOp Z D X G ↔ rbe_doOp N D X G)"
			(with-dummies (a k v l o) '(aneq1d lce_rule_fit)))

		(define (lce_rule_under names p) (foldr (λ (x q) `(!! exeqd ,x ,q)) p names))
		(theorem F lce_rule_chunk ((E F Ls I J H class))
			#"E = F → (rbe_Chunk E Ls I J H ↔ rbe_Chunk F Ls I J H)" (proof (by congr)))
		(theorem F lce_rule_arms ((E F Ls R S I X O U V A B D class))
			#"E = F → (rbe_arms E Ls R S I X O U V A B D ↔ rbe_arms F Ls R S I X O U V A B D)" (proof (by congr)))
		(theorem F lce_rule_let ((W E F L T Ls Z N R K S D I class))
			#"E = F ∧ (L = T ∧ Z = N) → (rbe_let W E L Ls Z R K S D I ↔ rbe_let W F T Ls N R K S D I)"
			(lce_rule_under '(x f g b j) '(aneqd (aneq2d (Lsyl lce_rule_bind anr)) (aneq1d (Lsyl lce_rule_chunk anl)))))
		(theorem F lce_rule_do ((E F Ls Z N R K S D I class))
			#"E = F ∧ Z = N → (rbe_do E Ls Z R K S D I ↔ rbe_do F Ls N R K S D I)"
			(lce_rule_under '(f g b j) '(aneqd (aneq2d (Lsyl lce_rule_effect anr)) (aneq1d (Lsyl lce_rule_chunk anl)))))
		(theorem F lce_rule_branch ((E F Ls R K S D I class))
			#"E = F → (rbe_branch E Ls R K S D I ↔ rbe_branch F Ls R K S D I)"
			(lce_rule_under '(x u v) '(aneq2d lce_rule_arms)))
		(theorem F lce_rule_fused ((W E F L T Ls Z N R K S D I class))
			#"E = F ∧ (L = T ∧ Z = N) → (rbe_fused W E L Ls Z R K S D I ↔ rbe_fused W F T Ls N R K S D I)"
			(lce_rule_under '(x f g o u v) '(aneqd (aneq1d (aneq2d (Lsyl lce_rule_bind anr))) (Lsyl lce_rule_arms anl))))
		(theorem F lce_rule_jump ((W E F L T Ls Z N K S I class))
			#"E = F ∧ (L = T ∧ Z = N) → (rbe_jump W E L Ls Z K S I ↔ rbe_jump W F T Ls N K S I)"
			(proof
				(n #"E = F ∧ (L = T ∧ Z = N) → natv Z = natv N" (Lsyl natvEq anrr))
				(by congr n)))
		(theorem F lce_rule_exit ((E F Ls K S I class))
			#"E = F → (rbe_exit E Ls K S I ↔ rbe_exit F Ls K S I)"
			(lce_rule_under '(x j) '(aneq2d lce_rule_chunk)))

		(theorem F lce_rule_limit ((E F I class))
			#"E = F → (paLT I (x_len E) ↔ paLT I (x_len F))" (proof (by congr)))
		(theorem F pub lce_rules ((W E F L T Ls Z N class))
			#"E = F ∧ (L = T ∧ Z = N) → rbe_Rules W E L Ls Z = rbe_Rules W F T Ls N"
			(let ((lce_head_eq '(aneq2d (aneq1d (aneq2d (Lsyl lce_rule_limit anl)))))
					(lce_cases_eq '(oreqd (oreqd (oreqd lce_rule_let (Lsyl lce_rule_do (iand anl anrr)))
						(oreqd (Lsyl lce_rule_branch anl) lce_rule_fused)) (oreqd lce_rule_jump (Lsyl lce_rule_exit anl)))))
				`(!! mAbsCond p (!! exeqd r (!! exeqd y (aneq2d ,(lce_rule_under '(k s d i) `(aneqd ,lce_head_eq ,lce_cases_eq))))))))
	))
