(define-library (backend baseline proof loop-end-until)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof contracts) F) backend/baseline/proof/contracts:)
		(prefix (only (backend baseline proof start-keeps) F) backend/baseline/proof/start-keeps:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-until"))
		(import-unit F backend/baseline/proof/contracts:F)
		(import-unit F backend/baseline/proof/start-keeps:F)

		(theorem F pub lce_part_until ((P L W I F E J class))
			#"(W ⊆ I ∧ F ⊆ E) ∧ yk_part P L W W F → W ⊆ yk_until P L I E J"
			(proof
				(p #"yk_part P L yk_all yk_all yk_all" (!! ys_part_all x b a m h k y))
				(s #"W ⊆ yk_until P L I E (union_class W J)" (ax_mp (iani sub_union_left yk_until_end) sub_trans))
				(c #"(W ⊆ I ∧ F ⊆ E) ∧ yk_part P L W W F → yk_part P L (inter_class yk_all W) (yk_until P L I E (union_class W J)) E"
					(sylc yk_part_more (iand (La1i inter_sub_right) (iand (La1i s) anlr)) anr))
				(l #"W ⊆ inter_class yk_all (yk_until P L I E (union_class W J))" (ax_mp (iani yk_sub_all s) sub_inter))
				(Lsyl sub_trans (iand (La1i l) (Lsyl yk_until_by (iand (iand (La1i p) anll) c))))))

		(theorem F pub lce_one_block ((Q wff) (P L I E J B K M H A class) (links #"yw_links P L")
				(m #"is_set M") (h #"is_set H") (b #"is_set B") (k #"is_set K") (inside #"yp_in B ⊆ I")
				(at #"pr B (pr (sxd_from1 (sxd_cons (yb_bv u40) mz)) K) ∈ P")
				(body #"Q → yi_body P L (yk_until P L I E J) E (yp_1 A) K M H"))
			#"Q → yp_at B (yp_1 A) M H ∈ yk_until P L I E J"
			(proof
				(i #"yp_at B (yp_1 A) M H ∈ I" (yp_in_by inside))
				(u #"((yi_env P ∧ pr B (pr (sxd_from1 (sxd_cons (yb_bv u40) mz)) K) ∈ P) ∧ yp_at B (yp_1 A) M H ∈ I) ∧ (yi_env (yp_1 A) ∧ yi_memory M → yk_body P L (yk_until P L I E J) E (yp_1 A) K M H) → yp_at B (yp_1 A) M H ∈ yk_until P L I E J"
					(ax_mp (iani m h) (yk_until_block b yp_1_set yp_1_types k)))
				(Lsyl u (iand (La1i (iani (iani (ax_mp links yp_links) at) i)) (a1d (Lsyl yk_of_safe body))))))
	))
