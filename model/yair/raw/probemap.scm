(define-library (model yair raw probemap)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw probesys) F) model/yair/raw/probesys:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/probemap"))
		(import-unit F model/yair/raw/probesys:F)
		(theorem F yc_probe_mmap_same ((P T M class) (g d c e t i x f l u s j set))
			#"yc_probe P T M t i u s j → ym_mmap_step g d c e t i x f l u → yc_alternate M t i s j u"
			(proof
				(q #"yc_probe P T M t i u s j → u = yq_window_result g d c e x r empty_class t i l → yc_alternate M t i s j u" (Lsyl (yc_alternate_quiet set_is_set) yc_probe_target))
				(v #"ym_fill r k (seq_rep mz k) (ym_new i u1) c w → yc_block M t i (bytes_cat (yq_space_pair y z (ym_deps d a) c) u2 w) (pAdd u2 k) (bytes_cat (yq_space_pair y z (ym_deps d a) c) u2 w) (pAdd u2 k) u1" (Lsyl (ax_mp yc_block_space yc_block_cat_none) yc_probe_fill))
				(go #"yc_probe P T M t i u s j → yc_block M t i (bytes_cat (yq_space_pair y z (ym_deps d a) c) u2 w) (pAdd u2 k) (bytes_cat (yq_space_pair y z (ym_deps d a) c) u2 w) (pAdd u2 k) u1 → u = yq_window_result g d c e x r (ym_new i u1) (bytes_cat t i (bytes_cat (yq_space_pair y z (ym_deps d a) c) u2 w)) (pAdd i (pAdd u2 k)) l → yc_alternate M t i s j u" yc_probe_sys_append)
				(add #"yc_probe P T M t i u s j → ((ym_page r ∧ ¬ paLT u800000000000 (pAdd r k)) ∧ inter_class y (ym_window r k) = empty_class ∧ z = union_class y (ym_window r k)) ∧ ym_fill r k (seq_rep mz k) (ym_new i u1) c w ∧ u = yq_window_result g d c e x r (ym_new i u1) (bytes_cat t i (bytes_cat (yq_space_pair y z (ym_deps d a) c) u2 w)) (pAdd i (pAdd u2 k)) l → yc_alternate M t i s j u" (by taut v go))
				(ok #"yc_probe P T M t i u s j → ∃ y ∃ z ∃ w (((ym_page r ∧ ¬ paLT u800000000000 (pAdd r k)) ∧ inter_class y (ym_window r k) = empty_class ∧ z = union_class y (ym_window r k)) ∧ ym_fill r k (seq_rep mz k) (ym_new i u1) c w ∧ u = yq_window_result g d c e x r (ym_new i u1) (bytes_cat t i (bytes_cat (yq_space_pair y z (ym_deps d a) c) u2 w)) (pAdd i (pAdd u2 k)) l) → yc_alternate M t i s j u" (!! opsElim y (!! opsElim z (!! opsElim w add))))
				(step #"yc_probe P T M t i u s j → (f = linux_amd64_mmap a ∧ yb_at g a (yb_bv u40) k) ∧ ((linux_amd64_error r ∧ u = yq_window_result g d c e x r empty_class t i l) ∨ ∃ y ∃ z ∃ w (((ym_page r ∧ ¬ paLT u800000000000 (pAdd r k)) ∧ inter_class y (ym_window r k) = empty_class ∧ z = union_class y (ym_window r k)) ∧ ym_fill r k (seq_rep mz k) (ym_new i u1) c w ∧ u = yq_window_result g d c e x r (ym_new i u1) (bytes_cat t i (bytes_cat (yq_space_pair y z (ym_deps d a) c) u2 w)) (pAdd i (pAdd u2 k)) l)) → yc_alternate M t i s j u" (by taut q ok))
				(!! opsElim a (!! opsElim k (!! opsElim r step)))))
		(theorem F yc_probe_mmap_step ((P T M class) (g d c e t i x f l u s j set) (bound r set))
			#"yc_probe P T M t i u s j → ym_mmap_step g d c e t i x f l u → ∃ r (ym_mmap_step g d c e t i x f l r ∧ yc_alternate M t i s j r)"
			(proof
				(h #"yc_probe P T M t i u s j ∧ ym_mmap_step g d c e t i x f l u → ym_mmap_step g d c e t i x f l u ∧ yc_alternate M t i s j u" (imp (yq_step_fixed yc_probe_mmap_same)))
				(p #"yc_probe P T M t i u s j ∧ ym_mmap_step g d c e t i x f l u → ∃ r (ym_mmap_step g d c e t i x f l r ∧ yc_alternate M t i s j r)" (by exi h u))
				(exp p)))
		# A wrong munmap has just the exclusive load
		(theorem F yc_probe_munmap_same ((P T M class) (g d c e t i x f l u s j set))
			#"yc_probe P T M t i u s j → ym_munmap_step g d c e t i x f l u → yc_alternate M t i s j u"
			(proof
				(q #"yc_probe P T M t i u s j → u = yq_window_result g d c e x r empty_class t i l → yc_alternate M t i s j u" (Lsyl (yc_alternate_quiet set_is_set) yc_probe_target))
				(wrong #"yc_probe P T M t i u s j → u = yq_window_result g d c u1 x r (ym_new i u1) (bytes_cat t i (bytes_one (ym_space_load y (union_class (ym_deps d a) (ym_deps d n)) c))) (pAdd i u1) l → yc_alternate M t i s j u" (mpi yc_block_space_load yc_probe_sys_append))
				(del #"yc_probe P T M t i u s j → z = minus_class y (ym_window p k) ∧ u = yq_window_result g d c e x r (ym_new i u1) (bytes_cat t i (yq_space_pair y z (union_class (ym_deps d a) (ym_deps d n)) c)) (pAdd i u2) l → yc_alternate M t i s j u" (syl5 anr (mpi yc_block_space yc_probe_sys_append)))
				(ok #"yc_probe P T M t i u s j → ∃ z (z = minus_class y (ym_window p k) ∧ u = yq_window_result g d c e x r (ym_new i u1) (bytes_cat t i (yq_space_pair y z (union_class (ym_deps d a) (ym_deps d n)) c)) (pAdd i u2) l) → yc_alternate M t i s j u" (!! opsElim z del))
				(load #"yc_probe P T M t i u s j → r = mz ∧ ((ym_window p k ⊆ y ∧ ∃ z (z = minus_class y (ym_window p k) ∧ u = yq_window_result g d c e x r (ym_new i u1) (bytes_cat t i (yq_space_pair y z (union_class (ym_deps d a) (ym_deps d n)) c)) (pAdd i u2) l)) ∨ (¬ ym_window p k ⊆ y ∧ u = yq_window_result g d c u1 x r (ym_new i u1) (bytes_cat t i (bytes_one (ym_space_load y (union_class (ym_deps d a) (ym_deps d n)) c))) (pAdd i u1) l)) → yc_alternate M t i s j u" (by taut ok wrong))
				(act #"yc_probe P T M t i u s j → ∃ y (r = mz ∧ ((ym_window p k ⊆ y ∧ ∃ z (z = minus_class y (ym_window p k) ∧ u = yq_window_result g d c e x r (ym_new i u1) (bytes_cat t i (yq_space_pair y z (union_class (ym_deps d a) (ym_deps d n)) c)) (pAdd i u2) l)) ∨ (¬ ym_window p k ⊆ y ∧ u = yq_window_result g d c u1 x r (ym_new i u1) (bytes_cat t i (bytes_one (ym_space_load y (union_class (ym_deps d a) (ym_deps d n)) c))) (pAdd i u1) l))) → yc_alternate M t i s j u" (!! opsElim y load))
				(step #"yc_probe P T M t i u s j → ((f = ym_munmap a n ∧ yb_at g a (yb_bv u40) p ∧ yb_at g n (yb_bv u40) k) ∧ (ym_page p ∧ ym_page k)) ∧ ((linux_amd64_error r ∧ u = yq_window_result g d c e x r empty_class t i l) ∨ ∃ y (r = mz ∧ ((ym_window p k ⊆ y ∧ ∃ z (z = minus_class y (ym_window p k) ∧ u = yq_window_result g d c e x r (ym_new i u1) (bytes_cat t i (yq_space_pair y z (union_class (ym_deps d a) (ym_deps d n)) c)) (pAdd i u2) l)) ∨ (¬ ym_window p k ⊆ y ∧ u = yq_window_result g d c u1 x r (ym_new i u1) (bytes_cat t i (bytes_one (ym_space_load y (union_class (ym_deps d a) (ym_deps d n)) c))) (pAdd i u1) l)))) → yc_alternate M t i s j u" (by taut q act))
				(!! opsElim a (!! opsElim n (!! opsElim p (!! opsElim k (!! opsElim r step)))))))
		(theorem F yc_probe_munmap_step ((P T M class) (g d c e t i x f l u s j set) (bound r set))
			#"yc_probe P T M t i u s j → ym_munmap_step g d c e t i x f l u → ∃ r (ym_munmap_step g d c e t i x f l r ∧ yc_alternate M t i s j r)"
			(proof
				(h #"yc_probe P T M t i u s j ∧ ym_munmap_step g d c e t i x f l u → ym_munmap_step g d c e t i x f l u ∧ yc_alternate M t i s j u" (imp (yq_step_fixed yc_probe_munmap_same)))
				(p #"yc_probe P T M t i u s j ∧ ym_munmap_step g d c e t i x f l u → ∃ r (ym_munmap_step g d c e t i x f l r ∧ yc_alternate M t i s j r)" (by exi h u))
				(exp p)))
	))
