(define-library (model yair raw probesys)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw probelift) F) model/yair/raw/probelift:)
		(prefix (only (model yair raw probetake) F) model/yair/raw/probetake:)
		(prefix (only (model yair raw transfer) F) model/yair/raw/transfer:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/probesys"))
		(import-unit F model/yair/raw/probelift:F)
		(import-unit F model/yair/raw/probetake:F)
		(import-unit F model/yair/raw/transfer:F)
		# Each of these calls loads only the trace or the domain before its stores
		(theorem F yc_probe_sys_append ((P T M E A K class) (g d c t i x r l u s j set))
			#"yc_probe P T M t i u s j → yc_block M t i A K A K u1 → u = yq_window_result g d c E x r (ym_new i u1) (bytes_cat t i A) (pAdd i K) l → yc_alternate M t i s j u"
			'(com23 (sylc (yc_alternate_same set_is_set) yc_probe_target yc_probe_seq)))
		# Read and getdents64 keep the event and the fill
		(theorem F yc_probe_read_same ((P T M R class) (g d c e t i x f l u s j set))
			#"yc_probe P T M t i u s j → ym_read_step R g d c e t i x f l u → yc_alternate M t i s j u"
			(proof
				(fill #"ym_fill p k z (union_class h (ym_new i u1)) c w → yc_block M t i (bytes_cat (ym_emit y o q c) u2 w) (pAdd u2 k) (bytes_cat (ym_emit y o q c) u2 w) (pAdd u2 k) u1" (Lsyl (ax_mp yc_block_emit yc_block_cat_none) yc_probe_fill))
				(go #"yc_probe P T M t i u s j → yc_block M t i (bytes_cat (ym_emit y o q c) u2 w) (pAdd u2 k) (bytes_cat (ym_emit y o q c) u2 w) (pAdd u2 k) u1 → u = yq_window_result g d c e x r (ym_new i u1) (bytes_cat t i (bytes_cat (ym_emit y o q c) u2 w)) (pAdd i (pAdd u2 k)) l → yc_alternate M t i s j u" yc_probe_sys_append)
				(act #"yc_probe P T M t i u s j → (ym_running y ∧ bytes_seq z k) ∧ ((linux_amd64_count k r ∧ d1 = bytes_slice z mz r ∧ h = q) ∨ (linux_amd64_error r ∧ d1 = bytes_empty ∧ h = ym_deps d b)) ∧ ((f = linux_amd64_read b a n ∧ o = linux_amd64_readEvent v k r d1) ∨ (f = linux_amd64_list b a n ∧ o = linux_amd64_listEvent v k r d1)) ∧ q = union_class (ym_deps d b) (union_class (ym_deps d a) (ym_deps d n)) ∧ ym_fill p k z (union_class h (ym_new i u1)) c w ∧ u = yq_window_result g d c e x r (ym_new i u1) (bytes_cat t i (bytes_cat (ym_emit y o q c) u2 w)) (pAdd i (pAdd u2 k)) l → yc_alternate M t i s j u" (by taut fill go))
				(tail #"yc_probe P T M t i u s j → yq_read_tail g d c e t i x f l u b a n v p k → yc_alternate M t i s j u" (!! opsElim r (!! opsElim y (!! opsElim z (!! opsElim d1 (!! opsElim o (!! opsElim w (!! opsElim q (!! opsElim h act)))))))))
				(body #"yc_probe P T M t i u s j → yq_read_body R g d c e t i x f l u b a n v p k → yc_alternate M t i s j u" (by taut tail (yq_read_body R g d c e t i x f l u b a n v p k)))
				(all #"yc_probe P T M t i u s j → ∃ b ∃ a ∃ n ∃ v ∃ p ∃ k yq_read_body R g d c e t i x f l u b a n v p k → yc_alternate M t i s j u" (!! opsElim b (!! opsElim a (!! opsElim n (!! opsElim v (!! opsElim p (!! opsElim k body)))))))
				all))
		(theorem F yc_probe_read_step ((P T M R class) (g d c e t i x f l u s j set) (bound r set))
			#"yc_probe P T M t i u s j → ym_read_step R g d c e t i x f l u → ∃ r (ym_read_step R g d c e t i x f l r ∧ yc_alternate M t i s j r)"
			(proof
				(h #"yc_probe P T M t i u s j ∧ ym_read_step R g d c e t i x f l u → ym_read_step R g d c e t i x f l u ∧ yc_alternate M t i s j u" (imp (yq_step_fixed yc_probe_read_same)))
				(p #"yc_probe P T M t i u s j ∧ ym_read_step R g d c e t i x f l u → ∃ r (ym_read_step R g d c e t i x f l r ∧ yc_alternate M t i s j r)" (by exi h u))
				(exp p)))
	))
