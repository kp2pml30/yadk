(define-library (model yair raw shapestepsys)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw shapestepops) F) model/yair/raw/shapestepops:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/shapestepsys"))
		(import-unit F model/yair/raw/shapestepops:F)
		(theorem F yc_shape_forget_step ((M class) (g d c e t i f l u s j set))
			#"yc_shape_from t i u s j → ym_forget_step M g d c e t i f l u → yc_shape s j"
			(proof
				(v #"ym_fill p k z empty_class c w → yc_shape w k" yc_shape_fill)
				(q #"yc_shape_from t i u s j → yc_shape w k → u = ym_state g d c e (bytes_cat t i w) (pAdd i k) l → yc_shape s j" (yc_shape_append set_is_set))
				(h #"yc_shape_from t i u s j → ym_fill p k z empty_class c w ∧ u = ym_state g d c e (bytes_cat t i w) (pAdd i k) l → yc_shape s j" (by taut v q))
				(tail #"yc_shape_from t i u s j → yq_forget_tail g d c e t i l u p k → yc_shape s j" (!! opsElim z (!! opsElim w h)))
				(all #"yc_shape_from t i u s j → ∃ a ∃ n ∃ p ∃ k ((f = ym_forget a n ∧ yb_at g a (yb_bv u40) p ∧ yb_at g n (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k) ∧ yq_forget_tail g d c e t i l u p k) → yc_shape s j" (!! opsElim a (!! opsElim n (!! opsElim p (!! opsElim k (syl5 anr tail))))))
				all))
		(theorem F yc_shape_exit_step ((g d c e t i k u s j set))
			#"yc_shape_from t i u s j → ym_exit_step g d c e t i k u → yc_shape s j"
			(proof
				(v #"yc_shape (ym_emit y (linux_amd64_exitEvent x) (ym_deps d a) c) u2" yc_shape_emit)
				(q #"yc_shape_from t i u s j → u = ym_state g d c e (bytes_cat t i (ym_emit y (linux_amd64_exitEvent x) (ym_deps d a) c)) (pAdd i u2) mz → yc_shape s j" (Lmpd (La1i v) (yc_shape_append ym_no_set)))
				(h #"yc_shape_from t i u s j → (k = linux_amd64_exit a ∧ yb_at g a (yb_bv u40) x) ∧ ym_running y ∧ u = ym_state g d c e (bytes_cat t i (ym_emit y (linux_amd64_exitEvent x) (ym_deps d a) c)) (pAdd i u2) mz → yc_shape s j" (syl5 anr q))
				(!! opsElim a (!! opsElim x (!! opsElim y h)))))
		# The event precedes the fill on a read and follows the loads on a write
		(theorem F yc_shape_read_step ((M class) (g d c e t i x f l u s j set))
			#"yc_shape_from t i u s j → ym_read_step M g d c e t i x f l u → yc_shape s j"
			(proof
				(v #"ym_fill p k z (union_class h (ym_new i u1)) c w → yc_shape (bytes_cat (ym_emit y o q c) u2 w) (pAdd u2 k)" (Lsyl (ax_mp yc_shape_emit yc_shape_cat) yc_shape_fill))
				(go #"yc_shape_from t i u s j → yc_shape (bytes_cat (ym_emit y o q c) u2 w) (pAdd u2 k) → u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new i u1)) c e (bytes_cat t i (bytes_cat (ym_emit y o q c) u2 w)) (pAdd i (pAdd u2 k)) l → yc_shape s j" (yc_shape_append set_is_set))
				(act #"yc_shape_from t i u s j → (ym_running y ∧ bytes_seq z k) ∧ ((linux_amd64_count k r ∧ d1 = bytes_slice z mz r ∧ h = q) ∨ (linux_amd64_error r ∧ d1 = bytes_empty ∧ h = ym_deps d b)) ∧ ((f = linux_amd64_read b a n ∧ o = linux_amd64_readEvent v1 k r d1) ∨ (f = linux_amd64_list b a n ∧ o = linux_amd64_listEvent v1 k r d1)) ∧ q = union_class (ym_deps d b) (union_class (ym_deps d a) (ym_deps d n)) ∧ ym_fill p k z (union_class h (ym_new i u1)) c w ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new i u1)) c e (bytes_cat t i (bytes_cat (ym_emit y o q c) u2 w)) (pAdd i (pAdd u2 k)) l → yc_shape s j" (by taut v go))
				(tail #"yc_shape_from t i u s j → yq_read_tail g d c e t i x f l u b a n v1 p k → yc_shape s j" (!! opsElim r (!! opsElim y (!! opsElim z (!! opsElim d1 (!! opsElim o (!! opsElim w (!! opsElim q (!! opsElim h act)))))))))
				(body #"yc_shape_from t i u s j → yq_read_body M g d c e t i x f l u b a n v1 p k → yc_shape s j" (by taut tail (yq_read_body M g d c e t i x f l u b a n v1 p k)))
				(all #"yc_shape_from t i u s j → ∃ b ∃ a ∃ n ∃ v1 ∃ p ∃ k yq_read_body M g d c e t i x f l u b a n v1 p k → yc_shape s j" (!! opsElim b (!! opsElim a (!! opsElim n (!! opsElim v1 (!! opsElim p (!! opsElim k body)))))))
				all))
		(theorem F yc_shape_write_step ((M class) (g d c e t i x f l u s j set))
			#"yc_shape_from t i u s j → ym_write_step M g d c e t i x f l u → yc_shape s j"
			(proof
				(v #"ym_take p k z h c w → yc_shape (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v1 z r) (union_class q (ym_new i k)) c)) (pAdd k u2)" (Lsyl (ax_mp yc_shape_emit (Lcom12 yc_shape_cat)) yc_shape_take))
				(go #"yc_shape_from t i u s j → yc_shape (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v1 z r) (union_class q (ym_new i k)) c)) (pAdd k u2) → u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new (pAdd i k) u1)) c e (bytes_cat t i (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v1 z r) (union_class q (ym_new i k)) c))) (pAdd i (pAdd k u2)) l → yc_shape s j" (yc_shape_append set_is_set))
				(act #"yc_shape_from t i u s j → (ym_running y ∧ ((linux_amd64_count k r ∧ h = q) ∨ (linux_amd64_error r ∧ h = ym_deps d b))) ∧ q = union_class (ym_deps d b) (union_class (ym_deps d a) (ym_deps d n)) ∧ ym_take p k z h c w ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new (pAdd i k) u1)) c e (bytes_cat t i (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v1 z r) (union_class q (ym_new i k)) c))) (pAdd i (pAdd k u2)) l → yc_shape s j" (by taut v go))
				(tail #"yc_shape_from t i u s j → yq_write_tail g d c e t i x l u b a n v1 p k → yc_shape s j" (!! opsElim r (!! opsElim y (!! opsElim z (!! opsElim w (!! opsElim q (!! opsElim h act)))))))
				(body #"yc_shape_from t i u s j → yq_write_body M g d c e t i x f l u b a n v1 p k → yc_shape s j" (by taut tail (yq_write_body M g d c e t i x f l u b a n v1 p k)))
				(all #"yc_shape_from t i u s j → ∃ b ∃ a ∃ n ∃ v1 ∃ p ∃ k yq_write_body M g d c e t i x f l u b a n v1 p k → yc_shape s j" (!! opsElim b (!! opsElim a (!! opsElim n (!! opsElim v1 (!! opsElim p (!! opsElim k body)))))))
				all))
		(theorem F yc_shape_mmap_step ((g d c e t i x f l u s j set))
			#"yc_shape_from t i u s j → ym_mmap_step g d c e t i x f l u → yc_shape s j"
			(proof
				(q #"yc_shape_from t i u s j → u = yq_window_result g d c e x r empty_class t i l → yc_shape s j" (yc_shape_quiet set_is_set))
				(v #"ym_fill r k (seq_rep mz k) (ym_new i u1) c w → yc_shape (bytes_cat (yq_space_pair y z (ym_deps d a) c) u2 w) (pAdd u2 k)" (Lsyl (ax_mp yc_shape_space yc_shape_cat) yc_shape_fill))
				(go #"yc_shape_from t i u s j → yc_shape (bytes_cat (yq_space_pair y z (ym_deps d a) c) u2 w) (pAdd u2 k) → u = yq_window_result g d c e x r (ym_new i u1) (bytes_cat t i (bytes_cat (yq_space_pair y z (ym_deps d a) c) u2 w)) (pAdd i (pAdd u2 k)) l → yc_shape s j" (yc_shape_append set_is_set))
				(add #"yc_shape_from t i u s j → ((ym_page r ∧ ¬ paLT u800000000000 (pAdd r k)) ∧ inter_class y (ym_window r k) = empty_class ∧ z = union_class y (ym_window r k)) ∧ ym_fill r k (seq_rep mz k) (ym_new i u1) c w ∧ u = yq_window_result g d c e x r (ym_new i u1) (bytes_cat t i (bytes_cat (yq_space_pair y z (ym_deps d a) c) u2 w)) (pAdd i (pAdd u2 k)) l → yc_shape s j" (by taut v go))
				(ok #"yc_shape_from t i u s j → ∃ y ∃ z ∃ w (((ym_page r ∧ ¬ paLT u800000000000 (pAdd r k)) ∧ inter_class y (ym_window r k) = empty_class ∧ z = union_class y (ym_window r k)) ∧ ym_fill r k (seq_rep mz k) (ym_new i u1) c w ∧ u = yq_window_result g d c e x r (ym_new i u1) (bytes_cat t i (bytes_cat (yq_space_pair y z (ym_deps d a) c) u2 w)) (pAdd i (pAdd u2 k)) l) → yc_shape s j" (!! opsElim y (!! opsElim z (!! opsElim w add))))
				(step #"yc_shape_from t i u s j → (f = linux_amd64_mmap a ∧ yb_at g a (yb_bv u40) k) ∧ ((linux_amd64_error r ∧ u = yq_window_result g d c e x r empty_class t i l) ∨ ∃ y ∃ z ∃ w (((ym_page r ∧ ¬ paLT u800000000000 (pAdd r k)) ∧ inter_class y (ym_window r k) = empty_class ∧ z = union_class y (ym_window r k)) ∧ ym_fill r k (seq_rep mz k) (ym_new i u1) c w ∧ u = yq_window_result g d c e x r (ym_new i u1) (bytes_cat t i (bytes_cat (yq_space_pair y z (ym_deps d a) c) u2 w)) (pAdd i (pAdd u2 k)) l)) → yc_shape s j" (by taut q ok))
				(!! opsElim a (!! opsElim k (!! opsElim r step)))))
		# A wrong munmap has just the exclusive load
		(theorem F yc_shape_munmap_step ((g d c e t i x f l u s j set))
			#"yc_shape_from t i u s j → ym_munmap_step g d c e t i x f l u → yc_shape s j"
			(proof
				(q #"yc_shape_from t i u s j → u = yq_window_result g d c e x r empty_class t i l → yc_shape s j" (yc_shape_quiet set_is_set))
				(wrong #"yc_shape_from t i u s j → u = yq_window_result g d c u1 x r (ym_new i u1) (bytes_cat t i (bytes_one (ym_space_load y (union_class (ym_deps d a) (ym_deps d n)) c))) (pAdd i u1) l → yc_shape s j" (Lmpd (La1i yc_shape_space_load) (yc_shape_append set_is_set)))
				(del #"yc_shape_from t i u s j → z = minus_class y (ym_window p k) ∧ u = yq_window_result g d c e x r (ym_new i u1) (bytes_cat t i (yq_space_pair y z (union_class (ym_deps d a) (ym_deps d n)) c)) (pAdd i u2) l → yc_shape s j" (syl5 anr (Lmpd (La1i yc_shape_space) (yc_shape_append set_is_set))))
				(ok #"yc_shape_from t i u s j → ∃ z (z = minus_class y (ym_window p k) ∧ u = yq_window_result g d c e x r (ym_new i u1) (bytes_cat t i (yq_space_pair y z (union_class (ym_deps d a) (ym_deps d n)) c)) (pAdd i u2) l) → yc_shape s j" (!! opsElim z del))
				(load #"yc_shape_from t i u s j → r = mz ∧ ((ym_window p k ⊆ y ∧ ∃ z (z = minus_class y (ym_window p k) ∧ u = yq_window_result g d c e x r (ym_new i u1) (bytes_cat t i (yq_space_pair y z (union_class (ym_deps d a) (ym_deps d n)) c)) (pAdd i u2) l)) ∨ (¬ ym_window p k ⊆ y ∧ u = yq_window_result g d c u1 x r (ym_new i u1) (bytes_cat t i (bytes_one (ym_space_load y (union_class (ym_deps d a) (ym_deps d n)) c))) (pAdd i u1) l)) → yc_shape s j" (by taut ok wrong))
				(act #"yc_shape_from t i u s j → ∃ y (r = mz ∧ ((ym_window p k ⊆ y ∧ ∃ z (z = minus_class y (ym_window p k) ∧ u = yq_window_result g d c e x r (ym_new i u1) (bytes_cat t i (yq_space_pair y z (union_class (ym_deps d a) (ym_deps d n)) c)) (pAdd i u2) l)) ∨ (¬ ym_window p k ⊆ y ∧ u = yq_window_result g d c u1 x r (ym_new i u1) (bytes_cat t i (bytes_one (ym_space_load y (union_class (ym_deps d a) (ym_deps d n)) c))) (pAdd i u1) l))) → yc_shape s j" (!! opsElim y load))
				(step #"yc_shape_from t i u s j → ((f = ym_munmap a n ∧ yb_at g a (yb_bv u40) p ∧ yb_at g n (yb_bv u40) k) ∧ (ym_page p ∧ ym_page k)) ∧ ((linux_amd64_error r ∧ u = yq_window_result g d c e x r empty_class t i l) ∨ ∃ y (r = mz ∧ ((ym_window p k ⊆ y ∧ ∃ z (z = minus_class y (ym_window p k) ∧ u = yq_window_result g d c e x r (ym_new i u1) (bytes_cat t i (yq_space_pair y z (union_class (ym_deps d a) (ym_deps d n)) c)) (pAdd i u2) l)) ∨ (¬ ym_window p k ⊆ y ∧ u = yq_window_result g d c u1 x r (ym_new i u1) (bytes_cat t i (bytes_one (ym_space_load y (union_class (ym_deps d a) (ym_deps d n)) c))) (pAdd i u1) l)))) → yc_shape s j" (by taut q act))
				(!! opsElim a (!! opsElim n (!! opsElim p (!! opsElim k (!! opsElim r step)))))))
	))
