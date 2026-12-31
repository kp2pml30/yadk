(define-library (model yair raw probewrite)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw probelift) F) model/yair/raw/probelift:)
		(prefix (only (model yair raw probetake) F) model/yair/raw/probetake:)
		(prefix (only (model yair raw iostep) F) model/yair/raw/iostep:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/probewrite"))
		(import-unit F model/yair/raw/probelift:F)
		(import-unit F model/yair/raw/probetake:F)
		(import-unit F model/yair/raw/iostep:F)
		(def F local yc_write_reply ((d b a n k m y q h set)) wff
			#"(ym_running y ∧ ((linux_amd64_count k m ∧ h = q) ∨ (linux_amd64_error m ∧ h = ym_deps d b))) ∧ q = union_class (ym_deps d b) (union_class (ym_deps d a) (ym_deps d n))")
		(def F local yc_write_result ((g d c e t i x l v k m y z w q set)) class
			#"ym_state (yb_set g x (pr (yb_bv u40) m)) (ym_deps_set d x (ym_new (pAdd i k) u1)) c e (bytes_cat t i (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v z m) (union_class q (ym_new i k)) c))) (pAdd i (pAdd k u2)) l")
		(theorem F yc_probe_write_pack ((g d c e t i x l r b a n v p k m y z w q h set))
			#"yc_write_reply d b a n k m y q h ∧ ym_take p k z h c w ∧ r = yc_write_result g d c e t i x l v k m y z w q → yq_write_tail g d c e t i x l r b a n v p k"
			(proof
				(body #"yc_write_reply d b a n k m y q h ∧ ym_take p k z h c w ∧ r = yc_write_result g d c e t i x l v k m y z w q → yc_write_reply d b a n k m y q h ∧ ym_take p k z h c w ∧ r = yc_write_result g d c e t i x l v k m y z w q" Lid)
				(by exi body m y z w q h)))
		# Even on error the event has all the octets of the new buffer
		(theorem F yc_probe_write_state ((P T M class) (g d c e t i x l u s j v k m y z w q z1 w1 set) (bound r set))
			#"yc_probe P T M t i u s j ∧ u = yc_write_result g d c e t i x l v k m y z w q → yc_block M t i w k w1 k k → ∃ r (r = yc_write_result g d c e t i x l v k m y z1 w1 q ∧ yc_alternate M t i s j r)"
			(proof
				(cat #"yc_block M t i w k w1 k k → yc_block M t i (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v z m) (union_class q (ym_new i k)) c)) (pAdd k u2) (bytes_cat w1 k (ym_emit y (linux_amd64_writeEvent v z1 m) (union_class q (ym_new i k)) c)) (pAdd k u2) (pAdd k u1)" (mpi yc_block_emit yc_block_cat_reads))
				(new #"yq_target u s j → seq_of t i seq_univ → u = ym_state (yb_set g x (pr (yb_bv u40) m)) (ym_deps_set d x (ym_new (pAdd i k) u1)) c e (bytes_cat t i (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v z m) (union_class q (ym_new i k)) c))) (pAdd i (pAdd k u2)) l → yc_block M t i (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v z m) (union_class q (ym_new i k)) c)) (pAdd k u2) (bytes_cat w1 k (ym_emit y (linux_amd64_writeEvent v z1 m) (union_class q (ym_new i k)) c)) (pAdd k u2) (pAdd k u1) → ∃ r (r = ym_state (yb_set g x (pr (yb_bv u40) m)) (ym_deps_set d x (ym_new (pAdd i k) u1)) c e (bytes_cat t i (bytes_cat w1 k (ym_emit y (linux_amd64_writeEvent v z1 m) (union_class q (ym_new i k)) c))) (pAdd i (pAdd k u2)) l ∧ yc_alternate M t i s j r)" (!! yc_alternate_new r))
				(syl5 cat (imp (sylc new yc_probe_target yc_probe_seq)))))
		(theorem F yc_probe_write_new ((P T M class) (g d c e t i x l u s j b a n v p k m y z w q h z1 w1 set) (bound r set))
			#"yc_probe P T M t i u s j ∧ u = yc_write_result g d c e t i x l v k m y z w q ∧ yc_write_reply d b a n k m y q h → ym_take p k z1 h c w1 ∧ yc_block M t i w k w1 k k → ∃ r (yq_write_tail g d c e t i x l r b a n v p k ∧ yc_alternate M t i s j r)"
			(proof
				(state #"yc_probe P T M t i u s j ∧ u = yc_write_result g d c e t i x l v k m y z w q → yc_block M t i w k w1 k k → ∃ r (r = yc_write_result g d c e t i x l v k m y z1 w1 q ∧ yc_alternate M t i s j r)" (!! yc_probe_write_state r))
				(pack #"yc_write_reply d b a n k m y q h ∧ ym_take p k z1 h c w1 → r = yc_write_result g d c e t i x l v k m y z1 w1 q → yq_write_tail g d c e t i x l r b a n v p k" (exp yc_probe_write_pack))
				(exp (sylc (!! eximd r (anim1d pack)) (iand anlr anrl) (sylc state anll anrr)))))
		(theorem F yc_probe_write_tail ((P T M class) (g d c e t i x l u s j b a n v p k set) (bound r set))
			#"yc_probe P T M t i u s j → yq_write_tail g d c e t i x l u b a n v p k → ∃ r (yq_write_tail g d c e t i x l r b a n v p k ∧ yc_alternate M t i s j r)"
			(proof
				(take #"yc_probe P T M t i u s j → ym_take p k z h c w → ∃ z1 ∃ w1 (ym_take p k z1 h c w1 ∧ yc_block M t i w k w1 k k)" (sylc (!! yc_probe_take z1 w1) yc_probe_wf yc_probe_shape))
				(next #"yc_probe P T M t i u s j ∧ u = yc_write_result g d c e t i x l v k m y z w q ∧ yc_write_reply d b a n k m y q h → ∃ z1 ∃ w1 (ym_take p k z1 h c w1 ∧ yc_block M t i w k w1 k k) → ∃ r (yq_write_tail g d c e t i x l r b a n v p k ∧ yc_alternate M t i s j r)" (!! opsElim z1 (!! opsElim w1 (!! yc_probe_write_new r))))
				(act #"yc_probe P T M t i u s j → yc_write_reply d b a n k m y q h ∧ ym_take p k z h c w ∧ u = yc_write_result g d c e t i x l v k m y z w q → ∃ r (yq_write_tail g d c e t i x l r b a n v p k ∧ yc_alternate M t i s j r)" (by taut take next))
				(!! opsElim m (!! opsElim y (!! opsElim z (!! opsElim w (!! opsElim q (!! opsElim h act))))))))
		(theorem F yc_probe_write_step ((P T M R class) (g d c e t i x f l u s j set) (bound r set))
			#"yc_probe P T M t i u s j → ym_write_step R g d c e t i x f l u → ∃ r (ym_write_step R g d c e t i x f l r ∧ yc_alternate M t i s j r)"
			(proof
				(body #"yc_probe P T M t i u s j → yq_write_body R g d c e t i x f l u b a n v p k → ∃ r (yq_write_body R g d c e t i x f l r b a n v p k ∧ yc_alternate M t i s j r)" (!! yc_probe_and r (!! yc_probe_write_tail r)))
				(all #"yc_probe P T M t i u s j → ∃ b ∃ a ∃ n ∃ v ∃ p ∃ k yq_write_body R g d c e t i x f l u b a n v p k → ∃ r ((∃ b ∃ a ∃ n ∃ v ∃ p ∃ k yq_write_body R g d c e t i x f l r b a n v p k) ∧ yc_alternate M t i s j r)"
					(!! yc_probe_ex b r (!! yc_probe_ex a r (!! yc_probe_ex n r (!! yc_probe_ex v r (!! yc_probe_ex p r (!! yc_probe_ex k r body)))))))
				all))
	))
