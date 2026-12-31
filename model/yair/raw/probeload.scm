(define-library (model yair raw probeload)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw probelift) F) model/yair/raw/probelift:)
		(prefix (only (model yair raw probeactions) F) model/yair/raw/probeactions:)
		(prefix (only (model yair raw loadstep) F) model/yair/raw/loadstep:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/probeload"))
		(import-unit F model/yair/raw/probelift:F)
		(import-unit F model/yair/raw/probeactions:F)
		(import-unit F model/yair/raw/loadstep:F)
		# The guard supplies the access and its order and stays true of the alternative
		(theorem F yc_probe_guard ((bound a set) (H G A wff) (B D (wff a)) (h #"H ∧ G → A → ∃ a (B ∧ D)"))
			#"H → G ∧ A → ∃ a ((G ∧ B) ∧ D)"
			'(exp (sylc (!! yc_probe_and a h) (iand anl anrl) anr)))
		(theorem F yc_probe_load_pack ((g d c e t i x l r a k o p z v n set))
			#"yb_bits (pMul u8 k) z ∧ ym_actions kind_read p k o z empty_class (ym_deps d a) c v n ∧ r = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) z)) (ym_deps_set d x (ym_new i n)) c e (bytes_cat t i v) (pAdd i n) l → yq_load_tail g d c e t i x l r a k o p"
			(proof
				(h #"yb_bits (pMul u8 k) z ∧ ym_actions kind_read p k o z empty_class (ym_deps d a) c v n ∧ r = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) z)) (ym_deps_set d x (ym_new i n)) c e (bytes_cat t i v) (pAdd i n) l → yb_bits (pMul u8 k) z ∧ ym_actions kind_read p k o z empty_class (ym_deps d a) c v n ∧ r = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) z)) (ym_deps_set d x (ym_new i n)) c e (bytes_cat t i v) (pAdd i n) l" Lid)
				(by exi h z v n)))
		# The alternative loads z in the same number of actions and keeps the dependencies
		(theorem F yc_probe_load_new ((P T M class) (g d c e t i x l u s j a k o p y w n z v set) (bound r set))
			#"yc_probe P T M t i u s j ∧ u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new i n)) c e (bytes_cat t i w) (pAdd i n) l → yb_bits (pMul u8 k) z ∧ ym_actions kind_read p k o z empty_class (ym_deps d a) c v n ∧ yc_block M t i w n v n n → ∃ r (yq_load_tail g d c e t i x l r a k o p ∧ yc_alternate M t i s j r)"
			(proof
				(new #"yq_target u s j → seq_of t i seq_univ → u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new i n)) c e (bytes_cat t i w) (pAdd i n) l → yc_block M t i w n v n n → ∃ r (r = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) z)) (ym_deps_set d x (ym_new i n)) c e (bytes_cat t i v) (pAdd i n) l ∧ yc_alternate M t i s j r)" (!! yc_alternate_new r))
				(state #"yc_probe P T M t i u s j ∧ u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new i n)) c e (bytes_cat t i w) (pAdd i n) l → yc_block M t i w n v n n → ∃ r (r = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) z)) (ym_deps_set d x (ym_new i n)) c e (bytes_cat t i v) (pAdd i n) l ∧ yc_alternate M t i s j r)" (imp (sylc new yc_probe_target yc_probe_seq)))
				(syl6 (!! eximi r (iand (Lsyl yc_probe_load_pack anl) anr)) (!! yc_probe_and r state))))
		(theorem F yc_probe_load_tail ((P T M class) (g d c e t i x l u s j a k b o p set) (bound r set))
			#"yc_probe P T M t i u s j ∧ ym_access p k b o ∧ ym_load_order o → yq_load_tail g d c e t i x l u a k o p → ∃ r (yq_load_tail g d c e t i x l r a k o p ∧ yc_alternate M t i s j r)"
			(proof
				(wf #"yc_probe P T M t i u s j → ym_wf P T M" yc_probe_wf)
				(shape #"yc_probe P T M t i u s j → yc_shape t i" yc_probe_shape)
				(go #"ym_wf P T M → yc_shape t i → ym_access p k b o → ym_load_order o → yb_bits (pMul u8 k) y → ym_actions kind_read p k o y empty_class (ym_deps d a) c w n → ∃ z ∃ v (yb_bits (pMul u8 k) z ∧ ym_actions kind_read p k o z empty_class (ym_deps d a) c v n ∧ yc_block M t i w n v n n)" (!! yc_probe_load_actions z v))
				(next #"yc_probe P T M t i u s j ∧ u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new i n)) c e (bytes_cat t i w) (pAdd i n) l → ∃ z ∃ v (yb_bits (pMul u8 k) z ∧ ym_actions kind_read p k o z empty_class (ym_deps d a) c v n ∧ yc_block M t i w n v n n) → ∃ r (yq_load_tail g d c e t i x l r a k o p ∧ yc_alternate M t i s j r)" (!! opsElim z (!! opsElim v (!! yc_probe_load_new r))))
				(act #"yc_probe P T M t i u s j ∧ ym_access p k b o ∧ ym_load_order o → yb_bits (pMul u8 k) y ∧ ym_actions kind_read p k o y empty_class (ym_deps d a) c w n ∧ u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new i n)) c e (bytes_cat t i w) (pAdd i n) l → ∃ r (yq_load_tail g d c e t i x l r a k o p ∧ yc_alternate M t i s j r)" (by taut wf shape go next))
				(!! opsElim y (!! opsElim w (!! opsElim n act)))))
		(theorem F yc_probe_load_body ((P T M R class) (g d c e t i x f l u s j a k b o p set) (bound r set))
			#"yc_probe P T M t i u s j → yq_load_body R g d c e t i x f l u a k b o p → ∃ r (yq_load_body R g d c e t i x f l r a k b o p ∧ yc_alternate M t i s j r)"
			(proof
				(tail #"yc_probe P T M t i u s j ∧ ym_access p k b o ∧ ym_load_order o → yq_load_tail g d c e t i x l u a k o p → ∃ r (yq_load_tail g d c e t i x l r a k o p ∧ yc_alternate M t i s j r)" (!! yc_probe_load_tail r))
				(h #"yc_probe P T M t i u s j ∧ ((f = ym_load a k b o ∧ yb_at g a (yb_bv u40) p) ∧ (ym_access p k b o ∧ ym_mapped R p k ∧ ym_load_order o)) → yq_load_tail g d c e t i x l u a k o p → ∃ r (yq_load_tail g d c e t i x l r a k o p ∧ yc_alternate M t i s j r)" (by taut tail))
				(all #"yc_probe P T M t i u s j → (f = ym_load a k b o ∧ yb_at g a (yb_bv u40) p) ∧ (ym_access p k b o ∧ ym_mapped R p k ∧ ym_load_order o) ∧ yq_load_tail g d c e t i x l u a k o p → ∃ r (((f = ym_load a k b o ∧ yb_at g a (yb_bv u40) p) ∧ (ym_access p k b o ∧ ym_mapped R p k ∧ ym_load_order o) ∧ yq_load_tail g d c e t i x l r a k o p) ∧ yc_alternate M t i s j r)" (!! yc_probe_guard r h))
				all))
	))
