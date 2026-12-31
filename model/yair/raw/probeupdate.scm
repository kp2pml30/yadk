(define-library (model yair raw probeupdate)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw probelift) F) model/yair/raw/probelift:)
		(prefix (only (model yair raw probeways) F) model/yair/raw/probeways:)
		(prefix (only (model yair raw lastbytes) F) model/yair/raw/lastbytes:)
		(prefix (only (model yair raw updatestep) F) model/yair/raw/updatestep:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/probeupdate"))
		(import-unit F model/yair/raw/probelift:F)
		(import-unit F model/yair/raw/probeways:F)
		(import-unit F model/yair/raw/lastbytes:F)
		(import-unit F model/yair/raw/updatestep:F)
		(theorem F yc_probe_update_pack ((g d c e t i x f l r a k b p z v m w set))
			#"(ym_rmw_way f d c a k b p z v m w ∨ ym_cas_way g f d c a k b p z v m w) ∧ r = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) z)) (ym_deps_set d x (ym_new i u1)) c e (bytes_cat t i w) (pAdd i m) l → yq_update_tail g d c e t i x f l r a k b p z v"
			(proof
				(h #"(ym_rmw_way f d c a k b p z v m w ∨ ym_cas_way g f d c a k b p z v m w) ∧ r = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) z)) (ym_deps_set d x (ym_new i u1)) c e (bytes_cat t i w) (pAdd i m) l → (ym_rmw_way f d c a k b p z v m w ∨ ym_cas_way g f d c a k b p z v m w) ∧ r = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) z)) (ym_deps_set d x (ym_new i u1)) c e (bytes_cat t i w) (pAdd i m) l" Lid)
				(by exi h m w)))
		# A compare may change the number of actions but x still depends on just the load
		(theorem F yc_probe_update_new ((P T M class) (g d c e t i x f l u s j a k b p y v n q z m w set) (bound r set))
			#"yc_probe P T M t i u s j ∧ u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new i u1)) c e (bytes_cat t i q) (pAdd i n) l → (ym_rmw_way f d c a k b p z v m w ∨ ym_cas_way g f d c a k b p z v m w) ∧ yc_block M t i q n w m u1 → ∃ r (yq_update_tail g d c e t i x f l r a k b p z v ∧ yc_alternate M t i s j r)"
			(proof
				(new #"yq_target u s j → seq_of t i seq_univ → u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new i u1)) c e (bytes_cat t i q) (pAdd i n) l → yc_block M t i q n w m u1 → ∃ r (r = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) z)) (ym_deps_set d x (ym_new i u1)) c e (bytes_cat t i w) (pAdd i m) l ∧ yc_alternate M t i s j r)" (!! yc_alternate_new r))
				(state #"yc_probe P T M t i u s j ∧ u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new i u1)) c e (bytes_cat t i q) (pAdd i n) l → yc_block M t i q n w m u1 → ∃ r (r = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) z)) (ym_deps_set d x (ym_new i u1)) c e (bytes_cat t i w) (pAdd i m) l ∧ yc_alternate M t i s j r)" (imp (sylc new yc_probe_target yc_probe_seq)))
				(syl6 (!! eximi r (iand (Lsyl yc_probe_update_pack anl) anr)) (!! yc_probe_and r state))))
		(theorem F yc_probe_update_tail ((P T M class) (g d c e t i x f l u s j a k b p y v z set) (bound r set))
			#"yc_probe P T M t i u s j ∧ yb_bits (pMul u8 k) z ∧ yc_last M t i (ym_word p k) z → yq_update_tail g d c e t i x f l u a k b p y v → ∃ r (yq_update_tail g d c e t i x f l r a k b p z v ∧ yc_alternate M t i s j r)"
			(proof
				(ways #"ym_rmw_way f d c a k b p y v n q ∨ ym_cas_way g f d c a k b p y v n q → yb_bits (pMul u8 k) z → yc_last M t i (ym_word p k) z → ∃ m ∃ w ((ym_rmw_way f d c a k b p z v m w ∨ ym_cas_way g f d c a k b p z v m w) ∧ yc_block M t i q n w m u1)" (!! yc_probe_ways m w))
				(next #"yc_probe P T M t i u s j ∧ u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new i u1)) c e (bytes_cat t i q) (pAdd i n) l → ∃ m ∃ w ((ym_rmw_way f d c a k b p z v m w ∨ ym_cas_way g f d c a k b p z v m w) ∧ yc_block M t i q n w m u1) → ∃ r (yq_update_tail g d c e t i x f l r a k b p z v ∧ yc_alternate M t i s j r)" (!! opsElim m (!! opsElim w (!! yc_probe_update_new r))))
				(go #"yc_probe P T M t i u s j ∧ yb_bits (pMul u8 k) z ∧ yc_last M t i (ym_word p k) z → (ym_rmw_way f d c a k b p y v n q ∨ ym_cas_way g f d c a k b p y v n q) ∧ u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new i u1)) c e (bytes_cat t i q) (pAdd i n) l → ∃ r (yq_update_tail g d c e t i x f l r a k b p z v ∧ yc_alternate M t i s j r)" (by taut ways next))
				(!! opsElim n (!! opsElim q go))))
		# The operands and the mapping guard in R are independent of the word read
		(theorem F yc_probe_update_body ((P T M R class) (g d c e t i x f l u s j a k b p y v z set) (bound r set))
			#"yc_probe P T M t i u s j ∧ yq_update_body R g d c e t i x f l u a k b p y v → yb_bits (pMul u8 k) z ∧ yc_last M t i (ym_word p k) z → ∃ r (ym_update_step R g d c e t i x f l r ∧ yc_alternate M t i s j r)"
			(proof
				(tail #"yc_probe P T M t i u s j ∧ yb_bits (pMul u8 k) z ∧ yc_last M t i (ym_word p k) z → yq_update_tail g d c e t i x f l u a k b p y v → ∃ r (yq_update_tail g d c e t i x f l r a k b p z v ∧ yc_alternate M t i s j r)" (!! yc_probe_update_tail r))
				(go #"yc_probe P T M t i u s j ∧ yq_update_body R g d c e t i x f l u a k b p y v ∧ (yb_bits (pMul u8 k) z ∧ yc_last M t i (ym_word p k) z) → ∃ r (yq_update_tail g d c e t i x f l r a k b p z v ∧ yc_alternate M t i s j r)" (by taut tail (yq_update_body R g d c e t i x f l u a k b p y v)))
				(body #"yq_update_body R g d c e t i x f l r a k b p z v → yq_update_body R g d c e t i x f l r a k b p z v" Lid)
				(pack #"yq_update_body R g d c e t i x f l r a k b p z v → ∃ a1 ∃ k1 ∃ b1 ∃ p1 ∃ z1 ∃ v1 yq_update_body R g d c e t i x f l r a1 k1 b1 p1 z1 v1" (by exi body a k b p z v))
				(raw #"yq_update_body R g d c e t i x f l r a k b p z v → ym_update_step R g d c e t i x f l r" pack)
				(end #"yc_probe P T M t i u s j ∧ yq_update_body R g d c e t i x f l u a k b p y v ∧ (yb_bits (pMul u8 k) z ∧ yc_last M t i (ym_word p k) z) → yq_update_tail g d c e t i x f l r a k b p z v ∧ yc_alternate M t i s j r → ym_update_step R g d c e t i x f l r ∧ yc_alternate M t i s j r"
					(by taut raw (yq_update_body R g d c e t i x f l u a k b p y v) (yq_update_body R g d c e t i x f l r a k b p z v)))
				(exp (Lmpd go (!! eximd r end)))))
		(theorem F yc_probe_update_step ((P T M R class) (g d c e t i x f l u s j set) (bound r set))
			#"yc_probe P T M t i u s j → ym_update_step R g d c e t i x f l u → ∃ r (ym_update_step R g d c e t i x f l r ∧ yc_alternate M t i s j r)"
			(proof
				(pk #"ym_access p k k ord_rlx → pNat p ∧ pNat k" (iand yq_access_base ym_access_nat))
				(last #"yc_probe P T M t i u s j → pNat p ∧ pNat k → yb_bits (pMul u8 k) y → ∃ z (yb_bits (pMul u8 k) z ∧ yc_last M t i (ym_word p k) z)" (sylc (!! yc_lastword_some z) yc_probe_wf yc_probe_shape))
				(go #"yc_probe P T M t i u s j ∧ yq_update_body R g d c e t i x f l u a k b p y v → ∃ z (yb_bits (pMul u8 k) z ∧ yc_last M t i (ym_word p k) z) → ∃ r (ym_update_step R g d c e t i x f l r ∧ yc_alternate M t i s j r)" (!! opsElim z (!! yc_probe_update_body r)))
				(step #"yc_probe P T M t i u s j → yq_update_body R g d c e t i x f l u a k b p y v → ∃ r (ym_update_step R g d c e t i x f l r ∧ yc_alternate M t i s j r)" (by taut pk last go (yq_update_body R g d c e t i x f l u a k b p y v)))
				(all #"yc_probe P T M t i u s j → ∃ a ∃ k ∃ b ∃ p ∃ y ∃ v yq_update_body R g d c e t i x f l u a k b p y v → ∃ r (ym_update_step R g d c e t i x f l r ∧ yc_alternate M t i s j r)"
					(!! opsElim a (!! opsElim k (!! opsElim b (!! opsElim p (!! opsElim y (!! opsElim v step)))))))
				all))
	))
