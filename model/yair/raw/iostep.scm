(define-library (model yair raw iostep)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw targets) F) model/yair/raw/targets:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/iostep"))
		(import-unit F model/yair/raw/targets:F)
		# The actions give the mapping at entry; only this guard changes
		(def F local yq_forget_tail ((g d c e t i l u p k set) (dummy z w set)) wff
			#"∃ z ∃ w (ym_fill p k z empty_class c w ∧ u = ym_state g d c e (bytes_cat t i w) (pAdd i k) l)")
		(theorem F yq_from_forget ((G M W N F R class) (i m h u s j g d c e t f l set))
			#"yq_from G M W N F i m h u s j → ym_forget_step R g d c e t i f l u → ym_forget_step m g d c e t i f l u ∧ yq_done G F s i m h j"
			(proof
				(r #"yq_from G M W N F i m h u s j → yq_ready G M W N F s i m h" yq_from_ready)
				(part #"yq_from G M W N F i m h u s j → u = ym_state g d c e (bytes_cat t i w) (pAdd i k) l → yq_part s i w ∧ pAdd i k = j" (yq_from_cat set_is_set))
				(fill #"yq_ready G M W N F s i m h → yq_part s i w → ym_fill p k z empty_class c w → ym_mapped m p k ∧ yq_same G F s i m h (pAdd i k)" yq_perform_fill)
				(end #"pAdd i k = j → yq_same G F s i m h (pAdd i k) → yq_done G F s i m h j" yq_same_done_eq)
				(go #"yq_from G M W N F i m h u s j → ym_fill p k z empty_class c w ∧ u = ym_state g d c e (bytes_cat t i w) (pAdd i k) l → ym_mapped m p k ∧ yq_done G F s i m h j" (by taut r part fill end))
				(tail #"yq_from G M W N F i m h u s j → yq_forget_tail g d c e t i l u p k → ym_mapped m p k ∧ yq_done G F s i m h j" (!! opsElim z (!! opsElim w go)))
				(body #"(f = ym_forget a n ∧ yb_at g a (yb_bv u40) p ∧ yb_at g n (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped m p k) ∧ yq_forget_tail g d c e t i l u p k → (f = ym_forget a n ∧ yb_at g a (yb_bv u40) p ∧ yb_at g n (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped m p k) ∧ yq_forget_tail g d c e t i l u p k" Lid)
				(pack #"(f = ym_forget a n ∧ yb_at g a (yb_bv u40) p ∧ yb_at g n (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped m p k) ∧ yq_forget_tail g d c e t i l u p k → ∃ a ∃ n ∃ p ∃ k ((f = ym_forget a n ∧ yb_at g a (yb_bv u40) p ∧ yb_at g n (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped m p k) ∧ yq_forget_tail g d c e t i l u p k)" (by exi body a n p k))
				(raw #"(f = ym_forget a n ∧ yb_at g a (yb_bv u40) p ∧ yb_at g n (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped m p k) ∧ yq_forget_tail g d c e t i l u p k → ym_forget_step m g d c e t i f l u" pack)
				(step #"yq_from G M W N F i m h u s j → (f = ym_forget a n ∧ yb_at g a (yb_bv u40) p ∧ yb_at g n (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped R p k) ∧ yq_forget_tail g d c e t i l u p k → ym_forget_step m g d c e t i f l u ∧ yq_done G F s i m h j" (by taut tail raw))
				(all #"yq_from G M W N F i m h u s j → ∃ a ∃ n ∃ p ∃ k ((f = ym_forget a n ∧ yb_at g a (yb_bv u40) p ∧ yb_at g n (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped R p k) ∧ yq_forget_tail g d c e t i l u p k) → ym_forget_step m g d c e t i f l u ∧ yq_done G F s i m h j"
					(!! opsElim a (!! opsElim n (!! opsElim p (!! opsElim k step)))))
				all))
		# Read and getdents64 have the same actions after the choice of event
		(def F local yq_read_tail ((g d c e t i x f l u b a n v p k set) (dummy r y z d1 o w q h1 set)) wff
			#"∃ r ∃ y ∃ z ∃ d1 ∃ o ∃ w ∃ q ∃ h1 ((ym_running y ∧ bytes_seq z k) ∧ ((linux_amd64_count k r ∧ d1 = bytes_slice z mz r ∧ h1 = q) ∨ (linux_amd64_error r ∧ d1 = bytes_empty ∧ h1 = ym_deps d b)) ∧ ((f = linux_amd64_read b a n ∧ o = linux_amd64_readEvent v k r d1) ∨ (f = linux_amd64_list b a n ∧ o = linux_amd64_listEvent v k r d1)) ∧ q = union_class (ym_deps d b) (union_class (ym_deps d a) (ym_deps d n)) ∧ ym_fill p k z (union_class h1 (ym_new i u1)) c w ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new i u1)) c e (bytes_cat t i (bytes_cat (ym_emit y o q c) u2 w)) (pAdd i (pAdd u2 k)) l)")
		(def F local yq_read_body ((R class) (g d c e t i x f l u b a n v p k set)) wff
			#"(yb_at g b (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p ∧ yb_at g n (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped R p k) ∧ yq_read_tail g d c e t i x f l u b a n v p k")
		(theorem F yq_from_read ((G M W N F R class) (i m h u s j g d c e t x f l set))
			#"yq_from G M W N F i m h u s j → ym_read_step R g d c e t i x f l u → ym_read_step m g d c e t i x f l u ∧ yq_done G F s i m h j"
			(proof
				(ready #"yq_from G M W N F i m h u s j → yq_ready G M W N F s i m h" yq_from_ready)
				(part #"yq_from G M W N F i m h u s j → u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new i u1)) c e (bytes_cat t i (bytes_cat (ym_emit y o q c) u2 w)) (pAdd i (pAdd u2 k)) l → yq_part s i (bytes_cat (ym_emit y o q c) u2 w) ∧ pAdd i (pAdd u2 k) = j" (yq_from_cat set_is_set))
				(nat #"bytes_seq z k → pNat k" bytes_nat)
				(fill #"yq_ready G M W N F s i m h → yq_part s i (bytes_cat (ym_emit y o q c) u2 w) → ym_fill p k z (union_class h1 (ym_new i u1)) c w → pNat k → ym_mapped m p k ∧ yq_same G F s i m h (pAdd i (pAdd u2 k))" yq_emit_fill)
				(end #"pAdd i (pAdd u2 k) = j → yq_same G F s i m h (pAdd i (pAdd u2 k)) → yq_done G F s i m h j" yq_same_done_eq)
				(go #"yq_from G M W N F i m h u s j → (ym_running y ∧ bytes_seq z k) ∧ ((linux_amd64_count k r ∧ d1 = bytes_slice z mz r ∧ h1 = q) ∨ (linux_amd64_error r ∧ d1 = bytes_empty ∧ h1 = ym_deps d b)) ∧ ((f = linux_amd64_read b a n ∧ o = linux_amd64_readEvent v k r d1) ∨ (f = linux_amd64_list b a n ∧ o = linux_amd64_listEvent v k r d1)) ∧ q = union_class (ym_deps d b) (union_class (ym_deps d a) (ym_deps d n)) ∧ ym_fill p k z (union_class h1 (ym_new i u1)) c w ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new i u1)) c e (bytes_cat t i (bytes_cat (ym_emit y o q c) u2 w)) (pAdd i (pAdd u2 k)) l → ym_mapped m p k ∧ yq_done G F s i m h j" (by taut ready part nat fill end))
				(tail #"yq_from G M W N F i m h u s j → yq_read_tail g d c e t i x f l u b a n v p k → ym_mapped m p k ∧ yq_done G F s i m h j"
					(!! opsElim r (!! opsElim y (!! opsElim z (!! opsElim d1 (!! opsElim o (!! opsElim w (!! opsElim q (!! opsElim h1 go)))))))))
				(body #"yq_read_body m g d c e t i x f l u b a n v p k → yq_read_body m g d c e t i x f l u b a n v p k" Lid)
				(pack #"yq_read_body m g d c e t i x f l u b a n v p k → ∃ b ∃ a ∃ n ∃ v ∃ p ∃ k yq_read_body m g d c e t i x f l u b a n v p k" (by exi body b a n v p k))
				(raw #"yq_read_body m g d c e t i x f l u b a n v p k → ym_read_step m g d c e t i x f l u" pack)
				(step #"yq_from G M W N F i m h u s j → yq_read_body R g d c e t i x f l u b a n v p k → ym_read_step m g d c e t i x f l u ∧ yq_done G F s i m h j"
					(by taut tail raw (yq_read_body R g d c e t i x f l u b a n v p k) (yq_read_body m g d c e t i x f l u b a n v p k)))
				(all #"yq_from G M W N F i m h u s j → ∃ b ∃ a ∃ n ∃ v ∃ p ∃ k yq_read_body R g d c e t i x f l u b a n v p k → ym_read_step m g d c e t i x f l u ∧ yq_done G F s i m h j"
					(!! opsElim b (!! opsElim a (!! opsElim n (!! opsElim v (!! opsElim p (!! opsElim k step)))))))
				all))
		# Write loads the whole buffer even on error
		(def F local yq_write_tail ((g d c e t i x l u b a n v p k set) (dummy r y z w q h1 set)) wff
			#"∃ r ∃ y ∃ z ∃ w ∃ q ∃ h1 ((ym_running y ∧ ((linux_amd64_count k r ∧ h1 = q) ∨ (linux_amd64_error r ∧ h1 = ym_deps d b))) ∧ q = union_class (ym_deps d b) (union_class (ym_deps d a) (ym_deps d n)) ∧ ym_take p k z h1 c w ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new (pAdd i k) u1)) c e (bytes_cat t i (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v z r) (union_class q (ym_new i k)) c))) (pAdd i (pAdd k u2)) l)")
		(def F local yq_write_body ((R class) (g d c e t i x f l u b a n v p k set)) wff
			#"(f = linux_amd64_write b a n ∧ yb_at g b (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p ∧ yb_at g n (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped R p k) ∧ yq_write_tail g d c e t i x l u b a n v p k")
		(theorem F yq_from_write ((G M W N F R class) (i m h u s j g d c e t x f l set))
			#"yq_from G M W N F i m h u s j → ym_write_step R g d c e t i x f l u → ym_write_step m g d c e t i x f l u ∧ yq_done G F s i m h j"
			(proof
				(ready #"yq_from G M W N F i m h u s j → yq_ready G M W N F s i m h" yq_from_ready)
				(part #"yq_from G M W N F i m h u s j → u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new (pAdd i k) u1)) c e (bytes_cat t i (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v z r) (union_class q (ym_new i k)) c))) (pAdd i (pAdd k u2)) l → yq_part s i (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v z r) (union_class q (ym_new i k)) c)) ∧ pAdd i (pAdd k u2) = j" (yq_from_cat set_is_set))
				(seq #"ym_take p k z h1 c w → bytes_seq z k ∧ w = ym_filled kind_read p k z h1 c" Lid)
				(nat #"bytes_seq z k → pNat k" bytes_nat)
				(take #"yq_ready G M W N F s i m h → yq_part s i (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v z r) (union_class q (ym_new i k)) c)) → ym_take p k z h1 c w → pNat k → ym_mapped m p k ∧ yq_same G F s i m h (pAdd i (pAdd k u2))" yq_take_emit)
				(end #"pAdd i (pAdd k u2) = j → yq_same G F s i m h (pAdd i (pAdd k u2)) → yq_done G F s i m h j" yq_same_done_eq)
				(go #"yq_from G M W N F i m h u s j → (ym_running y ∧ ((linux_amd64_count k r ∧ h1 = q) ∨ (linux_amd64_error r ∧ h1 = ym_deps d b))) ∧ q = union_class (ym_deps d b) (union_class (ym_deps d a) (ym_deps d n)) ∧ ym_take p k z h1 c w ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new (pAdd i k) u1)) c e (bytes_cat t i (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v z r) (union_class q (ym_new i k)) c))) (pAdd i (pAdd k u2)) l → ym_mapped m p k ∧ yq_done G F s i m h j" (by taut ready part seq nat take end))
				(tail #"yq_from G M W N F i m h u s j → yq_write_tail g d c e t i x l u b a n v p k → ym_mapped m p k ∧ yq_done G F s i m h j"
					(!! opsElim r (!! opsElim y (!! opsElim z (!! opsElim w (!! opsElim q (!! opsElim h1 go)))))))
				(body #"yq_write_body m g d c e t i x f l u b a n v p k → yq_write_body m g d c e t i x f l u b a n v p k" Lid)
				(pack #"yq_write_body m g d c e t i x f l u b a n v p k → ∃ b ∃ a ∃ n ∃ v ∃ p ∃ k yq_write_body m g d c e t i x f l u b a n v p k" (by exi body b a n v p k))
				(raw #"yq_write_body m g d c e t i x f l u b a n v p k → ym_write_step m g d c e t i x f l u" pack)
				(step #"yq_from G M W N F i m h u s j → yq_write_body R g d c e t i x f l u b a n v p k → ym_write_step m g d c e t i x f l u ∧ yq_done G F s i m h j"
					(by taut tail raw (yq_write_body R g d c e t i x f l u b a n v p k) (yq_write_body m g d c e t i x f l u b a n v p k)))
				(all #"yq_from G M W N F i m h u s j → ∃ b ∃ a ∃ n ∃ v ∃ p ∃ k yq_write_body R g d c e t i x f l u b a n v p k → ym_write_step m g d c e t i x f l u ∧ yq_done G F s i m h j"
					(!! opsElim b (!! opsElim a (!! opsElim n (!! opsElim v (!! opsElim p (!! opsElim k step)))))))
				all))
	))
