(define-library (model yair raw probermw)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw syncpairsys) F) model/yair/raw/syncpairsys:)
		(prefix (only (model yair raw combine) F) model/yair/raw/combine:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/probermw"))
		(import-unit F model/yair/raw/syncpairsys:F)
		(import-unit F model/yair/raw/combine:F)
		# Both updates have an exclusive read, possibly with a different order
		(theorem F yc_sync_ex ((M W N P K O Y D A C class) (t z set))
			#"yc_last M W N (ym_word P K) z → yc_sync M W N (ym_ex kind_read P K O Y D A C) (ym_ex kind_read P K t z D A C)"
			(proof
				(h #"yc_last M W N (ym_word P K) z → yc_sync M W N (ym_action (pair kind_read (pair (ym_word P K) (pair O (pair Y excl_yes)))) D A C) (ym_action (pair kind_read (pair (ym_word P K) (pair t (pair z excl_yes)))) D A C)" (yc_sync_read ym_word_set set_is_set set_is_set ym_yes_set))
				h))
		(theorem F yc_ex_set ((T P K O Y D A C class)) #"is_set (ym_ex T P K O Y D A C)" 'ym_action_set)
		(theorem F yc_ex_not_read ((P K O X D A C class)) #"¬ yc_kind (ym_ex kind_write P K O X D A C) = kind_read"
			(proof
				(h #"¬ yc_kind (ym_action (pair kind_write (pair (ym_word P K) (pair O (pair X excl_yes)))) D A C) = kind_read" yc_write_not_read)
				h))
		(theorem F yc_probe_old ((M W N Q K A I B J class))
			#"K = I ∧ Q = A → yc_block M W N A I B J u1 → yc_block M W N Q K B J u1"
			(proof
				(c #"K = I ∧ Q = A → (yc_block M W N Q K B J u1 ↔ yc_block M W N A I B J u1)" (by congr))
				(by taut c)))
		# The new sequence and its length are sets by the block
		(theorem F yc_probe_way_pack ((bound m r set) (H wff) (P (wff m r)) (M W N Q K B J class) (h #"H → m = J ∧ r = B → P"))
			#"H → yc_block M W N Q K B J u1 → ∃ m ∃ r (P ∧ yc_block M W N Q K r m u1)"
			(proof
				(s #"yc_block M W N Q K B J u1 → seq_of B J seq_univ" yc_block_seq_r)
				(b #"seq_of B J seq_univ → ∃ r r = B" (!! seq_materialize r))
				(j #"seq_of B J seq_univ → ∃ m m = J" (Lsyl (!! eximi m anr) seq_nat))
				(c #"m = J ∧ r = B → (yc_block M W N Q K r m u1 ↔ yc_block M W N Q K B J u1)" (by congr))
				(g #"H ∧ yc_block M W N Q K B J u1 ∧ m = J → r = B → P ∧ yc_block M W N Q K r m u1" (by taut h c))
				(f #"H ∧ yc_block M W N Q K B J u1 → m = J → ∃ r (P ∧ yc_block M W N Q K r m u1)" (exp (Lmpd (Lsyl b (Lsyl s anlr)) (!! eximd r g))))
				(exp (Lmpd (Lsyl j (Lsyl s anr)) (!! eximd m f)))))
		(theorem F yc_probe_pair ((M W N P K O Y D A C U X V E class) (t z set))
			#"yc_last M W N (ym_word P K) z → yc_block M W N (ym_two (ym_ex kind_read P K O Y D A C) (ym_ex kind_write P K U X E A C)) u2 (ym_two (ym_ex kind_read P K t z D A C) (ym_ex kind_write P K U V E A C)) u2 u1"
			'(mpi yc_ex_not_read (mpi yc_ex_not_read (Lsyl (yc_block_two_two yc_ex_set yc_ex_set yc_ex_set yc_ex_set) yc_sync_ex))))
		(theorem F yc_probe_rmw_of ((f d c a k b p z v t o i w x m r set))
			#"f = ym_rmw t a k b o ∧ ym_update_orders o i w ∧ ym_combine t (pMul u8 k) z v x → m = u2 ∧ r = ym_two (ym_ex kind_read p k i z empty_class (ym_deps d a) c) (ym_ex kind_write p k w x (ym_deps d b) (ym_deps d a) c) → ym_rmw_way f d c a k b p z v m r"
			(proof
				(g #"(f = ym_rmw t a k b o ∧ ym_update_orders o i w ∧ ym_combine t (pMul u8 k) z v x) ∧ (m = u2 ∧ r = ym_two (ym_ex kind_read p k i z empty_class (ym_deps d a) c) (ym_ex kind_write p k w x (ym_deps d b) (ym_deps d a) c)) → (f = ym_rmw t a k b o ∧ ym_update_orders o i w ∧ ym_combine t (pMul u8 k) z v x) ∧ (m = u2 ∧ r = ym_two (ym_ex kind_read p k i z empty_class (ym_deps d a) c) (ym_ex kind_write p k w x (ym_deps d b) (ym_deps d a) c))" Lid)
				(h #"(f = ym_rmw t a k b o ∧ ym_update_orders o i w ∧ ym_combine t (pMul u8 k) z v x) ∧ (m = u2 ∧ r = ym_two (ym_ex kind_read p k i z empty_class (ym_deps d a) c) (ym_ex kind_write p k w x (ym_deps d b) (ym_deps d a) c)) → ym_rmw_way f d c a k b p z v m r" (by exi g t o i w x))
				(exp h)))
		(theorem F yc_probe_rmw ((M W N class) (f d c a k b p y v n q z set) (bound m r set))
			#"yb_bits (pMul u8 k) z ∧ yc_last M W N (ym_word p k) z → ym_rmw_way f d c a k b p y v n q → ∃ m ∃ r (ym_rmw_way f d c a k b p z v m r ∧ yc_block M W N q n r m u1)"
			(proof
				(new #"ym_combine t (pMul u8 k) y v e → yb_bits (pMul u8 k) z → ∃ x ym_combine t (pMul u8 k) z v x" (!! yp_recombine x))
				(block #"n = u2 ∧ q = ym_two (ym_ex kind_read p k i y empty_class (ym_deps d a) c) (ym_ex kind_write p k w e (ym_deps d b) (ym_deps d a) c) → yc_last M W N (ym_word p k) z → yc_block M W N q n (ym_two (ym_ex kind_read p k i z empty_class (ym_deps d a) c) (ym_ex kind_write p k w x (ym_deps d b) (ym_deps d a) c)) u2 u1" (syl5 yc_probe_pair yc_probe_old))
				(pack #"f = ym_rmw t a k b o ∧ ym_update_orders o i w ∧ ym_combine t (pMul u8 k) z v x → yc_block M W N q n (ym_two (ym_ex kind_read p k i z empty_class (ym_deps d a) c) (ym_ex kind_write p k w x (ym_deps d b) (ym_deps d a) c)) u2 u1 → ∃ m ∃ r (ym_rmw_way f d c a k b p z v m r ∧ yc_block M W N q n r m u1)" (!! yc_probe_way_pack m r yc_probe_rmw_of))
				(go #"yc_last M W N (ym_word p k) z ∧ (f = ym_rmw t a k b o ∧ ym_update_orders o i w) ∧ (n = u2 ∧ q = ym_two (ym_ex kind_read p k i y empty_class (ym_deps d a) c) (ym_ex kind_write p k w e (ym_deps d b) (ym_deps d a) c)) → ym_combine t (pMul u8 k) z v x → ∃ m ∃ r (ym_rmw_way f d c a k b p z v m r ∧ yc_block M W N q n r m u1)" (by taut block pack))
				(some #"yc_last M W N (ym_word p k) z ∧ (f = ym_rmw t a k b o ∧ ym_update_orders o i w) ∧ (n = u2 ∧ q = ym_two (ym_ex kind_read p k i y empty_class (ym_deps d a) c) (ym_ex kind_write p k w e (ym_deps d b) (ym_deps d a) c)) → ∃ x ym_combine t (pMul u8 k) z v x → ∃ m ∃ r (ym_rmw_way f d c a k b p z v m r ∧ yc_block M W N q n r m u1)" (!! opsElim x go))
				(step #"yb_bits (pMul u8 k) z ∧ yc_last M W N (ym_word p k) z → (f = ym_rmw t a k b o ∧ ym_update_orders o i w ∧ ym_combine t (pMul u8 k) y v e) ∧ (n = u2 ∧ q = ym_two (ym_ex kind_read p k i y empty_class (ym_deps d a) c) (ym_ex kind_write p k w e (ym_deps d b) (ym_deps d a) c)) → ∃ m ∃ r (ym_rmw_way f d c a k b p z v m r ∧ yc_block M W N q n r m u1)" (by taut new some))
				(!! opsElim t (!! opsElim o (!! opsElim i (!! opsElim w (!! opsElim e step)))))))
	))
