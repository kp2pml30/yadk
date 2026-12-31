(define-library (model yair raw probecas)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw probermw) F) model/yair/raw/probermw:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/probecas"))
		(import-unit F model/yair/raw/probermw:F)
		# The old compare may have stored or not, independently of the new one
		(theorem F yc_probe_cas_two ((M W N class) (d l c a k b p y v x i w t n q z set))
			#"yc_last M W N (ym_word p k) z → ym_cas_does d l c a k b p y v x i w t n q → yc_block M W N q n (ym_two (ym_ex kind_read p k i z (ym_deps d b) (ym_deps d a) c) (ym_ex kind_write p k w x (ym_deps d l) (ym_deps d a) c)) u2 u1"
			(proof
				(pair #"n = u2 ∧ q = ym_two (ym_ex kind_read p k i y (ym_deps d b) (ym_deps d a) c) (ym_ex kind_write p k w x (ym_deps d l) (ym_deps d a) c) → yc_last M W N (ym_word p k) z → yc_block M W N q n (ym_two (ym_ex kind_read p k i z (ym_deps d b) (ym_deps d a) c) (ym_ex kind_write p k w x (ym_deps d l) (ym_deps d a) c)) u2 u1" (syl5 yc_probe_pair yc_probe_old))
				(one #"n = u1 ∧ q = bytes_one (ym_ex kind_read p k t y (ym_deps d b) (ym_deps d a) c) → yc_last M W N (ym_word p k) z → yc_block M W N q n (ym_two (ym_ex kind_read p k i z (ym_deps d b) (ym_deps d a) c) (ym_ex kind_write p k w x (ym_deps d l) (ym_deps d a) c)) u2 u1" (syl5 (mpi yc_ex_not_read (Lsyl (yc_block_one_two yc_ex_set yc_ex_set yc_ex_set) yc_sync_ex)) yc_probe_old))
				(by taut pair one (ym_cas_does d l c a k b p y v x i w t n q))))
		(theorem F yc_probe_cas_one ((M W N class) (d l c a k b p y v x i w t n q z set))
			#"yc_last M W N (ym_word p k) z → ym_cas_does d l c a k b p y v x i w t n q → yc_block M W N q n (bytes_one (ym_ex kind_read p k t z (ym_deps d b) (ym_deps d a) c)) u1 u1"
			(proof
				(pair #"n = u2 ∧ q = ym_two (ym_ex kind_read p k i y (ym_deps d b) (ym_deps d a) c) (ym_ex kind_write p k w x (ym_deps d l) (ym_deps d a) c) → yc_last M W N (ym_word p k) z → yc_block M W N q n (bytes_one (ym_ex kind_read p k t z (ym_deps d b) (ym_deps d a) c)) u1 u1" (syl5 (mpi yc_ex_not_read (Lsyl (yc_block_two_one yc_ex_set yc_ex_set yc_ex_set) yc_sync_ex)) yc_probe_old))
				(one #"n = u1 ∧ q = bytes_one (ym_ex kind_read p k t y (ym_deps d b) (ym_deps d a) c) → yc_last M W N (ym_word p k) z → yc_block M W N q n (bytes_one (ym_ex kind_read p k t z (ym_deps d b) (ym_deps d a) c)) u1 u1" (syl5 (Lsyl (yc_block_one_one yc_ex_set yc_ex_set) yc_sync_ex) yc_probe_old))
				(by taut pair one (ym_cas_does d l c a k b p y v x i w t n q))))
		(theorem F yc_probe_cas_does ((M W N class) (d l c a k b p y v x i w t n q z set) (bound m r set))
			#"yc_last M W N (ym_word p k) z → ym_cas_does d l c a k b p y v x i w t n q → ∃ m ∃ r (ym_cas_does d l c a k b p z v x i w t m r ∧ yc_block M W N q n r m u1)"
			(proof
				(yes #"z = v → m = u2 ∧ r = ym_two (ym_ex kind_read p k i z (ym_deps d b) (ym_deps d a) c) (ym_ex kind_write p k w x (ym_deps d l) (ym_deps d a) c) → ym_cas_does d l c a k b p z v x i w t m r" (by taut (ym_cas_does d l c a k b p z v x i w t m r)))
				(no #"¬ z = v → m = u1 ∧ r = bytes_one (ym_ex kind_read p k t z (ym_deps d b) (ym_deps d a) c) → ym_cas_does d l c a k b p z v x i w t m r" (by taut (ym_cas_does d l c a k b p z v x i w t m r)))
				(exp (casesd (Lcom12 (syl5 (imp yc_probe_cas_two) (!! yc_probe_way_pack m r yes)))
					(Lcom12 (syl5 (imp yc_probe_cas_one) (!! yc_probe_way_pack m r no)))))))
		# The orders and the operand of the store come from the same instruction
		(def F local yc_probe_compare ((g f a k b l o t x set)) wff
			#"(f = ym_cas a k b l o t ∧ (t = ord_rlx ∨ t = ord_acq)) ∧ (yb_at g l (yb_bv (pMul u8 k)) x ∧ yb_bits (pMul u8 k) x)")
		(theorem F yc_probe_cas_of ((g f d c a k b p z v l o t x i w m r set))
			#"yc_probe_compare g f a k b l o t x ∧ ym_update_orders o i w → ym_cas_does d l c a k b p z v x i w t m r → ym_cas_way g f d c a k b p z v m r"
			(proof
				(h #"ym_update_orders o i w ∧ ym_cas_does d l c a k b p z v x i w t m r → ym_update_orders o i w ∧ ym_cas_does d l c a k b p z v x i w t m r" Lid)
				(orders #"ym_update_orders o i w ∧ ym_cas_does d l c a k b p z v x i w t m r → ∃ j ∃ u (ym_update_orders o j u ∧ ym_cas_does d l c a k b p z v x j u t m r)" (by exi h i w))
				(go #"yc_probe_compare g f a k b l o t x ∧ ym_update_orders o i w ∧ ym_cas_does d l c a k b p z v x i w t m r → (f = ym_cas a k b l o t ∧ (t = ord_rlx ∨ t = ord_acq)) ∧ (yb_at g l (yb_bv (pMul u8 k)) x ∧ yb_bits (pMul u8 k) x ∧ ∃ j ∃ u (ym_update_orders o j u ∧ ym_cas_does d l c a k b p z v x j u t m r))" (by taut orders (yc_probe_compare g f a k b l o t x)))
				(way #"yc_probe_compare g f a k b l o t x ∧ ym_update_orders o i w ∧ ym_cas_does d l c a k b p z v x i w t m r → ym_cas_way g f d c a k b p z v m r" (by exi go l o t x))
				(exp way)))
		(theorem F yc_probe_cas ((M W N class) (g f d c a k b p y v n q z set) (bound m r set))
			#"yc_last M W N (ym_word p k) z → ym_cas_way g f d c a k b p y v n q → ∃ m ∃ r (ym_cas_way g f d c a k b p z v m r ∧ yc_block M W N q n r m u1)"
			(proof
				(change #"yc_last M W N (ym_word p k) z → ym_cas_does d l c a k b p y v x i w t n q → ∃ m ∃ r (ym_cas_does d l c a k b p z v x i w t m r ∧ yc_block M W N q n r m u1)" (!! yc_probe_cas_does m r))
				(way #"yc_probe_compare g f a k b l o t x ∧ ym_update_orders o i w → ∃ m ∃ r (ym_cas_does d l c a k b p z v x i w t m r ∧ yc_block M W N q n r m u1) → ∃ m ∃ r (ym_cas_way g f d c a k b p z v m r ∧ yc_block M W N q n r m u1)" (!! eximd m (!! eximd r (anim1d yc_probe_cas_of))))
				(step #"yc_last M W N (ym_word p k) z ∧ yc_probe_compare g f a k b l o t x → ym_update_orders o i w ∧ ym_cas_does d l c a k b p y v x i w t n q → ∃ m ∃ r (ym_cas_way g f d c a k b p z v m r ∧ yc_block M W N q n r m u1)" (by taut change way))
				(orders #"yc_last M W N (ym_word p k) z ∧ yc_probe_compare g f a k b l o t x → ∃ i ∃ w (ym_update_orders o i w ∧ ym_cas_does d l c a k b p y v x i w t n q) → ∃ m ∃ r (ym_cas_way g f d c a k b p z v m r ∧ yc_block M W N q n r m u1)" (!! opsElim i (!! opsElim w step)))
				(go #"yc_last M W N (ym_word p k) z → (f = ym_cas a k b l o t ∧ (t = ord_rlx ∨ t = ord_acq)) ∧ (yb_at g l (yb_bv (pMul u8 k)) x ∧ yb_bits (pMul u8 k) x ∧ ∃ i ∃ w (ym_update_orders o i w ∧ ym_cas_does d l c a k b p y v x i w t n q)) → ∃ m ∃ r (ym_cas_way g f d c a k b p z v m r ∧ yc_block M W N q n r m u1)" (by taut orders (yc_probe_compare g f a k b l o t x)))
				(!! opsElim l (!! opsElim o (!! opsElim t (!! opsElim x go))))))
	))
