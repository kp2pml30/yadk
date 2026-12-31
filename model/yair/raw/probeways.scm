(define-library (model yair raw probeways)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw probecas) F) model/yair/raw/probecas:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/probeways"))
		(import-unit F model/yair/raw/probecas:F)
		# Either kind of update can read the last word
		(theorem F yc_probe_ways ((M W N class) (g f d c a k b p y v n q z set) (bound m r set))
			#"(ym_rmw_way f d c a k b p y v n q ∨ ym_cas_way g f d c a k b p y v n q) → yb_bits (pMul u8 k) z → yc_last M W N (ym_word p k) z → ∃ m ∃ r ((ym_rmw_way f d c a k b p z v m r ∨ ym_cas_way g f d c a k b p z v m r) ∧ yc_block M W N q n r m u1)"
			(proof
				(rmw #"yb_bits (pMul u8 k) z ∧ yc_last M W N (ym_word p k) z → ym_rmw_way f d c a k b p y v n q → ∃ m ∃ r ((ym_rmw_way f d c a k b p z v m r ∨ ym_cas_way g f d c a k b p z v m r) ∧ yc_block M W N q n r m u1)" (syl6 (!! eximi m (!! eximi r (iand (orld anl) anr))) (!! yc_probe_rmw m r)))
				(cas #"yc_last M W N (ym_word p k) z → ym_cas_way g f d c a k b p y v n q → ∃ m ∃ r ((ym_rmw_way f d c a k b p z v m r ∨ ym_cas_way g f d c a k b p z v m r) ∧ yc_block M W N q n r m u1)" (syl6 (!! eximi m (!! eximi r (iand (orrd anl) anr))) (!! yc_probe_cas m r)))
				(by taut rmw cas)))
	))
