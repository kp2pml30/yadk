# R3.1.3's slot table `p4c_E` against SX `c_p4c_E__at_cv_eq` decoded by an element decoder `Ed`: below the total, a
# slot is the decoded one, given R3.1.3's `p4c_EAt` and the slot's node, offsets and kind as premises
(define-library (SX bridge cc pe)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (SX bridge cc range) F) SX/bridge/cc/range:)
		(prefix (only (SX cc full bk cv) F) SX/cc/full/bk/cv:))
	(export F)
	(begin
		(define F (unit "SX/bridge/cc/pe"))
		(import-unit F SX/bridge/cc/range:F)
		(import-unit F SX/cc/full/bk/cv:F)
		(define (trl l) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(trl (cdr l)))))
		(define (tr . l) (trl l))
		(define (app thm . ps) (fold (λ (acc p) `(Lmpd ,p ,acc)) `(La1i ,thm) ps))
		(theorem F sxbe_atCgJ ((L J M class)) #"J = M -> bk_at L J = bk_at L M"
			'(!! mAbsCond z @ !! exeqd j @ !! exeqd x @ aneq1d @ aneq1d Teqeq2))
		# the slot at `k` by its node `(j, m, t)` and offset `q`
		(theorem F pub sxbe_at ((L D X1 X2 Ed class) (k set) (bound j m t q set)
				(hEAt #"p4c_src L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_gl L j m) t -> word_below (p4c_size L j m t) q -> p4c_ins L D j m t q (bk_at (sxb_irl Ed (c_p4c_E__at_cv_eq X1 X2)) (p4c_idx L j m t q)) -> x_at (p4c_E L D) (p4c_idx L j m t q) = bk_at (sxb_irl Ed (c_p4c_E__at_cv_eq X1 X2)) (p4c_idx L j m t q)"))
			#"p4c_src L D -> (word_below (p4c_total L) k -> E. j E. m E. t E. q (((word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) m) /\ (word_below (bk_gl L j m) t /\ word_below (p4c_size L j m t) q)) /\ (k = p4c_idx L j m t q /\ p4c_ins L D j m t q (bk_at (sxb_irl Ed (c_p4c_E__at_cv_eq X1 X2)) (p4c_idx L j m t q))))) -> word_below (p4c_total L) k -> x_at (p4c_E L D) k = bk_at (sxb_irl Ed (c_p4c_E__at_cv_eq X1 X2)) k"
			(lets ((bnd '(Lsyl anl anr)) (keq '(Lsyl anrl anr))
					(at (app 'hEAt 'anl `(Lsyl anll ,bnd) `(Lsyl anlr ,bnd) `(Lsyl anrl ,bnd) `(Lsyl anrr ,bnd) '(Lsyl anrr anr)))
					(w (tr `(Lsyl x_atCong ,keq) at `(Lsyl sxbe_atCgJ (Lsyl Teqcom ,keq)))))
				`(exp @ exp @ sylc (!! eex j @ !! eex m @ !! eex t @ !! eex q @ Lcom12 @ exp ,w) (Lmpd anr anlr) anll)))))
