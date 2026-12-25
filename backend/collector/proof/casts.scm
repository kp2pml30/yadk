# Words of other widths in words of 64 bits
(define-library (backend collector proof casts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof tac)
		(only (backend object proof simtac) V)
		(prefix (only (backend collector proof walk) F) backend/collector/proof/walk:)
		(prefix (only (backend object proof values) F) backend/object/proof/values:)
		(prefix (only (backend amd64-baseline proof opstate) F) backend/amd64-baseline/proof/opstate:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/casts"))
		(import-unit F backend/collector/proof/walk:F)
		(import-unit F backend/object/proof/values:F)
		(import-unit F backend/amd64-baseline/proof/opstate:F)
		(theorem F pub cgr_wide ((N X class)) #"yb_bits N X -> yb_bits u40 X" (named '(Lsyl obl_ltBits abl_bitsWord)))
		(theorem F cgr_funTrunc ((k a set)) #"T. -> abp_ybFunOp (yb_trunc k a)"
			(named (dis 9 28 (put-names '() `((c ,V) (d ,V)) (λ (lf eq) (lf '(= (yb_trunc k a) (yb_trunc c d)) same))))))
		# an op FORM on the value `x` of `w` bits, with a result of `v` bits, by the proof INT of its row in `yb_int1`
		(define (does fun out int)
			`(exp (iand (La1i (ax_mp tru ,fun)) (iand (Lsyl abp_opInt (iand (iand ,same ,out) (orrd ,int))) (Lsyl anl (Lsyl anr ,out))))))
		(theorem F cgr_doesZext1 ((P L G M class) (a w v x set)) #"yb_at G a (yb_bv w) x -> yb_bits w x /\ (yb_bits v x /\ ~ paLT v w) -> obl_does P L (yb_zext v a) G M (yb_bv v) x"
			(does 'obl_funZext '(Lsyl anl anrr) '(Lsyl abp_int1Zext (iand anl (Lsyl anr anrr)))))
		(theorem F pub cgr_doesZext ((P L G M A N X class) (hA #"xSet A") (hN #"xSet N") (hX #"xSet X"))
			#"yb_at G A (yb_bv N) X -> yb_bits N X -> obl_does P L (yb_zext u40 A) G M (yb_bv u40) X"
			`(exp (sylc ,(of-names (list '(a hA) '(w hN) (list 'v (num 64)) '(x hX))
					'(imp (yb_at G a (yb_bv w) x) (imp (and (yb_bits w x) (and (yb_bits v x) (not (paLT v w)))) (obl_does P L (yb_zext v a) G M (yb_bv v) x))) 'cgr_doesZext1)
				anl (iand anr (iand (Lsyl cgr_wide anr) (Lsyl anr (Lsyl anl anr)))))))
		(theorem F cgr_doesTrunc1 ((P L G M class) (a w v x set)) #"yb_at G a (yb_bv w) x -> yb_bits v x /\ ~ paLT w v -> obl_does P L (yb_trunc v a) G M (yb_bv v) x"
			(does 'cgr_funTrunc 'anrl `(Lsyl abp_int1Trunc (iand anl (iand anrr (Lsyl obl_remExact (iand ,same anrl)))))))
		(theorem F pub cgr_doesTrunc ((P L G M A N X class) (hA #"xSet A") (hN #"xSet N") (hX #"xSet X"))
			#"yb_at G A (yb_bv u40) X -> yb_bits N X -> obl_does P L (yb_trunc N A) G M (yb_bv N) X"
			`(exp (sylc ,(of-names (list '(a hA) (list 'w (num 64)) '(v hN) '(x hX))
					'(imp (yb_at G a (yb_bv w) x) (imp (and (yb_bits v x) (not (paLT w v))) (obl_does P L (yb_trunc v a) G M (yb_bv v) x))) 'cgr_doesTrunc1)
				anl (iand anr (Lsyl anr (Lsyl anl anr))))))))
