(define-library (R3.1.3 fwd witness)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 fwd noLoop) F) R3.1.3/fwd/noLoop:)
		(prefix (only (R3.1.3 top witness) F) R3.1.3/top/witness:)
		(only (model amd64 mem sem) bkM-lt bkM-mul bkM-nat bkM-suc)
		(only (R3.1.3 stagebe R3.2.3 x xsLib) xs-pw))
	(export F)
	(begin
		(define F (unit "R3.1.3/fwd/witness"))
		(import-unit F R3.1.3/fwd/noLoop:F)
		(import-unit F R3.1.3/top/witness:F)
		(define nine (let loop ((k 9)) (if (= k 0) 'mEqId `(mEqTr (Tsuceq ,(loop (- k 1))) ,(bkM-suc (- k 1))))))
		(define pow `(xs_pwV ,(bkM-nat 32) ,(xs-pw 5)))
		(theorem F pub twn_input () #"r34b_input fg2_mod ws_xArgs fgxm_nine (Tb1 u2)"
			'(ax_mp tw_premises (iand (iand (iand anl anrl) (Lsyl anrl anr)) (Lsyl anrr anr))))
		# `fg2_mod` validates at depth 1, so its least depth is 0 or 1
		(theorem F twn_depth () #"r34_depth fg2_mod = mz \/ r34_depth fg2_mod = ms mz"
			(let ((nat '(ax_mp (ax_mp fg2_valid r34_deep) anl)))
				`(ax_mp (ax_mp fg2_deep (ax_mp (pSuccNat pZeroNat) (ax_mp fg2_valid r34_depthLe)))
					(eori orr (Lsyl (eori orl (absurd (ax_mp ,nat ordZeroLeast))) (ax_mp pZeroNat (ax_mp ,nat bkS_LltSucc)))))))
		(theorem F twn_highAt ((D class)) #"D = mz \/ D = ms mz -> paLT (pMul (ms D) fgxm_nine) u20"
			(let ((at (λ (s n)
						`(mpbird (Lsyl word_ltCongL (mEqTrd (Lsyl Tmuleq1 (Lsyl Tsuceq Lid))
								(La1i (mEqTr (Tmuleq1 ,s) (mEqTr (Tmuleq2 ,nine) ,(bkM-mul n 9))))))
							(La1i ,(bkM-lt (* n 9) 32))))))
				`(eori ,(at (bkM-suc 0) 1) ,(at `(mEqTr (Tsuceq ,(bkM-suc 0)) ,(bkM-suc 1)) 2))))
		(theorem F pub twn_cap () #"r34b_cap fg2_mod fgxm_nine (Tb1 u2)"
			`(iani (mpbir (ordLtCongR ,pow) (mpbir (word_ltCongL ,nine) ,(bkM-lt 9 32)))
				(mpbir (ordLtCongR ,pow) (ax_mp twn_depth twn_highAt))))
		(theorem F twn_src ((bit set)) #"bit = u1 -> r34b_srcExit fg2_mod fgxm_nine ws_xArgs bit"
			(with-dummies (aux1) '(Lsyl orr (iand Lid (La1i fg2_trap)))))
		(theorem F pub twn_must ((p r bit set))
			#"a64_start tw_image p -> x_state tw_image p r -> bit = u1 -> r34b_must tw_image p r bit"
			'(exp (exp (Lmpd (Lsyl twn_src anr) (Lsyl (imp (ax_mp twn_cap (ax_mp twn_input r34b_noNewLoop))) anl)))))
		(theorem F pub twn_exits ((p r bit set))
			#"a64_start tw_image p -> x_state tw_image p r -> bit = u1 -> p4t_nativeExit tw_image p r bit"
			'(exp (exp (Lsyl r34b_mustRun (imp (imp twn_must))))))))
