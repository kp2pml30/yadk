# The end-to-end corollary of `ya-prove sx` on the compiler: the command's theorem C (`c_r34_compile m a b k = OUT`),
# the composite bridge from C to the old compile (OUT decodes to `ws_if H (bk_okv El) bk_error`, M Args B K the
# decoded inputs), the old premises for M and the acceptance H give `sxtop_e2e` for the ELF El
(define-library (SX cmd e2e)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (SX top e2e) F) SX/top/e2e:))
	(export F)
	(begin
		(define F (unit "SX/cmd/e2e"))
		(import-unit F SX/top/e2e:F)
		(theorem F pub sxc_e2e ((C H wff) (El M Args B K class) (p r tr bit set) (bound k set)
				(hc #"C") (hb #"C -> ws_if H (bk_okv El) bk_error = p4c_compile (r34_blocks M) (r34_data M Args B K)")
				(hp #"(ws_valid M /\ fg_room M B (r34_depth M)) /\ (fg_stk (ws_params (fe_fn M mz)) Args /\ (paLT K u20 /\ H))"))
			#"a64_start El p -> x_state El p r -> p4c_run El p r tr bit -> zEmpty tr /\ ((bit = mz /\ E. k fe_wRet M B Args k) \/ (bit = u1 /\ fe_wTrap M B Args))"
			'(ax_mp (ax_mp hp (Lsyl anr (Lsyl anr anr))) (ax_mp (ax_mp hp (Lsyl anl (Lsyl anr anr))) (ax_mp (ax_mp hp (Lsyl anl anr))
				(ax_mp (ax_mp hp (Lsyl anr anl)) (ax_mp (ax_mp hp (Lsyl anl anl)) (ax_mp (ax_mp hc hb) (!! sxtop_e2e k))))))))))
