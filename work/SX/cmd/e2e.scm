# The end-to-end corollary of `ya-prove sx` on the compiler: the command's theorem `R = sx_ok O` (R the compile
# `r34_compile m a b k` of cc/full's export, O the octets written), the composite bridge from it to the old compile
# (O decodes to the ELF `sxb_natl O` of `ws_if H (bk_okv ..) bk_error`, M Args B K the decoded inputs), the old
# premises for M and the acceptance H give `sxtop_e2e` for that ELF
(define-library (SX cmd e2e)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (SX top e2e) F) SX/top/e2e:)
		(prefix (only (SX cc full yair) F) SX/cc/full/yair:)
		(prefix (only (SX bridge bridge) F) SX/bridge/bridge:))
	(export F)
	(begin
		(define F (unit "SX/cmd/e2e"))
		(import-unit F SX/top/e2e:F)
		(import-unit F SX/cc/full/yair:F)
		(import-unit F SX/bridge/bridge:F)
		(theorem F pub sxc_e2e ((H wff) (R O M Args B K class) (p r tr bit set) (bound k set)
				(hc #"R = sx_ok O") (hb #"R = sx_ok O -> ws_if H (bk_okv (sxb_natl O)) bk_error = p4c_compile (r34_blocks M) (r34_data M Args B K)")
				(hp #"(ws_valid M /\ fg_room M B (r34_depth M)) /\ (fg_stk (ws_params (fe_fn M mz)) Args /\ (paLT K u20 /\ H))"))
			#"a64_start (sxb_natl O) p -> x_state (sxb_natl O) p r -> p4c_run (sxb_natl O) p r tr bit -> zEmpty tr /\ ((bit = mz /\ E. k fe_wRet M B Args k) \/ (bit = u1 /\ fe_wTrap M B Args))"
			'(ax_mp (ax_mp hp (Lsyl anr (Lsyl anr anr))) (ax_mp (ax_mp hp (Lsyl anl (Lsyl anr anr))) (ax_mp (ax_mp hp (Lsyl anl anr))
				(ax_mp (ax_mp hp (Lsyl anr anl)) (ax_mp (ax_mp hp (Lsyl anl anl)) (ax_mp (ax_mp hc hb) (!! sxtop_e2e k))))))))))
