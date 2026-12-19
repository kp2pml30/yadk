# The end-to-end corollary of `ya-prove sx` on the compiler (work/SX/cmd/cc.scm): its theorem `c_r34_compile Mi Ai
# Bi Ki = sx_ok O` over cc/full's export, the composite bridge from it to the old compile on the decoded inputs
# (sxb_mod, sxb_nats, natv; the ELF sxb_bytes O), the old premises for the decoded module and the acceptance H give
# `sxtop_e2e` for that ELF
(define-library (SX cmd e2e)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (SX top e2e) F) SX/top/e2e:)
		(prefix (only (SX cc full top compile) F) SX/cc/full/top/compile:)
		(prefix (only (SX bridge cc wasm) F) SX/bridge/cc/wasm:)
		(prefix (only (SX bridge bytes) F) SX/bridge/bytes:))
	(export F)
	(begin
		(define F (unit "SX/cmd/e2e"))
		(import-unit F SX/top/e2e:F)
		(import-unit F SX/cc/full/top/compile:F)
		(import-unit F SX/bridge/cc/wasm:F)
		(import-unit F SX/bridge/bytes:F)
		(theorem F pub sxc_e2e ((H wff) (Mi Ai Bi Ki O class) (p r tr bit set) (bound k set)
				(hc #"c_r34_compile Mi Ai Bi Ki = sx_ok O")
				(h_bridge_pending #"c_r34_compile Mi Ai Bi Ki = sx_ok O -> ws_if H (bk_okv (sxb_bytes O)) bk_error = p4c_compile (r34_blocks (sxb_mod Mi)) (r34_data (sxb_mod Mi) (sxb_nats Ai) (natv Bi) (natv Ki))")
				(hp #"(ws_valid (sxb_mod Mi) /\ fg_room (sxb_mod Mi) (natv Bi) (r34_depth (sxb_mod Mi))) /\ (fg_stk (ws_params (fe_fn (sxb_mod Mi) mz)) (sxb_nats Ai) /\ (paLT (natv Ki) u20 /\ H))"))
			#"a64_start (sxb_bytes O) p -> x_state (sxb_bytes O) p r -> p4c_run (sxb_bytes O) p r tr bit -> zEmpty tr /\ ((bit = mz /\ E. k fe_wRet (sxb_mod Mi) (natv Bi) (sxb_nats Ai) k) \/ (bit = u1 /\ fe_wTrap (sxb_mod Mi) (natv Bi) (sxb_nats Ai)))"
			'(ax_mp (ax_mp hp (Lsyl anr (Lsyl anr anr))) (ax_mp (ax_mp hp (Lsyl anl (Lsyl anr anr))) (ax_mp (ax_mp hp (Lsyl anl anr))
				(ax_mp (ax_mp hp (Lsyl anr anl)) (ax_mp (ax_mp hp (Lsyl anl anl)) (ax_mp (ax_mp hc h_bridge_pending) (!! sxtop_e2e k))))))))))
