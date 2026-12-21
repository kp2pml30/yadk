# The end-to-end corollary of `ya-prove sx` on the compiler (work/SX/cmd/cc.scm): its theorem `c_r34_compile Mi Ai
# Bi Ki = sx_ok O` over cc/full's export, the typings of the inputs and the old premises for the decoded module
# (sxb_mod, sxb_nats, natv) give `sxtop_final` for the ELF sxb_bytes O
(define-library (SX cmd e2e)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (bootstrap sx-compiler top final) F) bootstrap/sx-compiler/top/final:))
	(export F)
	(begin
		(define F (unit "SX/cmd/e2e"))
		(import-unit F bootstrap/sx-compiler/top/final:F)
		(define (app f h . hs) (fold (λ (acc h) (list 'Lmpd h acc)) (list 'Lsyl f h) hs))
		(define (hyp n i) (if (= i n) (if (= n 1) 'Lid 'anr) (list 'Lsyl (hyp (- n 1) i) 'anl)))
		(theorem F pub sxc_e2e ((Mi Ai Bi Ki O class) (p r tr bit set) (bound k set)
				(hc #"c_r34_compile Mi Ai Bi Ki = sx_ok O")
				(hMi #"sx_isc_Module Mi") (hAi #"sx_isc_Seq sxt_Nat Ai") (hBi #"sx_isNat Bi") (hKi #"sx_isNat Ki")
				(hp #"(ws_valid (sxb_mod Mi) /\ fg_room (sxb_mod Mi) (natv Bi) (r34_depth (sxb_mod Mi))) /\ (fg_stk (ws_params (fe_fn (sxb_mod Mi) mz)) (sxb_nats Ai) /\ paLT (natv Ki) u20)"))
			#"a64_start (sxb_bytes O) p -> x_state (sxb_bytes O) p r -> p4c_run (sxb_bytes O) p r tr bit -> zEmpty tr /\ ((bit = mz /\ E. k fe_wRet (sxb_mod Mi) (natv Bi) (sxb_nats Ai) k) \/ (bit = u1 /\ fe_wTrap (sxb_mod Mi) (natv Bi) (sxb_nats Ai)))"
			# `ok` and the octets from `hc`
			(let* ((c (λ (h) `(La1i ,h)))
					(p (λ (sel) (c `(ax_mp hp ,sel))))
					(hd '(mEqTrd (Lsyl sx_headEq (La1i hc)) (La1i sx_headNode)))
					(el '(Lsyl sxb_bytesEq (mEqTrd (Lsyl sxtop_arg1Eq (La1i hc)) (La1i sx_arg1Node)))))
				`(exp (exp ,(app '(!! sxtop_finalAt k) (c 'hMi) (c 'hAi) (c 'hBi) (c 'hKi)
					(p '(Lsyl anl anl)) (p '(Lsyl anr anl)) (p '(Lsyl anl anr)) (p '(Lsyl anr anr)) hd el
					(hyp 3 1) (hyp 3 2) (hyp 3 3))))))))
