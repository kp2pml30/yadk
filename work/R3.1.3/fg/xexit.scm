# Transpiled once from R3.1.3/fg/xexit.mm1 at 53d8059; this is the source
(define-library (R3.1.3 fg xexit)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 fg xworld) F) R3.1.3/fg/xworld:)
		(prefix (only (R3.1.3 fg xmemTy) F) R3.1.3/fg/xmemTy:)
		(prefix (only (R3.1.3 fg term) F) R3.1.3/fg/term:)
		(only (R3.1.1 stage R2.2-zf.1b validation example) ws-xlt ws-xnk)
		(only (R3.1.3 fg xmemDefs) fgxm-add)
		(only (R3.1.3 stage R3.1.2 fe xsim) fes-dblR))
	(export F)
	(begin
		(define F (unit "R3.1.3/fg/xexit"))
		(import-unit F R3.1.3/fg/xworld:F)
		(import-unit F R3.1.3/fg/xmemTy:F)
		(import-unit F R3.1.3/fg/term:F)
		# The helper and caller require at most five slots each; depth one and budget nine fit the word registers
		(theorem F fgxm_cap9 () #"paLT (Tb0 fgxm_nine) word_mod64"
			(mm1-proof
				(let* ((lt5 `(ordTrans ,(ws-xnk 5) ,(ws-xlt 5 7) fes_lt7u8)))
					(let*
						((lt9
								`(ordTrans ,(ws-xnk 9) ,(ws-xlt 9 10) (mpbi (fes_ltCongL ,(fgxm-add 5 5)) (fes_dbl2 ,(ws-xnk 5) tu8 ,lt5)))))
						(fresh
							(fes-dblR 59 '(gd0 (pSuccNat ws_n8Nat)) 'tu20
								(list 'fes_dbl2 (ws-xnk 9) 'tu10 lt9)))))))
		(theorem F fgxm_room () #"fg_room fgxm_mod fgxm_nine (ms mz)"
			(mm1-proof
				(let*
					((n9 (ws-xnk 9))
						(branch
							(lambda (cost k)
								`(exp (mpbird (Lsyl fes_ltCongL (Taddeq2d (mEqTrd (Lsyl ws_costEq anr) (La1i ,cost)))) (La1i (ordTrans (pAddNat ,(ws-xnk 9) ,(ws-xnk k)) (ax_mp tru (fgl_ltAdd (La1i ,(ws-xnk 9)) (La1i ,(ws-xnk k)) (La1i ,(ws-xlt k 9)))) fgxm_cap9)))))))
					(fresh
						`(iani
							(iani (iani ,n9 (pSuccNat pZeroNat))
								(mpbir (fes_ltCongL (Tb0mul21 ,n9)) fgxm_cap9))
							(!! ax_gen i
								(!! ax_gen f (Lmpd fgxm_fCases (eord ,(branch 'fgxm_cost0 5) ,(branch 'fgxm_cost1 4))))))))))
		(theorem F fgxm_stk () #"fg_stk (ws_params (fe_fn fgxm_mod mz)) ws_xArgs"
			'(mpbir (fgx_stkA fgxm_params) fgx_stk))
		(theorem F fgxm_outcome ((c0 w bit set) (bound c o set))
			#"fe_world word_V (fe_prog fgxm_mod) fgxm_nine w /\ fe_mentry fgxm_mod ws_xArgs c0 w -> bit = u1 -> E. c E. o (yReach (ir_machine word_V (fe_prog fgxm_mod)) c0 c /\ yRun (ir_machine word_V (fe_prog fgxm_mod)) c o /\ yExit word_V o bit)"
			(fresh
				'(exp @ Lsyl (eximi @ eximi anl) @ Lmpd (Lsyl orr @ iand anr (La1i fgxm_trap)) @ Lmpd anlr @
					Lmpd anll @ La1i
					(ax_mp fgxm_stk @ ax_mp fgxm_room @ ax_mp fgxm_deep @ ax_mp fgxm_valid
						(! fe_termGen #"fgxm_mod" #"fgxm_nine" #"ms mz" #"ws_xArgs" #"bytes_empty" c0 w bit)))))
		# An initialized compiled run actually exits with bit 1 after the helper returns
		(theorem F pub fgxm_exit ((bound c0 w bit c o set))
			#"E. c0 E. w (fe_world word_V (fe_prog fgxm_mod) fgxm_nine w /\ fe_mentry fgxm_mod ws_xArgs c0 w /\ E. bit (bit = u1 /\ E. c E. o (yReach (ir_machine word_V (fe_prog fgxm_mod)) c0 c /\ yRun (ir_machine word_V (fe_prog fgxm_mod)) c o /\ yExit word_V o bit)))"
			(fresh
				'(ax_mp fgxm_world @ eximi @ eximi @ iand Lid @ Lmpd (La1i (ws_natSet tu1)) @ !! eximd bit @
					exp @ iand anr (sylc fgxm_outcome anl anr))))))
