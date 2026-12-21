# Transpiled once from R3.1.3/fg/xmem2.mm1 at 53d8059; this is the source
(define-library (frontend wasm module xmem2)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend wasm module xmem2Trace) F) frontend/wasm/module/xmem2Trace:)
		(prefix (only (frontend wasm module xmem2Ty) F) frontend/wasm/module/xmem2Ty:)
		(prefix (only (frontend wasm module xexit) F) frontend/wasm/module/xexit:)
		(only (model wasm validation example) ws-xlt ws-xnk)
		(only (frontend wasm instr mem) fem-app)
		(only (frontend wasm instr memFacts) fem-cj)
		(only (frontend wasm instr xworld) few-cell))
	(export F)
	(begin
		(define F (unit "frontend/wasm/module/xmem2"))
		(import-unit F frontend/wasm/module/xmem2Trace:F)
		(import-unit F frontend/wasm/module/xmem2Ty:F)
		(import-unit F frontend/wasm/module/xexit:F)
		(theorem F fg2_params () #"ws_params (fe_fn fg2_mod mz) = ws_params (fe_fn ws_xMod mz)"
			'(mEqTr (mEqTr (ws_fstEq fg2_at0) ws_getParams) (Teqcom few_params)))
		(theorem F fg2_entry ((c w set)) #"fe_entry ws_xMod ws_xArgs c w -> fe_entry fg2_mod ws_xArgs c w"
			'(!! eximi aux1 @ iand anl (Lsyl (bi2i (fgxm_stackT fg2_params)) anr)))
		(theorem F fg2_hz () #"fe_hz fg2_mod = u10000"
			(let* ((eq '(pMulEq (mEqTr ws_getPages (Teqcom ws_getPages)) mEqId)))
				`(mEqTr (fgxm_lit ,eq) (mEqTr fem_xHz (mEqTr (Teqcom ,eq) fg2_size)))))
		(theorem F fg2_oct () #"fem_oct fg2_mod"
			(mm1-proof
				(let*
					((hv
							'(mEqTrd (La1i (mEqTr (ws_ifT fg2_fit) (ws_atEq fg2_image mEqId)))
								(Lmpd (mpbid (La1i (ax_mp fg2_hz ordLtCongR)) (Lsyl anr anr)) (Lmpd (Lsyl indNatCv (Lsyl anl anr)) (La1i (ax_mp tu10000 ws_repAt0)))))))
					(refine
						`(ax_mp tru
							(!! iald i
								(exp (iand (mpbird (Lsyl bNatCong ,hv) (La1i pZeroNat)) (mpbird (Lsyl word_ltCongL ,hv) (La1i fem_zLt8))))))))))
		(def F local fg2_startW ((dummy c w set)) wff
			#"E. c E. w (fe_world word_V (fe_prog fg2_mod) fgxm_nine w /\ fe_mentry fg2_mod ws_xArgs c w)")
		(theorem F fg2_world () #"fg2_startW"
			(begin (define (x i) (fem-cj i 10)) (define (x1 i) (list 'Lsyl (x i) 'anl))
				(define world
					(list 'Lmpd (x1 4)
						(list 'Lmpd (x1 3)
							(list 'Lmpd (x1 2) (list 'sylc '(fgxm_tables fgxm_b9) (x1 10) (x1 5))))))
				(define hinit
					(fem-app 'fem_heapW
						(list (x1 10) (list 'Lsyl 'graph_putAt (x1 9)) (x1 7) (x1 6) '(La1i fg2_oct))))
				`(ax_mp tru
					(!! opsUse z (La1i (! few_tabSet #"cz" #"mz" #"mz" z))
						(!! opsUse o (La1i (! few_tabSet #"ms mz" #"pMul (ms mz) u100000000" #"mz" o))
							(!! opsUse b (La1i (! few_tabSet #"ms mz" #"fgxm_nine" #"mz" b)) (!! opsUse d (La1i (! few_bank z o b)) (!! opsUse m (La1i (ax_mp fg2_oct (! fem_tabSet m #"fg2_mod"))) (!! opsUse h (La1i ir_czIsSet) (!! opsUse g0 (La1i emptySet) (!! opsUse g (La1i (! graph_putExists g0 h m g)) (!! opsUse w (La1i (! orderedPairExists g d w)) (Lmpd (Lmpd ,(x 3) (sylc few_entry ,(x 10) (Lsyl ,(few-cell 0) ,(x 5)))) (Lcom12 (!! eex c (Lcom12 (exp (Lsyl (!! iex c) (Lsyl (!! iex w) (iand ,world (iand (Lsyl fg2_entry anr) ,hinit)))))))))))))))))))))
		(theorem F fg2_room () #"fg_room fg2_mod fgxm_nine (ms mz)"
			(mm1-proof
				(let*
					((n9 (ws-xnk 9))
						(branch
							(lambda (cost k)
								`(exp (mpbird (Lsyl fes_ltCongL (Taddeq2d (mEqTrd (Lsyl ws_costEq anr) (La1i ,cost)))) (La1i (ordTrans (pAddNat ,(ws-xnk 9) ,(ws-xnk k)) (ax_mp tru (fgl_ltAdd (La1i ,(ws-xnk 9)) (La1i ,(ws-xnk k)) (La1i ,(ws-xlt k 9)))) fgxm_cap9)))))))
					(refine
						`(iani
							(iani (iani ,n9 (pSuccNat pZeroNat))
								(mpbir (fes_ltCongL (Tb0mul21 ,n9)) fgxm_cap9))
							(!! ax_gen i
								(!! ax_gen f (Lmpd fg2_fCases (eord ,(branch 'fg2_cost0 4) ,(branch 'fg2_cost1 5))))))))))
		(theorem F fg2_stk () #"fg_stk (ws_params (fe_fn fg2_mod mz)) ws_xArgs"
			'(mpbir (fgx_stkA fg2_params) fgx_stk))
		(theorem F fg2_outcome ((c0 w bit set) (bound c o set))
			#"fe_world word_V (fe_prog fg2_mod) fgxm_nine w /\ fe_mentry fg2_mod ws_xArgs c0 w -> bit = u1 -> E. c E. o (yReach (ir_machine word_V (fe_prog fg2_mod)) c0 c /\ yRun (ir_machine word_V (fe_prog fg2_mod)) c o /\ yExit word_V o bit)"
			'(exp @ Lsyl (eximi @ eximi anl) @ Lmpd (Lsyl orr @ iand anr (La1i fg2_trap)) @ Lmpd anlr @
				Lmpd anll @ La1i
				(ax_mp fg2_stk @ ax_mp fg2_room @ ax_mp fg2_deep @ ax_mp fg2_valid
					(! fe_termGen #"fg2_mod" #"fgxm_nine" #"ms mz" #"ws_xArgs" #"bytes_empty" c0 w bit))))
		# A closed compiled execution exits with bit 1 after the caller reloads the callee's byte
		(theorem F pub fg2_exit ((bound c0 w bit c o set))
			#"E. c0 E. w (fe_world word_V (fe_prog fg2_mod) fgxm_nine w /\ fe_mentry fg2_mod ws_xArgs c0 w /\ E. bit (bit = u1 /\ E. c E. o (yReach (ir_machine word_V (fe_prog fg2_mod)) c0 c /\ yRun (ir_machine word_V (fe_prog fg2_mod)) c o /\ yExit word_V o bit)))"
			'(ax_mp fg2_world @ eximi @ eximi @ iand Lid @ Lmpd (La1i (ws_natSet tu1)) @ !! eximd bit @
				exp @ iand anr (sylc fg2_outcome anl anr)))))
