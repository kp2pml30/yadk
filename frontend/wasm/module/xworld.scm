# Transpiled once from R3.1.3/fg/xworld.mm1 at 53d8059; this is the source
(define-library (frontend wasm module xworld)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend wasm module xmem) F) frontend/wasm/module/xmem:)
		(prefix (only (frontend wasm module xre) F) frontend/wasm/module/xre:)
		(only (model wasm core cong) ws-cc ws-cw)
		(only (model wasm validation example) ws-xlt ws-xnk)
		(only (frontend wasm instr mem) fem-app)
		(only (frontend wasm instr memFacts) fem-cj)
		(only (frontend wasm module xmemDefs) fgxm-add)
		(only (model yair irTyping) irt-expn irt-iands)
		(only (frontend wasm instr xworld) few-cell few-cellPf few-set))
	(export F)
	(begin
		(define F (unit "frontend/wasm/module/xworld"))
		(import-unit F frontend/wasm/module/xmem:F)
		(import-unit F frontend/wasm/module/xre:F)
		# Code slots initially hold the end-block address, which belongs to every compiled module
		(theorem F fgxm_vEnd ((M class) (bound t x set))
			#"t = ir_tCode fe_S0 -> finiteNat x -> x = mz -> ir_val word_V (fe_prog M) t x"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(tac-bind (few-set '(fe_S0))
						(lambda (%u1)
							(tac-return
								`(exp @ exp @ !! opsUse s (La1i ,%u1) @ orld @ orld @ orrd @ Lsyl (!! iex s) @ iand (mEqTrd an3l @ sylc ir_pairEq (La1i mEqId) (Lsyl Teqcom anr)) (Lmpd (Lsyl fev_blkSub @ Lsyl fev_subRoot @ orld @ orld @ orrd anlr) @ !! eximd b @ exp @ mpbid (sem_celA @ sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq (Lsyl Teqcom (Lsyl anr anl)) (La1i mEqId)) anr))))))))
		(theorem F fgxm_tables ((M B class) (bound z o b set) (g d w set) (hB #"ws_w64 B"))
			#"zOp g d w -> few_bankP d z o b -> z = few_tab cz mz mz -> o = few_tab (ms mz) (pMul (ms mz) u100000000) mz -> b = few_tab (ms mz) B mz -> fe_world word_V (fe_prog M) B w"
			(mm1-proof
				(let*
					((zero '(few_hv pZeroNat pZeroNat (few_v64 wasm_zeroLt64) (few_v64 wasm_zeroLt64)))
						(code '(few_hv pZeroNat pZeroNat fgxm_vEnd fgxm_vEnd))
						(stk '(few_hv few_x32Nat pZeroNat (few_v64 few_x32Lt) (few_v64 wasm_zeroLt64)))
						(bt '(few_hv (ax_mp hB anl) pZeroNat (few_v64 (ax_mp hB anr)) (few_v64 wasm_zeroLt64)))
						(word '(ir_tWord (ir_w64))) (sig '(ir_tCode (fe_S0))))
					(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27)
						(tac-bind
							(tac-bind (few-cellPf 0 stk word 'anlr)
								(lambda (%v3) (tac-bind (few-cellPf 1 zero word 'anllr) (lambda (%v4) (tac-bind (few-cellPf 2 zero word 'anllr) (lambda (%v5) (tac-bind (few-cellPf 3 zero word 'anllr) (lambda (%v6) (tac-bind (few-cellPf 4 zero word 'anllr) (lambda (%v7) (tac-bind (few-cellPf 5 zero word 'anllr) (lambda (%v8) (tac-bind (few-cellPf 6 code sig 'anllr) (lambda (%v9) (tac-bind (few-cellPf 7 code sig 'anllr) (lambda (%v10) (tac-bind (few-cellPf 8 bt word 'anr) (lambda (%v11) (tac-return (irt-iands %v3 %v4 %v5 %v6 %v7 %v8 %v9 %v10 %v11 `(Lmpd anr (sylc (few_budget hB) an4l (Lsyl ,(few-cell 8) an3lr)))))))))))))))))))))))
							(lambda (%v12) (tac-return (irt-expn 5 %v12))))))))
		(theorem F fgxm_params () #"ws_params (fe_fn fgxm_mod mz) = ws_params (fe_fn ws_xMod mz)"
			'(mEqTr (mEqTr (ws_fstEq fgxm_at0) ws_getParams) (Teqcom few_params)))
		(theorem F fgxm_stackT ((S T K class) (sp w set))
			#"S = T -> (fe_stack S K sp w <-> fe_stack T K sp w)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (ws-cw '(fe_stack S K sp w) 'S))))
		(theorem F fgxm_entry ((c w set)) #"fe_entry ws_xMod ws_xArgs c w -> fe_entry fgxm_mod ws_xArgs c w"
			'(!! eximi aux1 @ iand anl (Lsyl (bi2i (fgxm_stackT fgxm_params)) anr)))
		(theorem F fgxm_b9 () #"ws_w64 fgxm_nine"
			`(iani ,(ws-xnk 9) @ ordTrans ,(ws-xnk 9) (mpbir (ordLtCongR ,(fgxm-add 8 8)) ,(ws-xlt 9 16))
				fgx_lt16))
		(theorem F fgxm_lit ((A B class)) #"A = B -> fe_lit A = fe_lit B"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (ws-cc '(fe_lit A) 'A))))
		(theorem F fgxm_hz () #"fe_hz fgxm_mod = u10000"
			(let* ((eq '(pMulEq (mEqTr ws_getPages (Teqcom ws_getPages)) mEqId)))
				`(mEqTr (fgxm_lit ,eq) (mEqTr fem_xHz (mEqTr (Teqcom ,eq) fgxm_size)))))
		(theorem F fgxm_oct () #"fem_oct fgxm_mod"
			(mm1-proof
				(let*
					((hv
							'(mEqTrd (La1i (mEqTr (ws_ifT fgxm_fit) (ws_atEq fgxm_image mEqId)))
								(Lmpd (mpbid (La1i (ax_mp fgxm_hz ordLtCongR)) (Lsyl anr anr)) (Lmpd (Lsyl indNatCv (Lsyl anl anr)) (La1i (ax_mp tu10000 ws_repAt0)))))))
					(refine
						`(ax_mp tru
							(!! iald i
								(exp (iand (mpbird (Lsyl bNatCong ,hv) (La1i pZeroNat)) (mpbird (Lsyl word_ltCongL ,hv) (La1i fem_zLt8))))))))))
		(def F local fgxm_startW ((dummy c w set)) wff
			#"E. c E. w (fe_world word_V (fe_prog fgxm_mod) fgxm_nine w /\ fe_mentry fgxm_mod ws_xArgs c w)")
		(theorem F fgxm_startWorld () #"fgxm_startW"
			(begin (define (x i) (fem-cj i 10)) (define (x1 i) (list 'Lsyl (x i) 'anl))
				(define world
					(list 'Lmpd (x1 4)
						(list 'Lmpd (x1 3)
							(list 'Lmpd (x1 2) (list 'sylc '(fgxm_tables fgxm_b9) (x1 10) (x1 5))))))
				(define hinit
					(fem-app 'fem_heapW
						(list (x1 10) (list 'Lsyl 'graph_putAt (x1 9)) (x1 7) (x1 6) '(La1i fgxm_oct))))
				`(ax_mp tru
					(!! opsUse z (La1i (! few_tabSet #"cz" #"mz" #"mz" z))
						(!! opsUse o (La1i (! few_tabSet #"ms mz" #"pMul (ms mz) u100000000" #"mz" o))
							(!! opsUse b (La1i (! few_tabSet #"ms mz" #"fgxm_nine" #"mz" b)) (!! opsUse d (La1i (! few_bank z o b)) (!! opsUse m (La1i (ax_mp fgxm_oct (! fem_tabSet m #"fgxm_mod"))) (!! opsUse h (La1i ir_czIsSet) (!! opsUse g0 (La1i emptySet) (!! opsUse g (La1i (! graph_putExists g0 h m g)) (!! opsUse w (La1i (! orderedPairExists g d w)) (Lmpd (Lmpd ,(x 3) (sylc few_entry ,(x 10) (Lsyl ,(few-cell 0) ,(x 5)))) (Lcom12 (!! eex c (Lcom12 (exp (Lsyl (!! iex c) (Lsyl (!! iex w) (iand ,world (iand (Lsyl fgxm_entry anr) ,hinit)))))))))))))))))))))
		# A memory entry and a world for the compiled helper fixture coexist
		(theorem F pub fgxm_world ((bound c w set))
			#"E. c E. w (fe_world word_V (fe_prog fgxm_mod) fgxm_nine w /\ fe_mentry fgxm_mod ws_xArgs c w)"
			'fgxm_startWorld)))
