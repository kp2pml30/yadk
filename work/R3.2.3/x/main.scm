# Transpiled once from R3.2.3/x/main.mm1 at e2fee3e7400c; this is the source
(define-library (R3.2.3 x main)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.3 x image) F) R3.2.3/x/image:)
		(prefix (only (R3.2.3 x e2e) F) R3.2.3/x/e2e:))
	(export F xc-e2e)
	(begin
		(define F (unit "R3.2.3/x/main"))
		(import-unit F R3.2.3/x/image:F)
		(import-unit F R3.2.3/x/e2e:F)
		# `fe_xProg` compiles to the two written-out images
		(theorem F pub xc_compile8 () #"bk_compile xc_L xc_D8 = bk_okv xc_elf8"
			'(ax_mp (ax_mp xc_image8 bkM_okCong) (ax_mp (ax_mp (iani xc_src8 xc_wr8) wr_iteT) Teqtr)))
		(theorem F pub xc_compile7 () #"bk_compile xc_L xc_D7 = bk_okv xc_elf7"
			'(ax_mp (ax_mp xc_image7 bkM_okCong) (ax_mp (ax_mp (iani xc_src7 xc_wr7) wr_iteT) Teqtr)))
		(define (xc-e2e comp world fin)
			(mm1-lazy
				(refine
					(list 'exp
						(list 'exp
							(list 'Lmpd (list 'La1i world)
								(list 'Lcom12 (list '!! 'eex 'c0 (list '!! 'eex 'w (list 'Lcom12 (list 'exp (list 'Lmpd (list 'Lmpd '(Lsyl anr anl) (list 'Lmpd '(Lsyl anr (Lsyl anl anl)) (list 'Lmpd '(Lsyl anl (Lsyl anl anl)) (list 'Lsyl (list '!! 'bk_refines 'aux1 'aux2 comp) '(Lsyl anl (Lsyl anl anr)))))) (list 'Lmpd '(Lsyl anr anr) (list 'Lsyl fin '(Lsyl anr (Lsyl anl anr))))))))))))))))
		# Every run of the budget-8 image exits 0 as WASM `f(1)` returns under budget 8, of the budget-7 image exits 1 as it traps
		(theorem F pub xc_e2e8 ((p r tr bit set) (bound k set))
			#"a64_start xc_elf8 p -> x_state xc_elf8 p r -> a64_run xc_elf8 p r tr bit -> zEmpty tr /\ (bit = mz /\ E. k fe_wRet ws_xMod ws_n8 ws_xArgs k)"
			(mm1-proof (xc-e2e 'xc_compile8 'xe_world8 'xe_fin8)))
		(theorem F pub xc_e2e7 ((p r tr bit set))
			#"a64_start xc_elf7 p -> x_state xc_elf7 p r -> a64_run xc_elf7 p r tr bit -> zEmpty tr /\ (bit = u1 /\ fe_wTrap ws_xMod ws_n7 ws_xArgs)"
			(mm1-proof (xc-e2e 'xc_compile7 'xe_world7 'xe_fin7)))))
