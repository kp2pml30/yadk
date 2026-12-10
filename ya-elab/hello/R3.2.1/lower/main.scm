# Transpiled from R3.2.1/lower/main.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R3.2.1 lower main)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R3.2.1 lower inv) F) R3.2.1/lower/inv:)
		(only (hello R3.2.1 lower inv) lwI-anl lwI-ap))
	(export F)
	(begin
		(define F (unit "R3.2.1/lower/main.mm1"))
		(import-unit F R3.2.1/lower/inv:F)
		# Headline
		(theorem F pub lw_imageElf ((M D G L X class)) #"lw_ok M D G L X -> x_elf (lw_image D G L X)"
			'(Lsyl wr_imageElf lw_wrOk))
		(theorem F pub lw_startExists ((M D G L X class))
			#"lw_ok M D G L X -> x_start (lw_image D G L X) x_entry /\ x_state (lw_image D G L X) x_entry mz"
			'(Lsyl x_elfInitial lw_imageElf))
		# Refinement: every target run from a loaded start, under any host responses, emits exactly the trace of a source run of the block from any world holding `D`, and exits with the block's exit bit
		(theorem F pub lw_refines ((M D G L X class) (s h p r tr bit set) (bound o set))
			#"lw_ok M D G L X -> quote_world D s h -> x_start (lw_image D G L X) p -> x_state (lw_image D G L X) p r -> lw_trun (lw_image D G L X) p r tr bit -> quote_val G X quote_tyBit bit /\ E. o (quote_run quote_anyHost M D G L X s h tr o /\ yExit word_V o bit)"
			(fresh
				`(exp @ exp @ exp @ exp @ !! quote_use5 n w q s1 t anr
					,(lwI-ap 'lw_invExit (lwI-anl 5) `(Lsyl anr ,(lwI-anl 4))
						(lwI-ap 'lw_invReach (lwI-anl 5) `(Lsyl anr ,(lwI-anl 4)) `(Lsyl anr ,(lwI-anl 3))
							`(Lsyl anr ,(lwI-anl 2)) '(Lsyl anll anr)) '(Lsyl anl (Lsyl anlr anr))
						'(Lsyl anr (Lsyl anlr anr)) '(Lsyl anr anr)))))
		# Termination: fewer than `lw_N L` steps from any loaded start
		(theorem F pub lw_bound ((M D G L X class) (p r tr n w set))
			#"lw_ok M D G L X -> x_start (lw_image D G L X) p -> x_state (lw_image D G L X) p r -> lw_reach (lw_image D G L X) p r tr n w -> paLT n (lw_N L)"
			(fresh
				`(exp @ exp @ exp @ !! opsUse s0 (Lsyl quote_worldExists @ Lsyl anl ,(lwI-anl 3)) @ Lsyl
					lw_invBound
					,(lwI-ap 'lw_invReach (lwI-anl 4) 'anr `(Lsyl anr ,(lwI-anl 3)) `(Lsyl anr ,(lwI-anl 2))
						'(Lsyl anr anl)))))
		# Progress: every reachable configuration is no fault, and is the exit with the block's bit, a move, or a write request with a step for every admissible host response
		(theorem F pub lw_live ((M D G L X class) (p r tr n w q s t set))
			#"lw_ok M D G L X -> x_start (lw_image D G L X) p -> x_state (lw_image D G L X) p r -> lw_reach (lw_image D G L X) p r tr n w -> w = quote_pair q (quote_pair s t) -> ~ x_faultStep (lw_image D G L X) q /\ ((x_exitStep (lw_image D G L X) q s (lw_bit G X) \/ lw_movable (lw_image D G L X) q s) \/ lw_writable (lw_image D G L X) q s)"
			(fresh
				`(exp @ exp @ exp @ exp @ !! opsUse s0 (Lsyl quote_worldExists @ Lsyl anl ,(lwI-anl 4))
					,(lwI-ap 'lw_invLive (lwI-anl 5)
						(lwI-ap 'lw_invReach (lwI-anl 5) 'anr `(Lsyl anr ,(lwI-anl 4))
							`(Lsyl anr ,(lwI-anl 3)) `(Lsyl anr ,(lwI-anl 2))) '(Lsyl anr anl)))))
		# No data execution: every reachable rip is the address of lowered instruction `n`, and `n < lw_N L` (`lw_bound`)
		(theorem F pub lw_inCode ((M D G L X class) (p r tr n w q s t set))
			#"lw_ok M D G L X -> x_start (lw_image D G L X) p -> x_state (lw_image D G L X) p r -> lw_reach (lw_image D G L X) p r tr n w -> w = quote_pair q (quote_pair s t) -> q = lw_rip G L X n"
			(fresh
				`(exp @ exp @ exp @ exp @ !! opsUse s0 (Lsyl quote_worldExists @ Lsyl anl ,(lwI-anl 4))
					,(lwI-ap 'lw_invRip
						(lwI-ap 'lw_invReach (lwI-anl 5) 'anr `(Lsyl anr ,(lwI-anl 4))
							`(Lsyl anr ,(lwI-anl 3)) `(Lsyl anr ,(lwI-anl 2))) '(Lsyl anr anl)))))))
