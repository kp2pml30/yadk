# Transpiled once from M-hello.1/compose/main.mm1 at f3f4c4f670f9; this is the source
(define-library (M-hello.1 compose main)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (M-hello.1 compose cong) F) M-hello.1/compose/cong:))
	(export F)
	(begin
		(define F (unit "M-hello.1/compose/main"))
		(import-unit F M-hello.1/compose/cong:F)
		(theorem F cpM_ok ((M D G L X Y class)) #"cp_compile M D G L X = cp_ok Y -> lw_ok M D G L X"
			'(Lsyl anl (bi1i cp_okIff)))
		(theorem F cpM_eq ((M D G L X Y class)) #"cp_compile M D G L X = cp_ok Y -> Y = lw_image D G L X"
			'(Lsyl anr (bi1i cp_okIff)))
		# The compiled image is an ELF accepted by the R2.1.1 loader, and a loaded start exists
		(theorem F pub cp_elf ((M D G L X Y class))
			#"cp_compile M D G L X = cp_ok Y -> x_elf Y /\ (x_start Y x_entry /\ x_state Y x_entry mz)"
			'(mpbird (aneqd (Lsyl cpC_elf cpM_eq) @ aneqd (Lsyl cpC_start cpM_eq) (Lsyl cpC_state cpM_eq))
				(iand (Lsyl lw_imageElf cpM_ok) (Lsyl lw_startExists cpM_ok))))
		# Refinement: every run of the compiled ELF from any loaded start, under any host responses, emits exactly the trace of a source run of the block from any world holding `D`, and exits with the block's exit bit
		(theorem F pub cp_refines ((M D G L X Y class) (s h p r tr bit set) (bound o set))
			#"cp_compile M D G L X = cp_ok Y -> quote_world D s h -> x_start Y p -> x_state Y p r -> lw_trun Y p r tr bit -> quote_val G X quote_tyBit bit /\ E. o (quote_run quote_anyHost M D G L X s h tr o /\ yExit word_V o bit)"
			'(mpbird
				(imeq2d @ imeqd (Lsyl cpC_start cpM_eq) @ imeqd (Lsyl cpC_state cpM_eq) @ imeq1d
					(Lsyl cpC_trun cpM_eq)) (Lsyl lw_refines cpM_ok)))
		# Every host has a run: from every loaded start the compiled ELF emits one event per statement carrying that host's answer, and exits
		(theorem F pub cp_every ((M D G L X Y Z class) (p r set) (bound tr bit set))
			#"cp_compile M D G L X = cp_ok Y -> x_start Y p -> x_state Y p r -> lw_hostOk G L Z -> E. tr E. bit (lw_trun Y p r tr bit /\ lw_answers L Z tr)"
			'(mpbird
				(imeqd (Lsyl cpC_start cpM_eq) @ imeqd (Lsyl cpC_state cpM_eq) @ imeq2d @ !! exeqd tr @ !!
					exeqd bit @ aneq1d (Lsyl cpC_trun cpM_eq)) (Lsyl lw_every cpM_ok)))
		# Termination: fewer than `lw_N L` steps from any loaded start
		(theorem F pub cp_bound ((M D G L X Y class) (p r tr n w set))
			#"cp_compile M D G L X = cp_ok Y -> x_start Y p -> x_state Y p r -> lw_reach Y p r tr n w -> paLT n (lw_N L)"
			'(mpbird
				(imeqd (Lsyl cpC_start cpM_eq) @ imeqd (Lsyl cpC_state cpM_eq) @ imeq1d
					(Lsyl cpC_reach cpM_eq)) (Lsyl lw_bound cpM_ok)))
		# Progress: every reachable configuration is no fault, and is the exit with the block's bit, a move, or a write request with a step for every admissible host response
		(theorem F pub cp_live ((M D G L X Y class) (p r tr n w q s t set))
			#"cp_compile M D G L X = cp_ok Y -> x_start Y p -> x_state Y p r -> lw_reach Y p r tr n w -> w = quote_pair q (quote_pair s t) -> ~ x_faultStep Y q /\ ((x_exitStep Y q s (lw_bit G X) \/ lw_movable Y q s) \/ lw_writable Y q s)"
			'(mpbird
				(imeqd (Lsyl cpC_start cpM_eq) @ imeqd (Lsyl cpC_state cpM_eq) @ imeqd (Lsyl cpC_reach cpM_eq)
					@ imeq2d @ aneqd (noteqd @ Lsyl cpC_fault cpM_eq) @ oreqd
					(oreqd (Lsyl cpC_exit cpM_eq) (Lsyl cpC_movable cpM_eq)) (Lsyl cpC_writable cpM_eq))
				(Lsyl lw_live cpM_ok)))
		# No data execution: the rip after `n` steps is the address of lowered instruction `n < lw_N L` (`cp_bound`)
		(theorem F pub cp_inCode ((M D G L X Y class) (p r tr n w q s t set))
			#"cp_compile M D G L X = cp_ok Y -> x_start Y p -> x_state Y p r -> lw_reach Y p r tr n w -> w = quote_pair q (quote_pair s t) -> q = lw_rip G L X n"
			'(mpbird
				(imeqd (Lsyl cpC_start cpM_eq) @ imeqd (Lsyl cpC_state cpM_eq) @ imeq1d
					(Lsyl cpC_reach cpM_eq)) (Lsyl lw_inCode cpM_ok)))))
