# Transpiled once from R3.4a/wrAcc.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a wrAcc)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4a decls) F) R3.4a/decls:)
		(prefix (only (R3.4a wrOk) F) R3.4a/wrOk:))
	(export F)
	(begin
		(define F (unit "R3.4a/wrAcc"))
		(import-unit F R3.4a/decls:F)
		(import-unit F R3.4a/wrOk:F)
		# Acceptance of an invocation: a valid module within the compiler's resource checks (word literals, table exponent below
		# 32, a 64-bit budget, the image's one-past-end data address below `2^31`) compiles to its image, an ELF the loader
		# starts at its entry
		(theorem F pub r34_accept ((M H Args B K class))
			#"ws_valid M -> fg_deep M H -> r34_imms M -> fg_stk (ws_params (fe_fn M mz)) Args -> pNat K -> paLT K u20 -> ws_w64 B -> paLT (bk_ca (r34_blocks M) (bk_ncells (r34_data M Args B K))) u80000000 -> bk_compile (r34_blocks M) (r34_data M Args B K) = bk_okv (bk_image (r34_blocks M) (r34_data M Args B K)) /\ (a64_elf (bk_image (r34_blocks M) (r34_data M Args B K)) /\ a64_start (bk_image (r34_blocks M) (r34_data M Args B K)) x_entry)"
			'(exp @ exp @ exp @ exp @ exp @ exp @ exp @ sylc r34_wr
				(Lmpd anlr @ Lmpd (Lsyl anr anll) @ Lmpd (Lsyl anr an3l) @ Lmpd (Lsyl anr an4l) @ Lmpd
					(Lsyl anr an5l) @ Lmpd (Lsyl anr an6l) @ Lsyl r34_src (Lsyl anl an6l)) anr))))
