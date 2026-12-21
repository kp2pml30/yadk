(define-library (R3.1.3 top accept)
	(import (owl toplevel)
		(core file)
		(prefix (only (R3.1.3 top decls) F) R3.1.3/top/decls:)
		(prefix (only (backend amd64 step main) F) backend/amd64/step/main:))
	(export F)
	(begin
		(define F (unit "R3.1.3/top/accept"))
		(import-unit F R3.1.3/top/decls:F)
		(import-unit F backend/amd64/step/main:F)
		(theorem F r34_okImage ((L D class)) #"p4c_ok L D -> p4c_compile L D = bk_okv (p4c_image L D)"
			'(Lsyl (bi2i p4c_okIff) (iand Lid (La1i mEqId))))
		# Acceptance of an invocation: the source fragment and the extent bound are all the compiler checks, the reservation
		# follows from the bound
		(theorem F pub r34_accept ((M H Args B K class))
			#"ws_valid M -> fg_deep M H -> r34_imms M -> fg_stk (ws_params (fe_fn M mz)) Args -> pNat K -> paLT K u20 -> ws_w64 B -> paLT (x_addr (p4_extent (p4c_total (r34_blocks M)) (r34_data M Args B K))) u80000000 -> p4c_compile (r34_blocks M) (r34_data M Args B K) = bk_okv (p4c_image (r34_blocks M) (r34_data M Args B K)) /\ (a64_elf (p4c_image (r34_blocks M) (r34_data M Args B K)) /\ a64_start (p4c_image (r34_blocks M) (r34_data M Args B K)) x_entry)"
			'(exp @ exp @ exp @ exp @ exp @ exp @ exp @ Lsyl (iand Lid p4c_elf) @ Lsyl r34_okImage @ iand (Lsyl (imp @ imp @ imp @ imp @ imp @ imp r34_src) anl)
				(iand anr (Lmpd anr @ Lmpd (La1i p4cL_totalNat) @ Lmpd (Lsyl r34_spNat an4lr) @ Lmpd an3lr @ Lsyl r34_resOk (anwl an6l)))))))
