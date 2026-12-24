# The end of a collection: the blocks behind the loops, up to the target
(define-library (backend collector proof ending)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend collector proof making) F) backend/collector/proof/making:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/ending"))
		(import-unit F backend/collector/proof/making:F)
		(define str string-append)
		(define room "L (natv (sx_arg1 V)) (natv (sx_arg2 V)) A I ")
		(axiom F cgd_ends ((P0 L0 R0 N0 V M W W2 U L A I B O P Q T X R Z J K W1 O1 K1 W3 Y2 O2 K2 g class) (b u set) (bound k h n o e q set)
				(hW #"xSet W") (hI #"xSet I")) (str
			#"((cgm_roomed V /\ (cgr_has P0 L0 N0 (natv (nat_add N0 (sx_B1 (sx_B0 (sx_B1 sx_Z))))) (cg_end (sx_arg2 V) (sx_arg3 V) (sx_arg4 V) N0) /\ "
			#"cgr_has P0 L0 N0 (natv (nat_add N0 (sx_B0 (sx_B1 (sx_B1 sx_Z))))) cg_make)) /\ "
			"(((cgm_ready W " room #"B O P Q T X R Z /\ E. k (obl_space W P k /\ pAdd P k = Q)) /\ cgd_void I) /\ "
			#"(mem_raw_storeRel W Q u8 mz W2 /\ mem_raw_storeRel W2 B u8 T U))) /\ "
			#"((cgd_asked W B X J K W1 O1 K1 W3 Y2 O2 K2 /\ (((pNat J /\ pNat K) /\ ~ (J = mz /\ K = mz)) /\ E. h cgc_head J K h)) /\ "
			"(cgm_collected M W2 " room #"B O P T X R Z u g /\ paLT mz R)) -> "
			"A. n A. q (cgd_free M U " room "O P T X R Z n g q -> "
			"cgr_leads P0 L0 R0 W3 n (sxd_from1 (cgr_w g (cgr_w q (cgr_w (pAdd Y2 X) (cgr_w (pAdd O2 X) (cgr_w K2 mz)))))) b) -> "
			"A. n A. o A. e A. q (cgd_made M U " room "O P T X R Z J K n g o e q -> "
			"cgr_leads P0 L0 R0 W1 n (sxd_from1 (cgr_w e (cgr_w q (cgr_w X (cgr_w (pAdd O1 X) (cgr_w K1 mz)))))) b) -> "
			"cgr_ok P0 L0 R0 (natv (nat_add N0 (sx_B1 (sx_B0 (sx_B1 sx_Z))))) u (sxd_from1 (cgr_w B (cgr_w g mz))) b"))
	))
