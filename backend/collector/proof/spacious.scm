# The end of a collection where the new object has room
(define-library (backend collector proof spacious)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend collector proof repaged) F) backend/collector/proof/repaged:)
		(prefix (only (backend collector proof roomy) F) backend/collector/proof/roomy:)
		(prefix (only (backend collector proof making) F) backend/collector/proof/making:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/spacious"))
		(import-unit F backend/collector/proof/repaged:F)
		(import-unit F backend/collector/proof/roomy:F)
		(import-unit F backend/collector/proof/making:F)
		(define str string-append)
		(define end-at "(natv (nat_add N0 (sx_B1 (sx_B0 (sx_B1 sx_Z)))))")
		(define room "(natv (sx_arg1 V)) (natv (sx_arg2 V))")
		(define code (str #"(cgm_roomed V /\ (cgr_has P0 L0 N0 " end-at #" (cg_end (sx_arg2 V) (sx_arg3 V) (sx_arg4 V) N0) /\ "
			"cgr_has P0 L0 N0 (natv (nat_add N0 (sx_B0 (sx_B1 (sx_B1 sx_Z))))) cg_make))"))
		(define start (str "(((cgm_ready W L " room #" A I B O P Q T X R Z /\ E. k (obl_space W P k /\ pAdd P k = Q)) /\ cgd_void I) /\ "
			#"(mem_raw_storeRel W Q u8 mz W2 /\ mem_raw_storeRel W2 B u8 T U))"))
		(define request #"(cgd_asked W B X J K W1 O1 K1 W3 Y2 O2 K2 /\ (((pNat J /\ pNat K) /\ ~ (J = mz /\ K = mz)) /\ E. h cgc_head J K h))")
		(define after (str "(cgm_collected M W2 L " room #" A I B O P T X R Z u g /\ paLT mz R)"))
		(define place #"((cgc_tile r J K g l /\ pAdd g l = i) /\ ((pNat d /\ pAdd d u8 = pAdd T (natv (sx_arg2 V))) /\ ~ paLT d i))")
		(define onward (str "A. n A. o A. e A. q (cgd_made M U L " room " A I O P T X R Z J K n g o e q -> "
			"cgr_leads P0 L0 R0 W1 n (sxd_from1 (cgr_w e (cgr_w q (cgr_w X (cgr_w (pAdd O1 X) (cgr_w K1 mz)))))) b)"))
		(axiom F cgd_spacious ((P0 L0 R0 N0 V M W W2 U L A I P Q R Z W3 Y2 O2 K2 class) (b u B O T X J K g r l i d W1 O1 K1 set) (bound k h n o e q set))
			(str "((" code #" /\ " start #") /\ (" request #" /\ " after #")) /\ " place " -> " onward " -> cgr_ok P0 L0 R0 " end-at " u (sxd_from1 (cgr_w B (cgr_w g mz))) b"))
	))
