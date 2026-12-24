# The end of a collection where the new object has no room
(define-library (backend collector proof spaceless)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend collector proof repaged) F) backend/collector/proof/repaged:)
		(prefix (only (backend collector proof roomy) F) backend/collector/proof/roomy:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/spaceless"))
		(import-unit F backend/collector/proof/repaged:F)
		(import-unit F backend/collector/proof/roomy:F)
		(define str string-append)
		(define end-at "(natv (nat_add N0 (sx_B1 (sx_B0 (sx_B1 sx_Z)))))")
		(define room "(natv (sx_arg1 V)) (natv (sx_arg2 V))")
		(define code (str #"(cgm_roomed V /\ (cgr_has P0 L0 N0 " end-at #" (cg_end (sx_arg2 V) (sx_arg3 V) (sx_arg4 V) N0) /\ "
			"cgr_has P0 L0 N0 (natv (nat_add N0 (sx_B0 (sx_B1 (sx_B1 sx_Z))))) cg_make))"))
		(define start (str "(((cgm_ready W L " room #" A I B O P Q T X R Z /\ E. k (obl_space W P k /\ pAdd P k = Q)) /\ cgd_void I) /\ "
			#"(mem_raw_storeRel W Q u8 mz W2 /\ mem_raw_storeRel W2 B u8 T U))"))
		(define request #"(cgd_asked W B X J K W1 O1 K1 W3 Y2 O2 K2 /\ (((pNat J /\ pNat K) /\ ~ (J = mz /\ K = mz)) /\ E. h cgc_head J K h))")
		(define after (str "(cgm_collected M W2 L " room #" A I B O P T X R Z u g /\ paLT mz R)"))
		(define full #"((cgc_tile o J K g l /\ pAdd g l = e) /\ ((pNat d /\ pAdd d u8 = pAdd T (natv (sx_arg2 V))) /\ paLT d e))")
		(define onward (str "A. n A. q (cgd_free M U L " room " A I O P T X R Z n g q -> "
			"cgr_leads P0 L0 R0 W3 n (sxd_from1 (cgr_w g (cgr_w q (cgr_w (pAdd Y2 X) (cgr_w (pAdd O2 X) (cgr_w K2 mz)))))) b)"))
		(axiom F cgd_spaceless ((P0 L0 R0 N0 V M W W2 U L A I P Q R Z W1 O1 K1 class) (b u B O T X J K W3 Y2 O2 K2 g o l e d set) (bound k h n q set))
			(str "((" code #" /\ " start #") /\ (" request #" /\ " after #")) /\ " full " -> " onward " -> cgr_ok P0 L0 R0 " end-at " u (sxd_from1 (cgr_w B (cgr_w g mz))) b"))
	))
