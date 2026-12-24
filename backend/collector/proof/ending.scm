# The end of a collection: the blocks behind the loops, up to the target
(define-library (backend collector proof ending)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend collector proof settled) F) backend/collector/proof/settled:)
		(prefix (only (backend collector proof paged) F) backend/collector/proof/paged:)
		(prefix (only (backend collector proof grown) F) backend/collector/proof/grown:)
		(prefix (only (backend collector proof ends) F) backend/collector/proof/ends:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/ending"))
		(import-unit F backend/collector/proof/settled:F)
		(import-unit F backend/collector/proof/paged:F)
		(import-unit F backend/collector/proof/grown:F)
		(import-unit F backend/collector/proof/ends:F)
		(define str string-append)
		(def F cgd_made ((M U L C S A I O P T X R Z J K n G N E D class) (dummy f i h a m e w x t set)) wff (str
			#"E. f E. i E. h E. a E. m E. e E. w E. x E. t (((obl_store n m h L (yb_set a N N) E D /\ (obl_split m M e /\ cgm_extra e L C S (yb_set a N N) h E D)) /\ "
			#"((cgf_heap f I i /\ cgc_addrs i a) /\ yo_makes i J K N h)) /\ "
			#"((cgm_both M U O P T (pAdd T S) X (pAdd (pMul u8 R) u8) t w /\ cgc_sent w L f X Z R) /\ (mem_raw_storeRel w X u8 N x /\ obl_split n M x)))"))
		(def F cgd_asked ((W B X J K W1 O1 K1 W2 Y2 O2 K2 class)) wff (str
			#"(((cgc_word W (pAdd B u8) J /\ cgc_word W (pAdd B u10) K) /\ "
			#"(cgc_word W (pAdd B u20) W1 /\ (cgc_word W (pAdd B (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 u1)))))) O1 /\ cgc_word W (pAdd B (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 u1))))))) K1))) /\ "
			#"((cgc_word W (pAdd B (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) W2 /\ cgc_word W (pAdd B (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1)))))) Y2) /\ "
			#"(cgc_word W (pAdd B u40) O2 /\ cgc_word W (pAdd B (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 u1))))))) K2))) /\ "
			#"(yb_bits u40 (pAdd O1 X) /\ (yb_bits u40 (pAdd Y2 X) /\ yb_bits u40 (pAdd O2 X)))"))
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
