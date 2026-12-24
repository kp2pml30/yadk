# The new object after a collection: the block `cg_make`
(define-library (backend collector proof making)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend collector proof asked) F) backend/collector/proof/asked:)
		(prefix (only (backend collector proof settled) F) backend/collector/proof/settled:)
		(prefix (only (backend collector proof paged) F) backend/collector/proof/paged:)
		(prefix (only (backend collector proof numbers) F) backend/collector/proof/numbers:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/making"))
		(import-unit F backend/collector/proof/asked:F)
		(import-unit F backend/collector/proof/settled:F)
		(import-unit F backend/collector/proof/paged:F)
		(import-unit F backend/collector/proof/numbers:F)
		(define str string-append)
		(def F cgd_made ((M U L C S A I O P T X R Z J K n G N E D class) (dummy f i h a m e w x t set)) wff (str
			#"E. f E. i E. h E. a E. m E. e E. w E. x E. t (((obl_store n m h L (yb_set a N N) E D /\ (obl_split m M e /\ cgm_extra e L C S (yb_set a N N) h E D)) /\ "
			#"((cgf_heap f I i /\ cgc_addrs i a) /\ yo_makes i J K N h)) /\ "
			#"((cgm_both M U O P T (pAdd T S) X (pAdd (pMul u8 R) u8) t w /\ cgc_sent w L f X Z R) /\ (mem_raw_storeRel w X u8 N x /\ obl_split n M x)))"))
		(axiom F cgd_making ((P0 L0 R0 N0 V M U L C S A I O P T R Z W3 Y2 O2 K2 class) (b v n B g e q J K h o l X W1 O1 K1 set) (bound y set)) (str
			#"((cgr_has P0 L0 N0 V cg_make /\ (cgd_free M U L C S A I O P T X R Z n g q /\ mem_raw_storeRel v q u8 B n)) /\ "
			#"((((pNat J /\ pNat K) /\ ~ (J = mz /\ K = mz)) /\ cgc_head J K h) /\ ((cgc_tile o J K g l /\ pAdd g l = e) /\ ~ paLT q e))) /\ "
			#"((cgd_asked v B X J K W1 O1 K1 W3 Y2 O2 K2 /\ X = pAdd B (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 u1))))))) /\ "
			#"((pNat C /\ ((pNat R /\ cgc_fills Z R) /\ obl_within X (pAdd (pMul u8 R) u8) B u10000)) /\ "
			#"((cgm_sides B O P T (pAdd T S) /\ (~ paLT g T /\ ~ paLT (pAdd T S) (pAdd q u8))) /\ (obl_apart M X u8 /\ obl_apart M g l)))) -> "
			"A. y (cgd_made M U L C S A I O P T X R Z J K y g o e q -> "
			"cgr_leads P0 L0 R0 W1 y (sxd_from1 (cgr_w e (cgr_w q (cgr_w X (cgr_w (pAdd O1 X) (cgr_w K1 mz)))))) b) -> "
			"cgr_ok P0 L0 R0 V v (sxd_from1 (cgr_w B (cgr_w g (cgr_w e (cgr_w q mz))))) b"))
	))
