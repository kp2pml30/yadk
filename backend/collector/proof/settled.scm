# What a collection leaves is the state between collections again, with the halves changed
(define-library (backend collector proof settled)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend collector proof collecting) F) backend/collector/proof/collecting:)
		(prefix (only (backend collector proof heaped) F) backend/collector/proof/heaped:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/settled"))
		(import-unit F backend/collector/proof/collecting:F)
		(import-unit F backend/collector/proof/heaped:F)
		(define str string-append)
		(def F cgd_free ((M U L C S A I O P T X R Z n g D class) (dummy f i a m e w set)) wff (str
			#"E. f E. i E. a E. m E. e E. w (((obl_store n m i L a g D /\ (obl_split m M e /\ cgm_extra e L C S a i g D)) /\ (cgf_heap f I i /\ cgc_addrs i a)) /\ "
			#"(cgm_both M U O P T (pAdd T S) X (pAdd (pMul u8 R) u8) n w /\ cgc_sent w L f X Z R))"))
		(axiom F cgd_settled ((M W W2 U L C S A I B O P Q T X R Z g D class) (u set) (bound k v n set)) (str
			#"(((cgm_ready W L C S A I B O P Q T X R Z /\ E. k (obl_space W P k /\ pAdd P k = Q)) /\ cgd_void I) /\ "
			#"(mem_raw_storeRel W Q u8 mz W2 /\ mem_raw_storeRel W2 B u8 T U)) /\ "
			#"(cgm_collected M W2 L C S A I B O P T X R Z u g /\ (pNat D /\ (~ paLT D g /\ ~ paLT (pAdd T S) (pAdd D u8)))) -> "
			#"E. v E. n ((mem_raw_storeRel u B u8 T v /\ mem_raw_storeRel v D u8 B n) /\ cgd_free M U L C S A I O P T X R Z n g D)"))
	))
