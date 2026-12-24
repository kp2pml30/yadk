# What a collection leaves, with the words of the request in the page
(define-library (backend collector proof repaged)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend collector proof settled) F) backend/collector/proof/settled:)
		(prefix (only (backend collector proof asked) F) backend/collector/proof/asked:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/repaged"))
		(import-unit F backend/collector/proof/settled:F)
		(import-unit F backend/collector/proof/asked:F)
		(define str string-append)
		(define start (str
			#"(((cgm_ready W L C S A I B O P Q T X R Z /\ E. k (obl_space W P k /\ pAdd P k = Q)) /\ cgd_void I) /\ "
			#"(mem_raw_storeRel W Q u8 mz W2 /\ mem_raw_storeRel W2 B u8 T U))"))
		(define after #"(cgm_collected M W2 L C S A I B O P T X R Z u g /\ (pNat D /\ (~ paLT D g /\ ~ paLT (pAdd T S) (pAdd D u8))))")
		(define (asked w) (str "cgd_asked " w " B X J K W1 O1 K1 W3 Y2 O2 K2"))
		(axiom F cgd_turned ((M W W2 U L C S A I B O P Q T X R Z J K W1 O1 K1 W3 Y2 O2 K2 g D class) (u set) (bound k v n set))
			(str "(" start #" /\ " after #") /\ " (asked "W") " -> "
				#"E. v E. n (((mem_raw_storeRel u B u8 T v /\ mem_raw_storeRel v D u8 B n) /\ cgd_free M U L C S A I O P T X R Z n g D) /\ "
				"((" (asked "v") #" /\ " (asked "n") #") /\ mem_raw_loadRel u B u8 O))"))
	))
