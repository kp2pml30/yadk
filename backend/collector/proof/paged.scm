# A store to the collector's page between collections
(define-library (backend collector proof paged)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend collector proof state) F) backend/collector/proof/state:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/paged"))
		(import-unit F backend/collector/proof/state:F)
		(define str string-append)
		(axiom F cgd_rooted ((F L C S A H P Q B Y V class) (n m e set) (bound t u x set)) (str
			#"((obl_store n m H L A P Q /\ (obl_split m F e /\ cgm_extra e L C S A H P Q)) /\ (~ Q = mz /\ mem_raw_loadRel n Q u8 B)) /\ "
			#"((pNat Y /\ (~ paLT Y (pAdd B u8) /\ ~ paLT (pAdd B u10000) (pAdd Y u8))) /\ yb_bits u40 V) -> "
			#"E. t E. u E. x (mem_raw_storeRel n Y u8 V t /\ (obl_store t u H L A P Q /\ (obl_split u F x /\ cgm_extra x L C S A H P Q)))"))
	))
