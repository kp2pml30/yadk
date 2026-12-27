# The states in which the induction asks something of the rows
(define-library (backend baseline proof rowstates)
	(import (owl toplevel)
		(core file)
		(prefix (only (backend baseline proof fixed) F) backend/baseline/proof/fixed:)
		(prefix (only (backend baseline proof relate) F) backend/baseline/proof/relate:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/rowstates"))
		(import-unit F backend/baseline/proof/fixed:F)
		(import-unit F backend/baseline/proof/relate:F)
		(def F pub bli_placed ((J A B C O S L Nb Gv class) (dummy e set)) wff
			#"((blr_rowed J A L /\ E. e blr_headed J A u2 Gv e) /\ bls_order A B C O S) /\ (pNat Nb /\ ~ paLT B (pAdd (pAdd A blc_size_arena) (pMul u8 Nb)))")
	))
