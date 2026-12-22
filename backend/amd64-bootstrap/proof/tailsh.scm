(define-library (backend amd64-bootstrap proof tailsh)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64-bootstrap proof eff) F) backend/amd64-bootstrap/proof/eff:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/tailsh"))
		(import-unit F backend/amd64-bootstrap/proof/eff:F)
		(def F abp_shDown ((V C S class) (dummy t set)) wff
			#"pNat S /\ E. t ((pNat t /\ paLT t (a64_pow2 C)) /\ a64_wrap (pMul V (a64_pow2 C)) = pAdd (pMul S (a64_pow2 C)) t)")))
