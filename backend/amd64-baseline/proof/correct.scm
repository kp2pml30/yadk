# The theorem of the backend, for every program
(define-library (backend amd64-baseline proof correct)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64-baseline proof backend) F) backend/amd64-baseline/proof/backend:)
		(prefix (only (backend amd64-baseline proof induct) F) backend/amd64-baseline/proof/induct:)
		(prefix (only (backend amd64-baseline proof jumps) F) backend/amd64-baseline/proof/jumps:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/correct"))
		(import-unit F backend/amd64-baseline/proof/backend:F)
		(import-unit F backend/amd64-baseline/proof/induct:F)
		(import-unit F backend/amd64-baseline/proof/jumps:F)
		(theorem F pub abl_lowBackend ((C class)) #"pNat C /\ ~ paLT C u10000000 -> yb_lowBackend C abl_B"
			'(!! abl_lowBackendOf b o (Lsyl (!! abl_everyBody a c abl_jumpOk abl_jumpIndOk) abl_imageFacts)))
))
