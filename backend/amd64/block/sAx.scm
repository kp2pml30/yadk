# Transpiled once from R3.1.3/stagebe/R3.2.3/bk/sAx.mm1 at 53d8059; this is the source
(define-library (backend amd64 block sAx)
	(import (owl toplevel)
		(core file)
		(prefix (only (backend amd64 block sNode) F) backend/amd64/block/sNode:)
		(prefix (only (backend amd64 block sTab) F) backend/amd64/block/sTab:))
	(export F)
	(begin
		(define F (unit "backend/amd64/block/sAx"))
		(import-unit F backend/amd64/block/sNode:F)
		(import-unit F backend/amd64/block/sTab:F)))
