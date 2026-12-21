# Transpiled once from R3.1.3/p4writer.mm1 at 53d8059; this is the source
(define-library (backend amd64 gate-writer)
	(import (owl toplevel)
		(core file)
		(prefix (only (backend amd64 layout packedWriter) F) backend/amd64/layout/packedWriter:))
	(export F)
	(begin
		(define F (unit "backend/amd64/gate-writer"))
		(import-unit F backend/amd64/layout/packedWriter:F)))
