# Transpiled once from R3.1.3/p4writer.mm1 at 53d8059; this is the source
(define-library (R3.1.3 p4writer)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 backend packedWriter) F) R3.1.3/backend/packedWriter:))
	(export F)
	(begin
		(define F (unit "R3.1.3/p4writer"))
		(import-unit F R3.1.3/backend/packedWriter:F)))
