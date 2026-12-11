# Transpiled once from R3.2.1/r321.mm1 at 970aedb02225; this is the source
(define-library (R3.2.1 r321)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.1 lower main) F) R3.2.1/lower/main:)
		(prefix (only (R3.2.1 lower size) F) R3.2.1/lower/size:)
		(prefix (only (R3.2.1 lower complete) F) R3.2.1/lower/complete:))
	(export F)
	(begin
		(define F (unit "R3.2.1/r321"))
		(import-unit F R3.2.1/lower/main:F)
		(import-unit F R3.2.1/lower/size:F)
		(import-unit F R3.2.1/lower/complete:F)))
