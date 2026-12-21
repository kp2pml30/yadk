# Transpiled once from R3.2.2/stage/R1.1.1/model.mm1 at eb542aff0297; this is the source
(define-library (R3.2.2 stage R1.1.1 model)
	(import (owl toplevel)
		(core file)
		(prefix (only (R2.3.3 stage R1.1.1 laws laws) F) R2.3.3/stage/R1.1.1/laws/laws:)
		(prefix (only (logic word power-law) F) logic/word/power-law:)
		(prefix (only (R2.3.3 stage R1.1.1 encoding empty) F) R2.3.3/stage/R1.1.1/encoding/empty:))
	(export F)
	(begin
		(define F (unit "R3.2.2/stage/R1.1.1/model"))
		(import-unit F R2.3.3/stage/R1.1.1/laws/laws:F)
		(import-unit F logic/word/power-law:F)
		(import-unit F R2.3.3/stage/R1.1.1/encoding/empty:F)))
