# Transpiled once from R3.2.2/stage/R1.1.1/model.mm1 at eb542aff0297; this is the source
(define-library (model yair word-model model)
	(import (owl toplevel)
		(core file)
		(prefix (only (model yair word-model laws laws) F) model/yair/word-model/laws/laws:)
		(prefix (only (logic word power-law) F) logic/word/power-law:)
		(prefix (only (model yair word-model encoding empty) F) model/yair/word-model/encoding/empty:))
	(export F)
	(begin
		(define F (unit "model/yair/word-model/model"))
		(import-unit F model/yair/word-model/laws/laws:F)
		(import-unit F logic/word/power-law:F)
		(import-unit F model/yair/word-model/encoding/empty:F)))
