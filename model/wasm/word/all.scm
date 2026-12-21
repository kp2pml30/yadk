# Transpiled once from R3.1.1/stage/R2.2-zf.1a/zf1a.mm1 at 2b1af38; this is the source
(define-library (model wasm word all)
	(import (owl toplevel)
		(core file)
		(prefix (only (model wasm word mem) F) model/wasm/word/mem:))
	(export F)
	(begin
		(define F (unit "model/wasm/word/all"))
		(import-unit F model/wasm/word/mem:F)))
